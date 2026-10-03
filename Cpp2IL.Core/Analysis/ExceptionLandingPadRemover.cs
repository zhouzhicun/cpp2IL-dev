using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Removes C++ exception landing pads (the code IL2CPP emits for try/catch/finally) from the graph.
///
/// The unwinder enters a landing pad directly, so nothing branches to it - except the guard IL2CPP places on the
/// normal path: the "exception pointer" register is zeroed before the try body and tested after it
/// (<c>cbnz x20, pad</c>), so in straight-line terms the pad hangs off a branch that is never taken. The pads
/// themselves are recognisable by what they call: <c>__cxa_begin_catch</c>, <c>__cxa_end_catch</c>,
/// <c>_Unwind_Resume</c> and friends. IL has no handler table to put them on, so the guard edge is cut and the pad
/// dropped; any EH bookkeeping call left on a reachable path is a no-op for IL and becomes one.
/// </summary>
public static class ExceptionLandingPadRemover
{
    private const int MaxLookahead = 4;
    private const int MaxRounds = 6;

    private static readonly HashSet<string> ExceptionRuntimeImports =
    [
        "__cxa_begin_catch", "__cxa_end_catch", "__cxa_rethrow", "__cxa_get_exception_ptr",
        "_Unwind_Resume", "__cxa_call_unexpected", "__gxx_personality_v0", "_ZSt9terminatev", "__clang_call_terminate",
    ];

    public static void Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var appContext = method.AppContext;

        var exceptionBlocks = new HashSet<Block>();
        foreach (var block in cfg.Blocks)
        {
            if (block.Instructions.Any(i => IsExceptionRuntimeCall(appContext, i)))
                exceptionBlocks.Add(block);
        }

        if (exceptionBlocks.Count == 0)
            return;

        for (var round = 0; round < MaxRounds; round++)
        {
            var cut = false;

            foreach (var guard in cfg.Blocks.ToList())
            {
                if (guard.BlockType != BlockType.TwoWay || guard.Successors.Count != 2 || guard.Instructions.Count == 0)
                    continue;

                var terminator = guard.Instructions[^1];
                if (terminator.OpCode != OpCode.ConditionalJump || terminator.Operands[0] is not Block taken)
                    continue;

                var fallThrough = guard.Successors.FirstOrDefault(s => s != taken);
                if (fallThrough == null)
                    continue;

                var takenLeads = LeadsToExceptionCode(taken, exceptionBlocks, guard);
                var fallLeads = LeadsToExceptionCode(fallThrough, exceptionBlocks, guard);

                if (takenLeads == fallLeads)
                    continue;

                var pad = takenLeads ? taken : fallThrough;

                if (takenLeads)
                {
                    terminator.OpCode = OpCode.Nop;
                    terminator.SetOperands();
                }
                else
                {
                    // the pad is the fall-through side, so the jump becomes unconditional
                    terminator.OpCode = OpCode.Jump;
                    terminator.SetOperands(taken);
                }

                guard.Successors.Remove(pad);
                pad.Predecessors.Remove(guard);
                guard.CalculateBlockType();
                cut = true;
            }

            if (!cut)
                break;

            cfg.RemoveUnreachableBlocks();
            exceptionBlocks.RemoveWhere(b => !cfg.Blocks.Contains(b));
        }

        // Whatever EH bookkeeping survived on a reachable path does nothing for IL
        foreach (var block in exceptionBlocks)
        {
            foreach (var instruction in block.Instructions)
            {
                if (!IsExceptionRuntimeCall(appContext, instruction))
                    continue;

                instruction.OpCode = OpCode.Nop;
                instruction.SetOperands();
            }
        }
    }

    internal static bool LeadsToExceptionCode(Block start, HashSet<Block> exceptionBlocks, Block guard)
    {
        var frontier = new Queue<(Block Block, int Depth)>();
        var seen = new HashSet<Block> { guard };
        frontier.Enqueue((start, 0));

        while (frontier.Count > 0)
        {
            var (block, depth) = frontier.Dequeue();
            if (!seen.Add(block))
                continue;

            if (exceptionBlocks.Contains(block))
                return true;

            // Splitting at a native jump target after a call can leave an extra block containing only
            // its synthetic return bindings. It consumes no native-control-flow budget. A native
            // jump or even a native nop still makes this an original block, so must keep its cost.
            var bindingsOnly = block.Instructions.Count > 0 && block.Instructions.All(i => i.OpCode == OpCode.ReadCallResult);
            if (depth >= MaxLookahead && !bindingsOnly)
                continue;
            foreach (var successor in block.Successors)
                frontier.Enqueue((successor, depth + (bindingsOnly ? 0 : 1)));
        }

        return false;
    }

    private static bool IsExceptionRuntimeCall(ApplicationAnalysisContext appContext, Instruction instruction)
    {
        if (!instruction.IsCall || instruction.Operands.Count == 0 || instruction.Operands[0] is not Immediate target)
            return false;

        return IsExceptionRuntimeFunction(appContext, target.UnsignedValue);
    }

    /// <summary>
    /// True for the EH imports themselves and for tiny local wrappers around them (e.g. <c>__clang_call_terminate</c>,
    /// which is <c>__cxa_begin_catch</c> then <c>std::terminate</c>).
    /// </summary>
    public static bool IsExceptionRuntimeFunction(ApplicationAnalysisContext appContext, ulong address)
    {
        if (appContext.GetExtraData<Dictionary<ulong, bool>>("ExceptionRuntimeFunctions") is not { } cache)
        {
            cache = new Dictionary<ulong, bool>();
            appContext.PutExtraData("ExceptionRuntimeFunctions", cache);
        }

        lock (cache)
        {
            if (cache.TryGetValue(address, out var known))
                return known;

            var result = Compute(appContext, address);
            cache[address] = result;
            return result;
        }
    }

    private static bool Compute(ApplicationAnalysisContext appContext, ulong address)
    {
        if (Arm64ImportResolver.GetImportName(appContext, address) is { } import)
            return ExceptionRuntimeImports.Contains(import);

        // a local wrapper: every call it makes within its first few instructions is an EH import
        var (_, callTargets) = appContext.InstructionSet.InspectPotentialThrowHelper(appContext, address);
        if (callTargets.Count == 0)
            return false;

        var eh = 0;
        foreach (var target in callTargets.Take(3))
        {
            if (Arm64ImportResolver.GetImportName(appContext, target) is { } name && ExceptionRuntimeImports.Contains(name))
                eh++;
        }

        return eh > 0 && eh == callTargets.Take(3).Count();
    }
}
