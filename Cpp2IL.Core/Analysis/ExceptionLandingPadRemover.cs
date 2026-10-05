using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Legacy normal-path projection for ordinary SSA. This is NOT exception-region
/// identification or proof that a native handler is semantically empty. Native
/// instructions and the separate NativeExceptionRegionGraph retain the evidence
/// before this working projection is pruned. Diagnostics remain until the emission
/// boundary proves complete managed recovery. This heuristic must be replaced by
/// exception-state-aware projection as the unified model acquires that proof.
/// </summary>
public static class ExceptionLandingPadRemover
{
    private const int MaxLookahead = 4;
    private const int MaxRounds = 6;

    public static void Run(MethodAnalysisContext method)
    {
        // A call to an unwinding/throwing function is not evidence that this caller
        // owns an exception handler. Preserve ordinary propagation through such callers.
        if (method.NativeExceptionFlow is { HasLocalHandlers: false }) return;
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
        => !appContext.MethodsByAddress.ContainsKey(address)
           && IsBookkeeping(Arm64ExceptionRuntimeProof.Find(appContext, address)?.Operation);

    // A method that throws/rethrows is user-visible control flow, never removable
    // bookkeeping merely because its callee belongs to the exception runtime.
    internal static bool IsBookkeeping(NativeExceptionOperation? operation)
        => operation is NativeExceptionOperation.BeginCatch or NativeExceptionOperation.EndCatch
            or NativeExceptionOperation.ResumeUnwind or NativeExceptionOperation.Terminate
            or NativeExceptionOperation.BeginCatchAndTerminate;
}
