using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// The stack protector the compiler wraps around a frame holding a by-value struct passed on the stack: the canary
/// is read from the thread pointer (<c>mrs x8, tpidr_el0; ldr x8, [x8, #0x28]</c>), stored in the frame, re-read and
/// compared before returning, and <c>__stack_chk_fail</c> is called on a mismatch. None of it is managed code: the
/// failing branch is cut and the canary loads dropped, so the return path is the only one left.
/// </summary>
public static class StackProtectorRemover
{
    private const long CanaryOffset = 0x28;

    public static void Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;

        var failBlocks = new List<Block>();
        foreach (var block in cfg.Blocks)
            if (block.Instructions.Any(i => i.IsCall && i.Operands.Count > 0 && i.Operands[0] is Immediate target
                                            && Arm64ImportResolver.GetImportName(method.AppContext, target.UnsignedValue) == "__stack_chk_fail"))
                failBlocks.Add(block);

        if (failBlocks.Count == 0)
            return;

        // the thread-pointer locals and every canary read through them
        var threadPointers = new HashSet<LocalVariable>();
        foreach (var instruction in cfg.Instructions)
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable tp, Register { Name: "SYSREG" }] })
                threadPointers.Add(tp);

        var changed = false;
        foreach (var fail in failBlocks)
        {
            foreach (var predecessor in fail.Predecessors.ToList())
            {
                if (predecessor.Instructions.Count == 0 || predecessor.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [Block jumpTarget, ..] } terminator)
                    continue;

                if (ReferenceEquals(jumpTarget, fail))
                {
                    predecessor.Instructions.RemoveAt(predecessor.Instructions.Count - 1); // fall through to the good path
                }
                else
                {
                    terminator.OpCode = OpCode.Jump; // the good path was the jump, the fall-through was the failure
                    terminator.SetOperands(jumpTarget);
                }

                predecessor.Successors.Remove(fail);
                fail.Predecessors.Remove(predecessor);
                predecessor.CalculateBlockType();
                changed = true;
            }

            Logging.Logger.VerboseNewline($"stack protector in {method.DeclaringType?.Name}::{method.Name}: failure block {fail.ID} cut", "Canary");
        }

        if (!changed)
            return;

        foreach (var instruction in cfg.Instructions)
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Index: null, Scale: 0, Addend: CanaryOffset, Base: LocalVariable through }] } && threadPointers.Contains(through))
            {
                instruction.OpCode = OpCode.Nop;
                instruction.SetOperands();
            }

        cfg.RemoveUnreachableBlocks();
        DeadCodeEliminator.Run(cfg);
    }
}
