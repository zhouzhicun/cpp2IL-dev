using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Out of SSA a register local is written many times; a pure definition (a load, an arithmetic result) that is
/// overwritten or falls off the block before anyone reads it is dead even though the local as a whole is live. The
/// per-definition dead code eliminator cannot see that; this sweep uses block liveness to drop such writes (an
/// array store's removed covariance check leaves its element_class load behind this way).
/// </summary>
public static class DeadStoreSweep
{
    public static void Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var liveOut = LiveOut(cfg);

        foreach (var block in cfg.Blocks)
        {
            var live = new HashSet<LocalVariable>(liveOut[block]);
            for (var i = block.Instructions.Count - 1; i >= 0; i--)
            {
                var instruction = block.Instructions[i];
                if (instruction.Destination is LocalVariable defined && !live.Contains(defined) && IsPure(instruction) && (defined.Register.Name ?? "").StartsWith("stack_") == false)
                {
                    instruction.OpCode = OpCode.Nop;
                    instruction.SetOperands();
                    continue;
                }

                if (instruction.Destination is LocalVariable written)
                    live.Remove(written);
                foreach (var read in MatchContext.ReadLocals(instruction))
                    live.Add(read);
            }
        }
    }

    // block liveness over every operand kind the engine knows as a read (array accesses and addresses included)
    private static Dictionary<Block, HashSet<LocalVariable>> LiveOut(ISILControlFlowGraph cfg)
    {
        var liveIn = cfg.Blocks.ToDictionary(b => b, _ => new HashSet<LocalVariable>());
        var liveOut = cfg.Blocks.ToDictionary(b => b, _ => new HashSet<LocalVariable>());
        var changed = true;
        while (changed)
        {
            changed = false;
            for (var b = cfg.Blocks.Count - 1; b >= 0; b--)
            {
                var block = cfg.Blocks[b];
                var outSet = new HashSet<LocalVariable>();
                foreach (var successor in block.Successors)
                    outSet.UnionWith(liveIn[successor]);
                var inSet = new HashSet<LocalVariable>(outSet);
                for (var i = block.Instructions.Count - 1; i >= 0; i--)
                {
                    var instruction = block.Instructions[i];
                    if (instruction.Destination is LocalVariable defined)
                        inSet.Remove(defined);
                    foreach (var read in MatchContext.ReadLocals(instruction))
                        inSet.Add(read);
                }
                if (!outSet.SetEquals(liveOut[block]) || !inSet.SetEquals(liveIn[block]))
                {
                    liveOut[block] = outSet;
                    liveIn[block] = inSet;
                    changed = true;
                }
            }
        }
        return liveOut;
    }

    private static bool IsPure(Instruction instruction) => instruction.OpCode switch
    {
        OpCode.Move => instruction.Operands.Count == 2 && instruction.Operands[1] is not AddressOf,
        OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.DivideUnsigned or OpCode.Modulo or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
            or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Convert or OpCode.PackIntegerPair or OpCode.PackFloatAggregate or OpCode.ExtractFloatAggregate or OpCode.ExtractIntegerWord or OpCode.ReadCallResult or OpCode.Not or OpCode.Negate
            or (>= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual) => true,
        _ => false
    };
}
