using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis;

// Read-only proof of zero low bits in a captured native byte offset. Loop
// induction requires a real entry edge and a dominating constant-step backedge.
internal sealed class NativeOffsetAlignmentDetector(MatchContext context)
{
    internal HashSet<LocalVariable> WideValues { get; } = [];
    internal bool HasLoopProof { get; private set; }
    private readonly DominatorInfo dominators = new(context.Cfg);
    private readonly HashSet<LocalVariable> visiting = [];

    internal bool Prove(IOperand value, int bits, Instruction use, bool edge = false, int depth = 0)
    {
        if (bits == 0) return true;
        if (bits is < 0 or > 64 || depth > 32) return false;
        if (value is Immediate constant) return Aligned(constant.Value, bits);
        if (value is not LocalVariable local || local.Type?.FullName is not (null or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64")
            || !ArrayElementAddressRecovery.Stable(local, context) || !context.Definitions.TryGetValue(local, out var definition)
            || !(context.Dominates(definition, use) || edge && ReferenceEquals(definition, use)) || !visiting.Add(local)) return false;
        try
        {
            bool P(IOperand operand, int count) => Prove(operand, count, definition, false, depth + 1);
            if (definition.OpCode == OpCode.Phi) return Loop(definition, local, bits, depth);
            if (definition is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    IntegerMoveWidth: 0 or 32 or 64, FloatingMoveWidth: 0, Operands: [_, var copied] }
                && (definition.IntegerMoveWidth != 32 || bits <= 32)) return P(copied, bits);
            if (definition is { OpCode: OpCode.Convert, Operands: [_, Model.Contexts.TypeAnalysisContext target, var input] }
                && target.FullName is "System.Int64" or "System.UInt64" or "System.Int32" or "System.UInt32"
                && (target.FullName.EndsWith("64") || bits <= 32)) return P(input, bits);
            var width = definition.OpCode is OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                ? definition.IntegerShiftWidth : definition.IntegerArithmeticWidth;
            if (width is not (32 or 64) || bits > width || definition.Operands.Count != 3) return false;
            var left = definition.Operands[1]; var right = definition.Operands[2];
            var proved = definition.OpCode switch
            {
                OpCode.Add or OpCode.Subtract or OpCode.Or or OpCode.Xor => P(left, bits) && P(right, bits),
                OpCode.And => P(left, bits) || P(right, bits),
                OpCode.ShiftLeft when right is Immediate { Value: >= 0 } shift && shift.Value < width
                    => shift.Value >= bits || P(left, bits - (int)shift.Value),
                OpCode.ShiftRight or OpCode.ShiftRightUnsigned when right is Immediate { Value: >= 0 } shift && shift.Value < width
                    => bits + shift.Value <= width && P(left, bits + (int)shift.Value),
                _ => false
            };
            if (proved && width == 64) WideValues.Add(local);
            return proved;
        }
        finally { visiting.Remove(local); }
    }

    private bool Loop(Instruction phi, LocalVariable local, int bits, int depth)
    {
        var header = context.HomeBlock[phi];
        if (phi.Operands.Count != 3 || header.Predecessors.Count != 2) return false;
        for (var incoming = 1; incoming <= 2; incoming++)
        {
            var entry = header.Predecessors[incoming - 1]; var latch = header.Predecessors[2 - incoming];
            if (dominators.Dominates(header, entry) || !dominators.Dominates(header, latch)
                || phi.Operands[3 - incoming] is not LocalVariable next
                || ArrayInductionAddressRecovery.Step(next, local, context, 64) is not { } step
                || !Aligned(step.Step, bits) || !dominators.Dominates(context.HomeBlock[step.Instruction], latch)
                || !context.Dominates(phi, step.Instruction) || entry.Instructions.LastOrDefault() is not { } before) continue;
            var initial = phi.Operands[incoming];
            if (!Prove(initial, bits, before, true, depth + 1)) continue;
            // A wide incoming value preserves its bits. A narrow unknown entry
            // needs a separate W/X extension proof, so do not promote that phi.
            if (initial is not Immediate { Value: >= 0 }
                && initial is not LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" }
                && (initial is not LocalVariable known || !WideValues.Contains(known))) continue;
            WideValues.Add(local); WideValues.Add(next); HasLoopProof = true; return true;
        }
        return false;
    }

    private static bool Aligned(long value, int bits) => bits == 64 ? value == 0
        : (unchecked((ulong)value) & ((1UL << bits) - 1)) == 0;
}
