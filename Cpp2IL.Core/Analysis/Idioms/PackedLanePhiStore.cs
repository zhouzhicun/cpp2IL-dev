using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Idioms;

/// <summary>
/// Tail-merged STR D stores of two adjacent 32-bit fields. A MOVI .2S constant on one edge and 64-bit
/// literal loads on others are bit containers, even when register typing calls them doubles.
/// Split the packed phi into two scalar phis, preserving its predecessor order and each edge's bits.
/// </summary>
internal sealed class PackedLanePhiStore : Idiom
{
    public override string Name => "packed-lane-phi-store";
    public override InstructionPattern Pattern { get; } = new();
    public override bool Anchors(Instruction instruction) =>
        instruction is { OpCode: OpCode.Move, Operands: [FieldReference, LocalVariable { Type.FullName: "System.Double" }] };

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var target = (FieldReference)anchor.Operands[0];
        var value = (LocalVariable)anchor.Operands[1];
        if (!(value.Register.Name ?? "").StartsWith("V") || context.MultiplyDefined.Contains(value)
            || !context.Definitions.TryGetValue(value, out var phi) || phi.OpCode != OpCode.Phi
            || !context.HomeBlock.TryGetValue(phi, out var join) || !ReferenceEquals(join, context.HomeBlock[anchor])
            || join.Predecessors.Count < 2 || phi.Operands.Count != join.Predecessors.Count + 1
            || context.DistinctReaders(value).Count != 1 || !IsInt32(target.Field.FieldType))
            return false;

        var next = target.Field.DeclaringType?.Fields.FirstOrDefault(f => f.IsStatic == target.Field.IsStatic
            && f.Offset == target.Field.Offset + 4 && IsInt32(f.FieldType));
        if (next == null)
            return false;

        var low = new List<IOperand>();
        var high = new List<IOperand>();
        var sawSimd = false;
        foreach (var input in phi.Operands.Skip(1))
        {
            if (!TryBits(input, context, out var bits, out var simd))
                return false;
            sawSimd |= simd;
            low.Add(new Immediate(unchecked((int)bits)));
            high.Add(new Immediate(unchecked((int)(bits >> 32))));
        }
        // A double alone does not prove a packed SIMD store. Keep ordinary FP phis untouched.
        if (!sawSimd)
            return false;

        var lowValue = context.NewLocal("lane", target.Field.FieldType);
        var highValue = context.NewLocal("lane", next.FieldType);
        context.InsertBefore(phi, new Instruction(-1, OpCode.Phi, [lowValue, .. low]));
        context.InsertBefore(phi, new Instruction(-1, OpCode.Phi, [highValue, .. high]));
        anchor.SetOperands(target, lowValue);
        context.Rewrote(anchor);
        context.InsertAfter(anchor, new Instruction(-1, OpCode.Move, new FieldReference(next, target.Local, next.Offset), highValue));
        // The original phi has a single reader, now replaced. Drop it before clearing its pure producers.
        var sources = phi.Operands.Skip(1).ToArray();
        phi.OpCode = OpCode.Nop;
        phi.SetOperands();
        context.Rewrote(phi);
        foreach (var source in sources)
            context.DropIfUnused(source);
        return true;
    }

    private static bool IsInt32(TypeAnalysisContext type) =>
        (type.IsEnumType ? type.EnumUnderlyingType : type)?.FullName is "System.Int32" or "System.UInt32";

    private static bool TryBits(IOperand operand, MatchContext context, out ulong bits, out bool simd)
    {
        bits = 0;
        simd = false;
        var visited = new HashSet<LocalVariable>();
        while (operand is LocalVariable local)
        {
            if (!visited.Add(local) || context.MultiplyDefined.Contains(local)
                || !context.Definitions.TryGetValue(local, out var definition))
                return false;
            if (VectorIdioms.IsSimd(definition, "SimdMOVI1") && definition.Operands is [_, _, Immediate scalar])
            {
                bits = (uint)scalar.Value | ((ulong)(uint)scalar.Value << 32);
                simd = true;
                return true;
            }
            if (definition is not { OpCode: OpCode.Move, Operands: [_, var source] })
                return false;
            operand = source;
        }
        switch (operand)
        {
            case DoubleLiteral literal:
                bits = unchecked((ulong)BitConverter.DoubleToInt64Bits(literal.Value));
                return true;
            case Immediate immediate:
                bits = immediate.UnsignedValue;
                return true;
            default:
                return false;
        }
    }
}
