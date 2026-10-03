using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Decode length1 * row * elementSize + constant column, including shifted and bit-inserted forms.</summary>
internal static class RectangularConstantRow
{
    internal readonly record struct Linear(long LengthFactor, long Constant);

    public static Linear? Decode(IOperand operand, LocalVariable array,
        Dictionary<LocalVariable, Instruction?> definitions,
        Dictionary<LocalVariable, (LocalVariable Array, int Dimension)> lengths, int depth = 0)
    {
        if (depth > 20) return null;
        if (operand is Immediate immediate) return immediate.Value >= 0 ? new(0, immediate.Value) : null;
        if (operand is not LocalVariable local) return null;
        if (lengths.TryGetValue(local, out var length) && length.Dimension == 1 && ReferenceEquals(length.Array, array)) return new(1, 0);
        if (!definitions.TryGetValue(local, out var d) || d == null) return null;
        Linear? Part(IOperand o) => Decode(o, array, definitions, lengths, depth + 1);
        if (d is { OpCode: OpCode.Move, Operands: [_, var copied] }) return Part(copied);
        if (d is { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext { FullName: "System.Int64" or "System.UInt64" }, var widened] }) return Part(widened);
        if (d.Operands is not [_, var left, var right]) return null;
        var a = Part(left);
        if (d.OpCode == OpCode.And && right is Immediate mask && a is { } unmasked
            && (mask.Value == -1 || mask.Value >= 0 && (Maximum(unmasked) & ~mask.Value) == 0 && (mask.Value & (mask.Value + 1)) == 0)) return a;
        var b = Part(right);
        if (a is not { } x || b is not { } y) return null;
        try
        {
            checked
            {
                Linear? result = d.OpCode switch
                {
                    OpCode.Add => new(x.LengthFactor + y.LengthFactor, x.Constant + y.Constant),
                    OpCode.Multiply when y.LengthFactor == 0 => new(x.LengthFactor * y.Constant, x.Constant * y.Constant),
                    OpCode.Multiply when x.LengthFactor == 0 => new(y.LengthFactor * x.Constant, y.Constant * x.Constant),
                    OpCode.ShiftLeft when d.IntegerShiftWidth != 32 && y.LengthFactor == 0 && y.Constant is >= 0 and <= 31 => new(x.LengthFactor * (1L << (int)y.Constant), x.Constant * (1L << (int)y.Constant)),
                    OpCode.ShiftRightUnsigned when y.LengthFactor == 0 && y.Constant is >= 0 and <= 31
                        && x.LengthFactor % (1L << (int)y.Constant) == 0 && x.Constant % (1L << (int)y.Constant) == 0
                        => new(x.LengthFactor >> (int)y.Constant, x.Constant >> (int)y.Constant),
                    OpCode.Or when y.LengthFactor == 0 => DisjointOr(x, y.Constant),
                    OpCode.Or when x.LengthFactor == 0 => DisjointOr(y, x.Constant),
                    _ => null
                };
                return result is { } value && Maximum(value) >= 0 ? result : null;
            }
        }
        catch (System.OverflowException) { return null; }
    }

    private static long Maximum(Linear value)
    {
        try { return checked(value.LengthFactor * int.MaxValue + value.Constant); }
        catch (System.OverflowException) { return -1; }
    }

    private static Linear? DisjointOr(Linear value, long bits)
    {
        if (value.LengthFactor <= 0) return null;
        var alignment = value.LengthFactor & -value.LengthFactor;
        if (bits >= alignment || value.Constant >= alignment || (bits & value.Constant) != 0) return null;
        return new(value.LengthFactor, value.Constant | bits);
    }
}
