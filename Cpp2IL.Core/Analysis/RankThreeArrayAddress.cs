using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Prove the row-major address ((i*length1+j)*length2+k)*elementSize of a rank-three array.</summary>
internal static class RankThreeArrayAddress
{
    internal static (LocalVariable Array, IOperand[] Indices)? ElementOf(MemoryOperand memory,
        Dictionary<LocalVariable, Instruction?> definitions, Dictionary<LocalVariable, (LocalVariable Array, int Dimension)> lengths,
        int pointerSize, long elementsOffset)
    {
        LocalVariable? array = null;
        IOperand? scaled = null;
        long constant = memory.Addend;
        var seen = new HashSet<LocalVariable>();
        bool Peel(IOperand operand, int depth)
        {
            if (depth > 12) return false;
            if (operand is Immediate immediate) { constant += immediate.Value; return true; }
            if (operand is not LocalVariable local) return false;
            if (local.Type is ArrayTypeAnalysisContext { Rank: 3 } && array == null) { array = local; return true; }
            if (!seen.Add(local)) return false;
            if (definitions.TryGetValue(local, out var definition))
            {
                if (definition is { OpCode: OpCode.Move, Operands: [_, var source] }) return Peel(source, depth + 1);
                if (definition is { OpCode: OpCode.Add, Operands: [_, var a, var b] })
                {
                    if (array == null) return Peel(a, depth + 1) && Peel(b, depth + 1);
                    // The array base is already separated: preserve the complete unscaled byte index.
                    if (scaled != null) return false;
                    scaled = local;
                    return true;
                }
            }
            if (scaled != null) return false;
            scaled = local;
            return true;
        }
        if (memory.Base == null || !Peel(memory.Base, 0) || array?.Type is not ArrayTypeAnalysisContext arrayType || constant < elementsOffset)
            return null;
        var size = arrayType.ElementType.IsValueType ? Utils.TypeSizes.UnboxedSize(arrayType.ElementType, pointerSize) : pointerSize;
        if (size <= 0 || (constant - elementsOffset) % size != 0) return null;
        var constantIndex = (constant - elementsOffset) / size;
        IOperand? flat;
        if (memory.Index != null)
        {
            if (scaled != null || System.Math.Max(memory.Scale, 1) != size) return null;
            flat = memory.Index;
        }
        else if (size == 1) flat = scaled;
        else if (scaled is LocalVariable scaledLocal && definitions.TryGetValue(scaledLocal, out var scaling))
            flat = scaling switch {
                { OpCode: OpCode.ShiftLeft, Operands: [_, var input, Immediate { Value: >= 0 and < 32 } shift] } when (1L << (int)shift.Value) == size && scaling.IntegerShiftWidth != 32 => input,
                { OpCode: OpCode.Multiply, Operands: [_, var input, Immediate factor] } when factor.Value == size && scaling.IntegerArithmeticWidth != 32 => input,
                _ => null
            };
        else return null;
        if (flat == null) return null;

        IOperand Unwrap(IOperand operand)
        {
            var visited = new HashSet<LocalVariable>();
            while (operand is LocalVariable local && visited.Add(local) && definitions.TryGetValue(local, out var d)
                   && d is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }) operand = copied;
            return operand;
        }
        bool IsLength(IOperand operand, int dimension) => Unwrap(operand) is LocalVariable local
            && lengths.TryGetValue(local, out var info) && ReferenceEquals(info.Array, array) && info.Dimension == dimension;
        (IOperand Prefix, IOperand Last)? Split(IOperand operand, int dimension, int depth = 0)
        {
            if (depth > 12 || Unwrap(operand) is not LocalVariable local || !definitions.TryGetValue(local, out var d)) return null;
            if (d is { OpCode: OpCode.Multiply, Operands: [_, var a, var b] } && d.IntegerArithmeticWidth != 32)
            {
                if (IsLength(a, dimension)) return (b, new Immediate(0));
                if (IsLength(b, dimension)) return (a, new Immediate(0));
            }
            if (d is { OpCode: OpCode.Add, Operands: [_, var left, var right] } && d.IntegerArithmeticWidth != 32)
            {
                foreach (var (product, last) in new[] { (left, right), (right, left) })
                    if (Split(product, dimension, depth + 1) is { Last: Immediate { Value: 0 } } part)
                        return (part.Prefix, last);
            }
            return null;
        }
        if (Split(flat, 2) is not var (firstTwo, lastIndex) || Split(firstTwo, 1) is not var (first, second)) return null;
        // IL2CPP can fold a constant final dimension into the memory displacement,
        // e.g. [array + 0x28 + ((i*len1+j)*len2)*8] is array[i,j,1].
        if (constantIndex != 0)
        {
            if (lastIndex is not Immediate { Value: >= 0 and <= int.MaxValue } last
                || constantIndex > int.MaxValue - last.Value) return null;
            lastIndex = new Immediate(last.Value + constantIndex);
        }
        var i = RectangularArrayAddress.Index32(first, definitions);
        var j = RectangularArrayAddress.Index32(second, definitions);
        var k = RectangularArrayAddress.Index32(lastIndex, definitions);
        return i == null || j == null || k == null ? null : (array, [i, j, k]);
    }
}
