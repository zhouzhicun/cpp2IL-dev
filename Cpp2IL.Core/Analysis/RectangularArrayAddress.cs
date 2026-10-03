using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

internal static class RectangularArrayAddress
{
    // [array + 0x20 + (i * length1 + j) * size]: the array and the two indices
    internal static (LocalVariable Array, IOperand First, IOperand Second)? ElementOf(MemoryOperand memory, Dictionary<LocalVariable, Instruction?> definitions,
        Dictionary<LocalVariable, (LocalVariable Array, int Dimension)> lengths, int pointerSize, long elementsOffset)
        => Decode(memory, definitions, lengths, pointerSize, elementsOffset, false, out _);

    internal static (LocalVariable Array, IOperand First, IOperand Second, long Offset)? FieldOf(MemoryOperand memory,
        Dictionary<LocalVariable, Instruction?> definitions,
        Dictionary<LocalVariable, (LocalVariable Array, int Dimension)> lengths, int pointerSize, long elementsOffset)
        => Decode(memory, definitions, lengths, pointerSize, elementsOffset, true, out var offset) is { } element
            ? (element.Array, element.First, element.Second, offset) : null;

    private static (LocalVariable Array, IOperand First, IOperand Second)? Decode(MemoryOperand memory,
        Dictionary<LocalVariable, Instruction?> definitions,
        Dictionary<LocalVariable, (LocalVariable Array, int Dimension)> lengths, int pointerSize, long elementsOffset,
        bool includeField, out long fieldOffset)
    {
        fieldOffset = 0;
        // peel the base: sums of the array, constants, and one scaled term
        LocalVariable? array = null;
        IOperand? scaledTerm = null;
        var extraTerms = new List<IOperand>();
        var constant = memory.Addend;
        var visited = new HashSet<LocalVariable>();

        bool Peel(IOperand operand, int depth)
        {
            if (depth > 8)
                return false;
            switch (operand)
            {
                case LocalVariable { Type: ArrayTypeAnalysisContext { Rank: 2 } } candidate when array == null:
                    array = candidate;
                    return true;
                case Immediate immediate:
                    constant += immediate.Value;
                    return true;
                case FieldReference field when array == null:
                    // Copy propagation may inline a field load into the address while bounds still use its captured local.
                    array = lengths.Values.Select(v => v.Array).FirstOrDefault(a => definitions.TryGetValue(a, out var d)
                        && d is { OpCode: OpCode.Move, Operands: [_, FieldReference original] }
                        && ReferenceEquals(field.Field, original.Field) && (field.Field.IsStatic || ReferenceEquals(field.Local, original.Local)));
                    return array != null;
                case LocalVariable local when definitions.TryGetValue(local, out var copy) && copy is { OpCode: OpCode.Move, Operands: [_, var source] }
                    && visited.Add(local):
                    return Peel(source, depth + 1);
                case LocalVariable local when visited.Add(local) && definitions.TryGetValue(local, out var definition) && definition is { OpCode: OpCode.Add, Operands: [_, var left, var right] }:
                    return Peel(left, depth + 1) && Peel(right, depth + 1);
                case LocalVariable local when scaledTerm == null:
                    scaledTerm = local;
                    return true;
                case LocalVariable local when extraTerms.Count == 0:
                    extraTerms.Add(local);
                    return true;
                default:
                    return false;
            }
        }

        if (memory.Base == null || !Peel(memory.Base, 0) || array == null || constant < elementsOffset)
            return null;

        var elementType = ((ArrayTypeAnalysisContext)array.Type!).ElementType;
        var size = elementType.IsValueType ? Utils.TypeSizes.UnboxedSize(elementType, pointerSize) : pointerSize;
        if (size <= 0)
            return null;
        if (includeField)
        {
            fieldOffset = (constant - elementsOffset) % size;
            constant -= fieldOffset;
        }

        // forms: (i * length1 + j) * size as one shifted/multiplied term; length1 * (i * size) with j folded into
        // the constant; or length1 * (i * size) plus j * size as two terms
        var terms = new List<IOperand>();
        if (scaledTerm != null)
            terms.Add(scaledTerm);
        if (memory.Index != null && !ReferenceEquals(scaledTerm, memory.Index))
            terms.Add(memory.Index);
        foreach (var extra in extraTerms)
            terms.Add(extra);
        if (terms.Count > 2)
            return null;

        long rowBytes = 0, columnBytes = constant - elementsOffset;
        var constantRow = terms.Count > 0;
        foreach (var term in terms)
        {
            var linear = RectangularConstantRow.Decode(term, array, definitions, lengths);
            if (linear is not { } value) { constantRow = false; break; }
            var scale = ReferenceEquals(term, memory.Index) ? System.Math.Max(memory.Scale, 1) : 1;
            try { checked { rowBytes += value.LengthFactor * scale; columnBytes += value.Constant * scale; } }
            catch (System.OverflowException) { constantRow = false; break; }
        }
        if (constantRow && rowBytes % size == 0 && columnBytes % size == 0
            && rowBytes / size is >= 0 and <= int.MaxValue && columnBytes / size is >= 0 and <= int.MaxValue)
            return (array, new Immediate(rowBytes / size), new Immediate(columnBytes / size));

        // Byte/bool elements have no shift or multiply-by-size instruction. Peeling the base may
        // split i*length1+j into two terms, in either order. Still require the same array's row stride.
        if (size == 1 && terms.Count > 0)
        {
            IOperand? byteRow = null, byteColumn = null;
            var valid = true;
            foreach (var term in terms)
            {
                if (ReferenceEquals(term, memory.Index) && memory.Scale > 1) { valid = false; break; }
                if (Decompose(term, definitions, lengths, array) is var (row, column))
                {
                    if (byteRow != null) { valid = false; break; }
                    byteRow = row;
                    if (column is not Immediate { Value: 0 })
                    {
                        if (byteColumn != null) { valid = false; break; }
                        byteColumn = column;
                    }
                }
                else
                {
                    if (byteColumn != null) { valid = false; break; }
                    byteColumn = term;
                }
            }
            if (valid && byteRow != null)
            {
                byteColumn ??= new Immediate(0);
                var extra = constant - elementsOffset;
                if (extra != 0)
                {
                    if (byteColumn is Immediate column) byteColumn = new Immediate(column.Value + extra);
                    else valid = false;
                }
                var rowWord = Index32(byteRow, definitions);
                var columnWord = Index32(byteColumn, definitions);
                if (valid && rowWord != null && columnWord != null) return (array, rowWord, columnWord);
            }
        }

        IOperand? rowIndex = terms.Count == 0 ? new Immediate(0) : null, columnIndex = null;
        var columnFromConstant = (constant - elementsOffset);
        foreach (var term in terms)
        {
            if (memory.Index != null && ReferenceEquals(term, memory.Index) && System.Math.Max(memory.Scale, 1) == size)
            {
                // the operand's own scale applied: the term is the flat index or the column
                if (Decompose(term, definitions, lengths, array) is var (i, j))
                {
                    rowIndex = i;
                    columnIndex = j;
                }
                else if (terms.Count == 2)
                    columnIndex = term;
                else
                    return null;
                continue;
            }

            if (term is not LocalVariable termLocal || !definitions.TryGetValue(termLocal, out var termDefinition) || termDefinition == null)
                return null;

            IOperand? scaledValue = termDefinition switch
            {
                { OpCode: OpCode.ShiftLeft, Operands: [_, var shiftedValue, Immediate shift] } when (1L << (int)shift.Value) == size => shiftedValue,
                { OpCode: OpCode.Multiply, Operands: [_, var multipliedValue, Immediate factor] } when factor.Value == size => multipliedValue,
                _ => null
            };

            switch (termDefinition)
            {
                case not null when scaledValue != null:
                    if (Decompose(scaledValue, definitions, lengths, array) is var (i2, j2))
                    {
                        rowIndex = i2;
                        columnIndex = j2;
                    }
                    else if (terms.Count == 2)
                        columnIndex = scaledValue;
                    else
                        return null;
                    break;
                case { OpCode: OpCode.Multiply, Operands: [_, var factorA, var factorB] }:
                {
                    // length1 * (i * size): the row index pre-scaled
                    var (lengthOperand, scaledRow) = IsLength(factorA, lengths, array) ? (factorA, factorB) : (factorB, factorA);
                    if (!IsLength(lengthOperand, lengths, array))
                        return null;
                    if (scaledRow is Immediate { Value: var rowTimesSize } && rowTimesSize % size == 0)
                        rowIndex = new Immediate(rowTimesSize / size);
                    else if (scaledRow is LocalVariable scaledRowLocal && definitions.TryGetValue(scaledRowLocal, out var rowDefinition)
                        && rowDefinition is { OpCode: OpCode.ShiftLeft or OpCode.Multiply, Operands: [_, var row, Immediate rowFactor] }
                        && (rowDefinition.OpCode == OpCode.ShiftLeft ? 1L << (int)rowFactor.Value : rowFactor.Value) == size)
                        rowIndex = row;
                    else
                        return null;
                    break;
                }
                default:
                    return null;
            }
        }

        if (rowIndex == null)
            return null;
        if (columnIndex == null)
        {
            if (columnFromConstant < 0 || columnFromConstant % size != 0)
                return null;
            columnIndex = new Immediate(columnFromConstant / size);
        }
        else if (columnFromConstant != 0)
        {
            if (columnIndex is not Immediate column || columnFromConstant % size != 0) return null;
            columnIndex = new Immediate(column.Value + columnFromConstant / size);
        }

        var row32 = Index32(rowIndex, definitions);
        var column32 = Index32(columnIndex, definitions);
        return row32 == null || column32 == null ? null : (array, row32, column32);
    }

    private static bool IsLength(IOperand operand, Dictionary<LocalVariable, (LocalVariable Array, int Dimension)> lengths, LocalVariable array) =>
        operand is LocalVariable local && lengths.TryGetValue(local, out var length) && length.Dimension == 1 && ReferenceEquals(length.Array, array);

    // flat = i * length1 + j (either order, either factor order)
    private static (IOperand Row, IOperand Column)? Decompose(IOperand flat, Dictionary<LocalVariable, Instruction?> definitions, Dictionary<LocalVariable, (LocalVariable Array, int Dimension)> lengths, LocalVariable array)
    {
        if (IsLength(flat, lengths, array)) return (new Immediate(1), new Immediate(0));
        if (flat is LocalVariable productOnly && definitions.TryGetValue(productOnly, out var productOnlyDefinition)
            && productOnlyDefinition is { OpCode: OpCode.Multiply, Operands: [_, var a, var b] })
        {
            if (IsLength(a, lengths, array)) return (b, new Immediate(0));
            if (IsLength(b, lengths, array)) return (a, new Immediate(0));
        }
        if (flat is not LocalVariable flatLocal || !definitions.TryGetValue(flatLocal, out var flatDefinition)
            || flatDefinition is not { OpCode: OpCode.Add, Operands: [_, var addLeft, var addRight] })
            return null;

        foreach (var (product, other) in new[] { (addLeft, addRight), (addRight, addLeft) })
        {
            if (product is not LocalVariable productLocal || !definitions.TryGetValue(productLocal, out var productDefinition)
                || productDefinition is not { OpCode: OpCode.Multiply, Operands: [_, var factorA, var factorB] })
                continue;

            foreach (var (length, rowIndex) in new[] { (factorA, factorB), (factorB, factorA) })
                if (IsLength(length, lengths, array))
                    return (rowIndex, other);
        }

        return null;
    }

    internal static IOperand? Index32(IOperand operand, Dictionary<LocalVariable, Instruction?> definitions)
    {
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && seen.Add(local))
        {
            if (local.Type?.FullName is "System.Int32" or "System.UInt32" || local.Type?.IsEnumType == true) return local;
            if (!definitions.TryGetValue(local, out var definition)) return null;
            // A high word can remain typed Int64 after LSR/ASR Xn, #32.
            // Its numeric range still fits one index word. Preserve the captured
            // value; the managed array call narrows its argument to Int32.
            // Counts outside 32..63 must not be accepted (ARM masks the count).
            if (local.Type?.FullName is "System.Int64" or "System.UInt64"
                && (definition is { OpCode: OpCode.ShiftRight or OpCode.ShiftRightUnsigned,
                        IntegerShiftWidth: 64, Operands: [_, _, Immediate { Value: >= 32 and < 64 }] }
                    || definition is { OpCode: OpCode.And, IntegerArithmeticWidth: 64,
                        Operands: [_, _, Immediate { Value: >= 0 and <= uint.MaxValue }] })) return local;
            if (definition is { OpCode: OpCode.Move, Operands: [_, var copied] }) { operand = copied; continue; }
            if (definition is { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext { FullName: "System.Int64" }, LocalVariable { Type.FullName: "System.Int32" } word] }) return word;
            if (definition is { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext { FullName: "System.UInt64" }, LocalVariable { Type.FullName: "System.UInt32" } unsignedWord] }) return unsignedWord;
            if (definition is { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext { FullName: "System.Int64" },
                LocalVariable { Type.FullName: "System.Int32" } signedInput, TypeAnalysisContext { FullName: "System.Int32" }] }) return signedInput;
            if (definition is { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext { FullName: "System.UInt64" },
                LocalVariable { Type.FullName: "System.UInt32" } unsignedInput, TypeAnalysisContext { FullName: "System.UInt32" }] }) return unsignedInput;
            return null;
        }
        return operand is Immediate { Value: >= int.MinValue and <= int.MaxValue } ? operand : null;
    }
}
