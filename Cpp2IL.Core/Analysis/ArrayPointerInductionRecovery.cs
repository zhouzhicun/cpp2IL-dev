using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Replace a proven array element pointer recurrence by the corresponding element index recurrence.</summary>
internal static class ArrayPointerInductionRecovery
{
    public static bool Run(MethodAnalysisContext method)
    {
        var changed = false;
        foreach (var phi in method.ControlFlowGraph!.Instructions.Where(i => i.OpCode == OpCode.Phi).ToArray())
        {
            var context = new MatchContext(method);
            if (phi.Operands is not [LocalVariable pointer, LocalVariable, LocalVariable]
                || context.MultiplyDefined.Contains(pointer) || context.HomeBlock[phi].Predecessors.Count != 2)
                continue;
            for (var incoming = 1; incoming <= 2; incoming++)
            {
                var initial = (LocalVariable)phi.Operands[incoming];
                var next = (LocalVariable)phi.Operands[3 - incoming];
                if (context.MultiplyDefined.Contains(next) || !context.Definitions.TryGetValue(next, out var increment)
                    || increment is not { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, LocalVariable basis, Immediate step] }
                    || !ReferenceEquals(basis, pointer))
                    continue;
                LocalVariable? array = null;
                IOperand? index = null;
                long offset = 0;
                var scale = 1;
                if (!ReadAddress(initial, context, ref array, ref index, ref offset, ref scale, 0)
                    || array?.Type is not SzArrayTypeAnalysisContext arrayType || index == null)
                    continue;
                if (arrayType.ElementType is { IsValueType: true, IsEnumType: false }
                    && ArrayRecovery.ElementSize(arrayType.ElementType, method.AppContext.Binary.PointerSizeBytes) == 0
                    && RecoverStructFields(method, context, phi, incoming, pointer, next, increment,
                        array, arrayType.ElementType, index, offset, scale, step.Value))
                {
                    changed = true;
                    break;
                }
                if (offset != 4L * method.AppContext.Binary.PointerSizeBytes) continue;
                var size = ArrayRecovery.ElementSize(arrayType.ElementType, method.AppContext.Binary.PointerSizeBytes);
                if (size == 0 || scale != size || step.Value == 0 || step.Value % size != 0
                    || step.Value / size is < int.MinValue or > int.MaxValue)
                    continue;
                // No escaping pointers or other arithmetic: every surviving use must be an element load/store,
                // the increment, or the feedback edge. Reject before mutating any part of the graph.
                if (context.Readers.GetValueOrDefault(next)?.Any(i => !ReferenceEquals(i, phi)) == true)
                    continue;
                var accesses = new List<(Instruction Instruction, int Operand)>();
                var valid = true;
                foreach (var reader in context.Readers.GetValueOrDefault(pointer) ?? [])
                {
                    if (ReferenceEquals(reader, increment)) continue;
                    for (var i = 0; i < reader.Operands.Count; i++)
                    {
                        var operand = reader.Operands[i];
                        if (operand is MemoryOperand { Base: LocalVariable b, Index: null, Addend: 0, Scale: 0 } && ReferenceEquals(b, pointer))
                        {
                            if (reader.OpCode != OpCode.Move || reader.MemoryAccessSize != size
                                || reader.NativeMemoryAccess is { Ordered: true }) valid = false;
                            accesses.Add((reader, i));
                        }
                        else if (MatchContext.ReadLocals(new Instruction(-1, OpCode.Return, operand)).Contains(pointer))
                            valid = false;
                    }
                }
                if (!valid || accesses.Count == 0) continue;
                phi.SetOperand(incoming, index);
                if (index is LocalVariable { Type: null } word) word.Type = method.AppContext.SystemTypes.SystemInt32Type;
                pointer.Type = next.Type = method.AppContext.SystemTypes.SystemInt32Type;
                increment.SetOperand(2, new Immediate(step.Value / size));
                foreach (var (instruction, operand) in accesses)
                    instruction.SetOperand(operand, new ArrayAccess(array, pointer));
                changed = true;
                break;
            }
        }
        return changed;
    }

    // Some native loops carry both the checked element index and an interior pointer Phi.
    // A byte load through that pointer is a managed field only when the two recurrences,
    // the array bounds guard, and the metadata field span all agree.
    private static bool RecoverStructFields(MethodAnalysisContext method, MatchContext context, Instruction pointerPhi,
        int incoming, LocalVariable pointer, LocalVariable next, Instruction increment, LocalVariable array,
        TypeAnalysisContext element, IOperand initialIndex, long offset, int scale, long step)
    {
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var size = ArrayRecovery.MetadataElementSize(element, pointerSize);
        if (size <= 0 || size > int.MaxValue || scale != size || step != size
            || offset < 4L * pointerSize || offset >= 4L * pointerSize + size
            || initialIndex is not LocalVariable start
            || context.Readers.GetValueOrDefault(next)?.Any(i => !ReferenceEquals(i, pointerPhi)) == true)
            return false;
        var header = context.HomeBlock[pointerPhi];
        var indexPhi = header.Instructions.FirstOrDefault(i => i is { OpCode: OpCode.Phi, Operands: [LocalVariable, LocalVariable, LocalVariable] }
            && i.Operands[incoming] is LocalVariable candidate && SameWord(start, candidate, context)
            && i.Operands[3 - incoming] is LocalVariable indexNext
            && context.Definitions.TryGetValue(indexNext, out var advance)
            && advance is { OpCode: OpCode.Add, Operands: [_, LocalVariable indexBasis, Immediate { Value: 1 }] }
            && ReferenceEquals(indexBasis, i.Operands[0]));
        if (indexPhi?.Destination is not LocalVariable index || context.MultiplyDefined.Contains(index)) return false;

        var accesses = new List<(Instruction Instruction, int Operand, FieldAnalysisContext Field, int FieldOffset)>();
        foreach (var reader in context.Readers.GetValueOrDefault(pointer) ?? [])
        {
            if (ReferenceEquals(reader, increment)) continue;
            var seen = false;
            for (var n = 0; n < reader.Operands.Count; n++)
            {
                var operand = reader.Operands[n];
                if (operand is MemoryOperand { Base: LocalVariable basis, Index: null, Scale: 0 } memory
                    && ReferenceEquals(basis, pointer))
                {
                    var fieldOffset = offset - 4L * pointerSize + memory.Addend;
                    var width = reader.MemoryAccessSize;
                    if (reader.OpCode != OpCode.Move || width <= 0 || fieldOffset < 0 || fieldOffset + width > size
                        || reader.NativeMemoryAccess is not { Ordered: false, Signed: false } native
                        || native.ByteCount != width || native.Floating
                        || RecursiveFieldAccess.Path(element, fieldOffset, width, pointerSize, 0) is not { Count: 1 } path
                        || TypeSizes.SizeAndAlignment(path[0].Field.FieldType, pointerSize)?.Size != width
                        || !ArrayElementAddressRecovery.CheckedElementStore(reader, array, index, context))
                        return false;
                    accesses.Add((reader, n, path[0].Field, checked((int)fieldOffset)));
                    seen = true;
                }
                else if (MatchContext.ReadLocals(new Instruction(-1, OpCode.Return, operand)).Contains(pointer))
                    return false;
            }
            if (!seen) return false;
        }
        if (accesses.Count == 0) return false;
        foreach (var (instruction, operand, field, fieldOffset) in accesses)
        {
            var owner = new LocalVariable("elementFieldOwner" + method.Locals.Count,
                new Register(null, "ELEMENT_FIELD_" + method.Locals.Count), new ByRefTypeAnalysisContext(element));
            method.Locals.Add(owner);
            context.InsertBefore(instruction, new Instruction(-1, OpCode.Move, owner,
                new AddressOf(new ArrayAccess(array, index))) { Address = instruction.Address });
            instruction.SetOperand(operand, new FieldReference(field, owner, fieldOffset));
        }
        return true;
    }

    private static bool SameWord(LocalVariable a, LocalVariable b, MatchContext context)
        => WordRoot(a, context, 0) is { } root && ReferenceEquals(root, WordRoot(b, context, 0));

    private static LocalVariable? WordRoot(LocalVariable local, MatchContext context, int depth)
    {
        if (depth > 8 || context.MultiplyDefined.Contains(local)) return null;
        if (!context.Definitions.TryGetValue(local, out var definition)) return local;
        if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] })
            return WordRoot(source, context, depth + 1);
        if (definition is { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext target, LocalVariable converted, ..] }
            && target.FullName is "System.Int32" or "System.UInt32"
            && converted.Type?.FullName is "System.Int32" or "System.UInt32")
            return WordRoot(converted, context, depth + 1);
        return local;
    }

    private static bool ReadAddress(IOperand value, MatchContext context, ref LocalVariable? array,
        ref IOperand? index, ref long offset, ref int scale, int depth)
    {
        if (depth > 8) return false;
        if (value is Immediate constant) { offset += constant.Value; return true; }
        if (value is not LocalVariable local || context.MultiplyDefined.Contains(local)) return false;
        if (local.Type is SzArrayTypeAnalysisContext)
        {
            if (array != null) return false;
            array = local; return true;
        }
        if (context.Definitions.TryGetValue(local, out var definition))
        {
            if (definition is { OpCode: OpCode.Move, Operands: [_, var source] })
                return ReadAddress(source, context, ref array, ref index, ref offset, ref scale, depth + 1);
            if (definition is { OpCode: OpCode.Add, Operands: [_, var left, var right] })
                return ReadAddress(left, context, ref array, ref index, ref offset, ref scale, depth + 1)
                    && ReadAddress(right, context, ref array, ref index, ref offset, ref scale, depth + 1);
            if (definition is { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable scalar, Immediate { Value: >= 0 and <= 3 } amount] }
                && index == null && WordIndex(scalar, context, 0) is { } word)
            {
                index = word; scale = 1 << (int)amount.Value; return true;
            }
        }
        if (index != null || WordIndex(local, context, 0) is not { } unscaled) return false;
        index = unscaled; return true;
    }

    // Native W arithmetic proves a 32-bit scalar even before general type inference has
    // named the local. An explicit widening conversion keeps the same element index;
    // arbitrary 64-bit arithmetic or a truncation does not establish that equivalence.
    private static LocalVariable? WordIndex(LocalVariable local, MatchContext context, int depth)
    {
        if (depth > 8 || context.MultiplyDefined.Contains(local)) return null;
        if (local.Type?.FullName is "System.Int32" or "System.UInt32") return local;
        if (!context.Definitions.TryGetValue(local, out var definition)) return null;
        if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }) return WordIndex(source, context, depth + 1);
        if (definition is { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext target, LocalVariable original, ..] }
            && target.FullName is "System.Int64" or "System.UInt64"
            && original.Type?.FullName is "System.Int32" or "System.UInt32") return original;
        if (local.Type == null && definition.IntegerArithmeticWidth == 32
            && definition.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply) return local;
        return null;
    }
}
