using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Promote a proved full native value copy to a checked array-element assignment before SSA is removed.</summary>
internal static class AggregateArrayStoreRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var candidates = method.ControlFlowGraph!.Instructions.Where(i => (i.AggregateStoreSize > 0 || i.NativeMemoryAccess is { Ordered: false, Signed: false }) && i.OpCode == OpCode.Move).ToArray();
        if (candidates.Length == 0) return false;
        var context = new MatchContext(method); var changed = false;
        foreach (var store in candidates)
        {
            if (RecoverPackedElement(store, context))
            {
                changed = true;
                continue;
            }
            if (store.Operands is not [MemoryOperand rawMemory, LocalVariable value]
                || TryAccess(rawMemory, value, store.AggregateStoreSize > 0 ? store.AggregateStoreSize : store.NativeMemoryAccess!.ByteCount, store, context) is not { } access) continue;
            store.SetOperand(0, ManagedIndex(access, store, context));
            changed = true;
        }
        return changed;
    }

    // A complete 4/8-byte value type is often carried in one W/X register. The register's
    // integer type describes its bits, not the managed array element. Rebuild only layouts
    // whose primitive fields cover every byte, using the guarded native element address.
    private static bool RecoverPackedElement(Instruction store, MatchContext context)
    {
        if (!context.Method.AppContext.Binary.IsLittleEndian
            || store is not { OpCode: OpCode.Move, Operands: [MemoryOperand raw, LocalVariable bits],
                NativeMemoryAccess: { Ordered: false, Signed: false, Floating: false } native }
            || native.ByteCount is not (4 or 8) || native.RegisterWidth != native.ByteCount * 8
            || store.MemoryAccessSize != native.ByteCount
            || bits.Type?.FullName is { } bitsType
                && (native.ByteCount == 4 ? bitsType is not ("System.Int32" or "System.UInt32")
                    : bitsType is not ("System.Int64" or "System.UInt64")))
            return false;
        var width = native.ByteCount;
        var pointerSize = context.Method.AppContext.Binary.PointerSizeBytes;
        var memory = new MemoryOperand(raw.Base, raw.Index, raw.Addend, raw.Scale);
        if (ArrayAddress(memory, store, pointerSize * 8, context) is not
                { Base: LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array } address
            || arrayType.ElementType is not { IsValueType: true } element || ScalarMemoryRecovery.IsScalar(element)
            || element.HasAnyGenericParameters() || TypeSizes.UnboxedSize(element, pointerSize) != width
            || address.Addend != 4L * pointerSize
            || Index(address, store, width, pointerSize * 8, context) is not { } index
            || !ArrayElementAddressRecovery.CheckedElementStore(store, array, index, context)
            || PrimitiveLayout(element, width, pointerSize) is not { } layout)
            return false;

        var method = context.Method;
        // A single native transfer from another element is a managed value copy,
        // including private fields. Keep the original load as the value snapshot;
        // decomposing it into cross-type private stfld operations is not legal CIL.
        if (TryWholeElementCopy(bits, element, width, store, context))
        {
            store.SetOperands(ManagedIndex(new ArrayAccess(array, index), store, context), bits);
            store.MemoryAccessSize = 0; store.NativeMemoryAccess = null; store.AggregateStoreSize = width;
            context.Rewrote(store);
            return true;
        }
        var block = context.HomeBlock[store];
        var at = block.Instructions.IndexOf(store);
        var value = context.NewLocal("packedElement", element);
        method.Locals.Add(value);
        var inserted = new List<Instruction>();
        var integer = bits.Type ?? (width == 4 ? method.AppContext.SystemTypes.SystemInt32Type : method.AppContext.SystemTypes.SystemInt64Type);
        // An untyped W/X register still has exactly these native bits. Keep that
        // representation explicit so a later field resolver cannot call it an object.
        bits.Type ??= integer;
        foreach (var (offset, field, fieldWidth) in layout)
        {
            IOperand part = bits;
            if (offset != 0)
            {
                var shifted = context.NewLocal("packedBits", integer);
                method.Locals.Add(shifted);
                inserted.Add(new Instruction(-1, OpCode.ShiftRightUnsigned, shifted, bits, new Immediate(offset * 8))
                    { Address = store.Address, IntegerShiftWidth = width * 8 });
                part = shifted;
            }
            var scalar = context.NewLocal("packedField", field.FieldType);
            method.Locals.Add(scalar);
            // A same-width register copy is a value snapshot. Keep it as a local read:
            // post-SSA copy propagation can otherwise inline the original native
            // array load into a synthetic Convert with no memory-width provenance.
            inserted.Add(fieldWidth == width && offset == 0 && field.FieldType.FullName == integer.FullName
                ? new Instruction(-1, OpCode.ReadLocal, scalar, part) { Address = store.Address }
                : new Instruction(-1, OpCode.Convert, scalar, field.FieldType, part, integer) { Address = store.Address });
            inserted.Add(new Instruction(-1, OpCode.Move, new FieldReference(field, value, field.Offset), scalar)
                { Address = store.Address });
        }
        block.Instructions.InsertRange(at, inserted);
        store.SetOperands(ManagedIndex(new ArrayAccess(array, index), store, context), value);
        store.MemoryAccessSize = 0;
        store.NativeMemoryAccess = null;
        store.AggregateStoreSize = width;
        context.Rewrote(store);
        return true;
    }

    private static bool TryWholeElementCopy(LocalVariable bits, TypeAnalysisContext element, int width,
        Instruction store, MatchContext context)
    {
        if (!ArrayElementAddressRecovery.Stable(bits, context)
            || context.DistinctReaders(bits) is not { Count: 1 } readers || !ReferenceEquals(readers[0], store)
            || !context.Definitions.TryGetValue(bits, out var read) || !context.Dominates(read, store)
            || read is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand memory], AggregateStoreSize: 0,
                NativeMemoryLane: null, NativeSimdOperation: null,
                NativeMemoryAccess: { Signed: false, Floating: false, Ordered: false } native }
            || read.MemoryAccessSize != width || native.ByteCount != width || native.RegisterWidth != width * 8
            || new ArrayAddressDetector(context.Cfg, context.Method.AppContext.Binary.PointerSizeBytes).Probe(memory, read) is not { FieldOffset: 0 } proof
            || proof.ElementSize != width || !Inference.ReferenceTypeConstraints.Same(proof.ElementType, element)) return false;
        IOperand index = proof.Index;
        if (proof.ElementDelta != 0)
        {
            var type = context.Method.AppContext.SystemTypes.SystemInt64Type;
            var wide = context.NewLocal("copyIndex", type); var adjusted = context.NewLocal("copyIndex", type);
            context.Method.Locals.AddRange([wide, adjusted]);
            context.InsertBefore(read, new(-1, OpCode.Convert, wide, type, index,
                (index as LocalVariable)?.Type ?? type) { Address = read.Address });
            context.InsertBefore(read, new(-1, OpCode.Add, adjusted, wide, new Immediate(proof.ElementDelta))
                { Address = read.Address, IntegerArithmeticWidth = 64 });
            index = adjusted;
        }
        bits.Type = element;
        read.SetOperand(1, new ArrayAccess(proof.Array, index));
        read.AggregateStoreSize = width;
        context.Rewrote(read);
        return true;
    }

    private static List<(long Offset, FieldAnalysisContext Field, long Width)>? PrimitiveLayout(
        TypeAnalysisContext element, int width, int pointerSize)
    {
        var fields = GenericInstanceFieldLayout.Layout(element, pointerSize)
            .Where(f => !f.Field.IsStatic && f.Offset >= 0 && f.Offset < width)
            .Select(f => (f.Offset, f.Field, Width: TypeSizes.SizeAndAlignment(f.Type, pointerSize)?.Size ?? 0))
            .Where(f => f.Width > 0 && f.Offset + f.Width <= width
                && f.Field.FieldType.FullName is "System.Byte" or "System.SByte" or "System.Int16"
                    or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64")
            .OrderBy(f => f.Offset).ThenByDescending(f => f.Width).ToList();
        var result = new List<(long, FieldAnalysisContext, long)>();
        long position = 0;
        while (position < width)
        {
            var next = fields.FirstOrDefault(f => f.Offset == position);
            if (next.Field == null) return null;
            result.Add(next);
            position += next.Width;
        }
        return result;
    }

    internal static ArrayAccess? TryAccess(MemoryOperand rawMemory, LocalVariable value, long size, Instruction store, MatchContext context)
    {
        var pointerSize = context.Method.AppContext.Binary.PointerSizeBytes;
        if (value.Type is { } genericValue && genericValue.HasAnyGenericParameters())
        {
            if (NativeGenericValueSize.Get(context.Method, genericValue, pointerSize) != size || size <= 0
                || GenericRegion(rawMemory, checked((int)size), store, context) is not { Offset: 0 } region
                || !Inference.ReferenceTypeConstraints.Same(genericValue, region.Element)) return null;
            return region.Access;
        }
        if (value.Type is not { IsValueType: true } valueType
            || ArrayAddress(rawMemory, store, pointerSize * 8, context) is not { Base: LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array } memory
            || valueType.FullName != arrayType.ElementType.FullName || memory.Addend != 4L * pointerSize
            || TypeSizes.UnboxedSize(valueType, pointerSize) != size
            || Index(memory, store, size, pointerSize * 8, context) is not { } index
            || !ArrayElementAddressRecovery.CheckedElementStore(store, array, index, context)) return null;
        return new ArrayAccess(array, index);
    }

    // The dominating range proof makes narrowing exact. Keep the original wide snapshot and comparison:
    // re-reading its source field here could observe the _size update between the guard and the store.
    internal static ArrayAccess ManagedIndex(ArrayAccess access, Instruction before, MatchContext context)
    {
        if (access.Index is not LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" } wide) return access;
        var type = context.Method.AppContext.SystemTypes.SystemInt32Type;
        var narrow = context.NewLocal("elementIndex", type);
        context.Method.Locals.Add(narrow);
        context.InsertBefore(before, new Instruction(-1, OpCode.Convert, narrow, type, wide));
        return new ArrayAccess(access.Array, narrow);
    }

    // A native store can cover a field region instead of a complete value. Share the exact address,
    // stride and dominating range proof; the caller must separately prove that region's field layout.
    internal static (ArrayAccess Access, TypeAnalysisContext Element, long Offset)? CheckedRegion(
        MemoryOperand rawMemory, int width, Instruction store, MatchContext context)
    {
        if (GenericRegion(rawMemory, width, store, context) is { } generic) return generic;
        var pointerSize = context.Method.AppContext.Binary.PointerSizeBytes;
        const string probeKey = "aggregate-constant-region-detector";
        if (!context.Scratch.TryGetValue(probeKey, out var detector))
            context.Scratch[probeKey] = detector = new ArrayAddressDetector(context.Cfg, pointerSize);
        if (width > 0 && ((ArrayAddressDetector)detector).Probe(rawMemory, store) is
            { Index: Immediate constant, ElementDelta: 0, ElementType.IsValueType: true } proof
            && !proof.ElementType.HasAnyGenericParameters() && proof.ElementSize is > 0 and <= 4096
            && proof.FieldOffset <= proof.ElementSize - width
            && ArrayElementAddressRecovery.CheckedConstantElement(store, proof.Array, constant.Value, proof.ElementSize, context))
            return (new ArrayAccess(proof.Array, constant), proof.ElementType, proof.FieldOffset);
        if (width <= 0 || ArrayAddress(rawMemory, store, pointerSize * 8, context) is not
                { Base: LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType: { IsValueType: true } element } } array } memory
            || element is GenericParameterTypeAnalysisContext || element.HasAnyGenericParameters()
            || TypeSizes.UnboxedSize(element, pointerSize) is not (> 0 and <= 4096 and var size)
            || memory.Addend - 4L * pointerSize is var offset && (offset < 0 || offset > size - width)
            || Index(memory, store, size, pointerSize * 8, context) is not { } index
            || !ArrayElementAddressRecovery.CheckedElementStore(store, array, index, context)) return null;
        return (new ArrayAccess(array, index), element, offset);
    }

    // This returns transient lane provenance only. A consumer must prove exact
    // coverage of the registered native value extent before emitting ldelem/stobj T.
    private static (ArrayAccess Access, TypeAnalysisContext Element, long Offset)? GenericRegion(
        MemoryOperand memory, int width, Instruction access, MatchContext context)
    {
        var pointerSize = context.Method.AppContext.Binary.PointerSizeBytes;
        if (width <= 0 || pointerSize != 8
            || context.Method.GenericParameters.Count == 0 && context.Method.DeclaringType?.GenericParameters.Count is not > 0
            || ArrayAddress(memory, access, pointerSize * 8, context) is not
                { Base: LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array } resolved
            || !arrayType.ElementType.HasAnyGenericParameters()
            || NativeGenericValueSize.Get(context.Method, arrayType.ElementType, pointerSize) is not (> 0 and var size))
            return null;
        var proof = ArrayElementAddressRecovery.CheckedMemoryAccess(access, resolved, context, true);
        if (proof == null && resolved.Addend >= 4L * pointerSize && resolved.Addend < 4L * pointerSize + size
            && Index(resolved, access, size, pointerSize * 8, context) is { } checkedIndex
            && ArrayElementAddressRecovery.CheckedElementStore(access, array, checkedIndex, context))
            proof = ArrayElementAddressRecovery.CheckedMemoryAccess(access,
                new MemoryOperand(array, checkedIndex, resolved.Addend, (int)size), context, true);
        if (proof is not { } canonical) return null;
        var displacement = canonical.Addend - 4L * pointerSize;
        if (displacement < 0) return null;
        IOperand index = canonical.Index ?? new Immediate(displacement / size);
        var offset = canonical.Index == null ? displacement % size : displacement;
        return offset >= 0 && offset <= size - width
            ? (new ArrayAccess(array, index), arrayType.ElementType, offset) : null;
    }

    internal static MemoryOperand? ArrayAddress(MemoryOperand memory, Instruction store, int width, MatchContext context)
    {
        var seen = new System.Collections.Generic.HashSet<LocalVariable>();
        while (memory.Base is LocalVariable local && seen.Add(local) && ArrayElementAddressRecovery.Stable(local, context))
        {
            if (local.Type is SzArrayTypeAnalysisContext) return memory;
            if (!context.Definitions.TryGetValue(local, out var definition) || !context.Dominates(definition, store)) return null;
            if (definition is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    NativeMemoryLane: null, FloatingMoveWidth: 0, Operands: [_, LocalVariable copied] }
                && (definition.IntegerMoveWidth == 0 || definition.IntegerMoveWidth == width))
            { memory.Base = copied; continue; }
            if (definition is not { OpCode: OpCode.Add, IntegerArithmeticWidth: var bits, Operands: [_, var left, var right] } || bits != width) return null;
            if (left is Immediate) (left, right) = (right, left);
            if (right is Immediate constant)
            {
                try { memory.Addend = checked(memory.Addend + constant.Value); } catch (System.OverflowException) { return null; }
                memory.Base = left; continue;
            }
            if (right is LocalVariable { Type: SzArrayTypeAnalysisContext }) (left, right) = (right, left);
            if (memory.Index != null || left is not LocalVariable { Type: SzArrayTypeAnalysisContext } || right is not LocalVariable) return null;
            memory.Base = left; memory.Index = right; memory.Scale = 1;
        }
        return null;
    }

    private static LocalVariable? Index(MemoryOperand memory, Instruction store, long size, int width, MatchContext context)
    {
        if (memory.Index is not LocalVariable index || memory.Scale < 0) return null;
        long stride = System.Math.Max(memory.Scale, 1);
        var seen = new System.Collections.Generic.HashSet<LocalVariable>();
        while (seen.Add(index))
        {
            if (!ArrayElementAddressRecovery.Stable(index, context)) return null;
            if (context.Definitions.TryGetValue(index, out var definition))
            {
                if (!context.Dominates(definition, store)) return null;
                if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }) { index = copied; continue; }
                if (stride != size)
                {
                    var factor = definition switch
                    {
                        { OpCode: OpCode.ShiftLeft, IntegerShiftWidth: var bits, Operands: [_, LocalVariable, Immediate { Value: >= 0 and <= 30 } shift] } when bits == width => 1L << (int)shift.Value,
                        { OpCode: OpCode.Multiply, IntegerArithmeticWidth: var bits, Operands: [_, LocalVariable, var scale] } when bits == width
                            => Constant(scale, definition, context, []) is > 0 and var value ? value : 0,
                        _ => 0,
                    };
                    if (factor == 0 || stride > size / factor) return null;
                    stride *= factor; index = (LocalVariable)definition.Operands[1]; continue;
                }
                if (definition is { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext { FullName: "System.Int64" }, LocalVariable { Type.FullName: "System.Int32" } narrow, ..] }
                    && (definition.Operands.Count == 3 || definition.Operands is [_, _, _, TypeAnalysisContext { FullName: "System.Int32" }]))
                { index = narrow; continue; }
            }
            // A loop phi can still be untyped here. Both callers additionally require
            // a dominating native unsigned range check against this exact array.
            return stride == size && index.Type?.FullName is null or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr" ? index : null;
        }
        return null;
    }

    // Native SMADDL often keeps the stride in a register, with explicit W-to-X conversions.
    // Evaluate only immutable integer constants; leave the instruction stream untouched.
    private static long? Constant(IOperand operand, Instruction at, MatchContext context, HashSet<LocalVariable> seen)
    {
        if (operand is Immediate immediate) return immediate.Value;
        if (operand is not LocalVariable local || local.Type?.FullName is not (null or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64")
            || !seen.Add(local) || seen.Count > 16
            || !ArrayElementAddressRecovery.Stable(local, context)
            || !context.Definitions.TryGetValue(local, out var definition) || !context.Dominates(definition, at)) return null;
        if (definition is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                NativeMemoryLane: null, FloatingMoveWidth: 0, IntegerToFloatBitMoveWidth: 0, Operands: [_, var copied] })
        {
            var raw = Constant(copied, definition, context, seen);
            return definition.IntegerMoveWidth switch { 0 or 64 => raw, 32 => raw is { } v ? (long)(uint)v : null, _ => null };
        }
        if (definition is { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext target, var source, ..] }
            && (definition.Operands.Count == 3 || definition.Operands is [_, _, _, TypeAnalysisContext { FullName:
                "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" }])
            && Constant(source, definition, context, seen) is { } value)
        {
            if (definition.Operands.Count == 4)
                value = Cast(value, ((TypeAnalysisContext)definition.Operands[3]).FullName)!.Value;
            return Cast(value, target.FullName);
        }
        return null;

        static long? Cast(long value, string type) => type switch
        {
            "System.Int32" => unchecked((int)value), "System.UInt32" => unchecked((uint)value),
            "System.Int64" or "System.UInt64" => value, _ => null,
        };
    }
}
