using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Recover proved field regions of checked value-type array elements, including packed native reads.</summary>
internal static class ArrayFieldStoreRecovery
{
    private sealed record Part(List<(FieldAnalysisContext Field, long Offset)> Path, long Offset, int Size, TypeAnalysisContext Type);
    private sealed record Source(IOperand? Value, Instruction? Read, LocalVariable? Owner, List<Part>? Parts,
        IReadOnlyList<IOperand>? Constants = null, bool PackedBits = false);

    // A vector lane may be materialized as integer bits only when its consumer
    // has a complete, checked destination span. Share this proof with the native
    // load recovery so neither pass depends on the other guessing a struct type.
    internal static bool CanStorePackedWord(Instruction store, MatchContext context)
    {
        var width = store.MemoryAccessSize;
        return store is { OpCode: OpCode.Move, Operands: [MemoryOperand memory, _] }
            && PackedWordAccess(store, width)
            && AggregateArrayStoreRecovery.CheckedRegion(memory, width, store, context) is { } region
            && Region(region.Element, region.Offset, width, context.Method.AppContext.Binary.PointerSizeBytes, 0, true) is { } parts
            && IntegralSpan(parts, width);
    }

    private static bool PackedWordAccess(Instruction store, int width) => width is 4 or 8
        && (store.NativeMemoryAccess is { Floating: false, Ordered: false, Signed: false } native
                && native.ByteCount == width && native.RegisterWidth == width * 8
            || store.NativeMemoryAccess == null && store.NativeMemoryLane is { Ordered: false } lane
                && lane.ByteCount == width && lane.TransferByteCount is 16 or 32
                && lane.Offset >= 0 && lane.Offset % width == 0 && lane.Offset <= lane.TransferByteCount - width);

    private static bool IntegralSpan(List<Part> parts, int width) => parts.Count > 1
        && parts.All(p => p.Type.FullName is "System.Byte" or "System.SByte" or "System.Char"
            or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64")
        && parts.Sum(p => p.Size) == width
        && parts.Select((p, i) => p.Offset == parts[0].Offset + parts.Take(i).Sum(x => x.Size)).All(x => x);

    // Preserve the native scalar width before later typing can turn it into the enclosing struct.
    // An ArrayAccess starts at offset zero; a proved byte-stride address can name a nested field.
    internal static bool RecoverScalarElements(MethodAnalysisContext method)
    {
        var context = new MatchContext(method);
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        StructFieldIndexNormalizer? indices = null;
        var changed = false;
        foreach (var instruction in method.ControlFlowGraph!.Instructions.ToArray())
        {
            if (instruction is not { OpCode: OpCode.Move, Operands.Count: 2,
                NativeMemoryAccess: { ByteCount: 4 or 8, Ordered: false, Signed: false } native }
                || instruction.MemoryAccessSize != native.ByteCount || native.RegisterWidth != native.ByteCount * 8
                || instruction.AggregateStoreSize != 0) continue;
            var read = instruction.Operands[1] is ArrayAccess or MemoryOperand;
            var accessIndex = read ? 1 : 0;
            var operand = instruction.Operands[accessIndex];
            long regionOffset = 0;
            // Before copy propagation, native write-back/hoisted pointers still carry
            // the original load width. Recover their checked scalar field now, rather
            // than leaving a deferred raw-memory operand in a later float expression.
            if (operand is MemoryOperand raw
                && AggregateArrayStoreRecovery.CheckedRegion(raw, native.ByteCount, instruction, context) is { } region)
            {
                operand = region.Access;
                regionOffset = region.Offset;
            }
            // Prove the stride first, then resolve one scalar region inside this exact element.
            if (operand is MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext rawArrayType } array } memory
                && rawArrayType.ElementType.IsValueType && !ScalarMemoryRecovery.IsScalar(rawArrayType.ElementType)
                && ScalarRegion(memory, instruction, array, TypeSizes.UnboxedSize(rawArrayType.ElementType, pointerSize))
                    is { Addend: var addend, Index: { } index } && addend >= 4L * pointerSize
                && addend - 4L * pointerSize <= TypeSizes.UnboxedSize(rawArrayType.ElementType, pointerSize) - native.ByteCount)
            {
                operand = new ArrayAccess(array, index);
                regionOffset = addend - 4L * pointerSize;
            }
            if (operand is not ArrayAccess
                { Array.Type: SzArrayTypeAnalysisContext { ElementType: { IsValueType: true } elementType } } access
                || ScalarMemoryRecovery.IsScalar(elementType)
                || TypeSizes.UnboxedSize(elementType, pointerSize) <= native.ByteCount
                || Region(elementType, regionOffset, native.ByteCount, pointerSize, 0, true) is not { Count: 1 } parts) continue;
            var part = parts[0];
            if (native.Floating != (part.Type.FullName is "System.Single" or "System.Double")) continue;
            var value = instruction.Operands[1 - accessIndex];
            // A local/constant has no deferred dereference whose exception or read order could move
            // across the newly explicit element-address operation.
            if (read ? value is not LocalVariable : value is not (LocalVariable or FloatLiteral or DoubleLiteral or Immediate)) continue;
            var actual = context.TypeOf(value);
            var nativeWord = read && ArrayRecovery.NativeWordFieldRead(instruction, part.Type);
            if (actual != null && !Same(actual, part.Type) && !(read && Same(actual, elementType)) && !nativeWord || !read && actual == null) continue;
            var holder = NewLocal("arrayElement", new ByRefTypeAnalysisContext(elementType), context);
            context.InsertBefore(instruction, new(-1, OpCode.Move, holder, new AddressOf(access)) { Address = instruction.Address });
            instruction.SetOperand(accessIndex, Field(holder, part.Path, instruction, context));
            if (nativeWord) instruction.IntegerMoveWidth = 32;
            if (read && value is LocalVariable destination && (!nativeWord || destination.Type == null)) destination.Type = part.Type;
            context.Rewrote(instruction);
            changed = true;
        }
        return changed;

        MemoryOperand? ScalarRegion(MemoryOperand memory, Instruction instruction, LocalVariable array, long size)
        {
            // A checked SSA index may itself be (counter - bias). Keep that proven index
            // intact instead of expanding it back to a negative header displacement.
            if (memory.Index is LocalVariable index && memory.Scale == size
                && memory.Addend >= 4L * pointerSize && memory.Addend - 4L * pointerSize < size
                && ArrayElementAddressRecovery.CheckedElementStore(instruction, array, index, context)) return memory;
            return (indices ??= new StructFieldIndexNormalizer(method.ControlFlowGraph!))
                .Normalize(memory, instruction, size, pointerSize);
        }
    }

    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var candidates = cfg.Instructions.Where(i => i.OpCode == OpCode.Move && i.MemoryAccessSize > 0
            && i.Operands is [MemoryOperand, _]).ToArray();
        if (candidates.Length == 0) return false;
        var context = new MatchContext(method); var pointerSize = method.AppContext.Binary.PointerSizeBytes; var changed = false;
        foreach (var store in candidates)
        {
            var width = store.MemoryAccessSize;
            if (width > 16 || !Ordinary(store, width)
                || AggregateArrayStoreRecovery.CheckedRegion((MemoryOperand)store.Operands[0], width, store, context) is not { } region
                || Region(region.Element, region.Offset, width, pointerSize, 0,
                    store.Operands[1] is Immediate { Value: 0 },
                    store.Operands[1] is Immediate { Value: 0 } && (store.NativeMemoryAccess is { Ordered: false, Signed: false }
                        || store.NativeMemoryAccess == null && store.NativeMemoryLane is { Ordered: false } lane
                            && lane.ByteCount == width && lane.Offset >= 0 && lane.Offset <= lane.TransferByteCount - width)) is not { Count: > 0 } parts) continue;
            var source = Plan(store.Operands[1], width, store, parts, context);
            if (source == null)
            {
                if (Region(region.Element, region.Offset, width, pointerSize, 0, true) is not { Count: > 0 } leaves
                    || Plan(store.Operands[1], width, store, leaves, context) is not { } leafSource) continue;
                parts = leaves; source = leafSource;
            }
            // All metadata and source-width proofs are complete before any mutation.
            var values = new List<IOperand>();
            if (source.Constants != null) values.AddRange(source.Constants);
            else if (source.PackedBits)
            {
                var integer = width == 8 ? method.AppContext.SystemTypes.SystemUInt64Type : method.AppContext.SystemTypes.SystemUInt32Type;
                var bits = NewLocal("arrayStoreBits", integer, context);
                context.InsertBefore(store, new(-1, OpCode.Convert, bits, integer, source.Value!) { Address = store.Address });
                foreach (var part in parts)
                {
                    IOperand selected = bits;
                    var shift = (part.Offset - region.Offset) * 8;
                    if (shift != 0)
                    {
                        var shifted = NewLocal("arrayStorePart", integer, context);
                        context.InsertBefore(store, new(-1, OpCode.ShiftRightUnsigned, shifted, bits, new Immediate(shift))
                            { Address = store.Address, IntegerShiftWidth = width * 8 });
                        selected = shifted;
                    }
                    var value = NewLocal("arrayStoreField", part.Type, context);
                    context.InsertBefore(store, new(-1, OpCode.Convert, value, part.Type, selected, integer) { Address = store.Address });
                    values.Add(value);
                }
            }
            else if (source.Value != null) values.AddRange(Enumerable.Repeat(source.Value, parts.Count));
            else
            {
                foreach (var part in source.Parts!)
                {
                    var field = Field(source.Owner!, part.Path, source.Read!, context);
                    var capture = NewLocal("fieldSnapshot", part.Type, context);
                    context.InsertBefore(source.Read!, new(-1, OpCode.Move, capture, field) { Address = source.Read!.Address });
                    values.Add(capture);
                }
            }
            var access = AggregateArrayStoreRecovery.ManagedIndex(region.Access, store, context);
            var element = NewLocal("arrayElement", new ByRefTypeAnalysisContext(region.Element), context);
            context.InsertBefore(store, new(-1, OpCode.Move, element, new AddressOf(access)) { Address = store.Address });
            for (var i = 0; i < parts.Count; i++)
            {
                var field = Field(element, parts[i].Path, store, context);
                if (i != parts.Count - 1)
                    context.InsertBefore(store, new(-1, OpCode.Move, field, values[i]) { Address = store.Address });
                else
                {
                    store.SetOperands(field, values[i]); store.MemoryAccessSize = 0; store.NativeMemoryAccess = null;
                    store.AggregateStoreSize = 0; context.Rewrote(store);
                }
            }
            changed = true;
        }
        return changed;
    }

    private static Source? Plan(IOperand value, int width, Instruction store, List<Part> destination, MatchContext context)
    {
        var pointerSize = context.Method.AppContext.Binary.PointerSizeBytes;
        if (value is Immediate { Value: 0 }) return new(value, null, null, null);
        if (PackedConstants(value, width, store, destination, context) is { } constants)
            return new(null, null, null, null, constants);
        // A computed GP lane is as much a byte sequence as a constant lane. Split
        // only a fully covered, integral region, preserving the original local
        // snapshot rather than re-reading whatever produced those bits.
        if (destination.Count > 1 && context.Method.AppContext.Binary.IsLittleEndian
            && value is LocalVariable { Type.FullName: "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" } bits
            && TypeSizes.UnboxedSize(bits.Type!, pointerSize) == width
            && PackedWordAccess(store, width) && IntegralSpan(destination, width))
            return new(value, null, null, null, PackedBits: true);
        // A proved complete value (e.g. a small struct array load) can populate fields of a different
        // enclosing type. Read the immutable local snapshot, never the source array again at the store.
        if (value is LocalVariable { Type: { IsValueType: true } type } snapshot
            && !ScalarMemoryRecovery.IsScalar(type) && TypeSizes.UnboxedSize(type, pointerSize) == width
            && CompleteValue(snapshot, width, store, context, [])
            && Region(type, 0, width, pointerSize, 0, true) is { } valueFields && valueFields.Count == destination.Count
            && valueFields.Select((part, i) => part.Offset == destination[i].Offset - destination[0].Offset
                && part.Size == destination[i].Size && Same(part.Type, destination[i].Type)).All(match => match))
            return new(null, store, snapshot, valueFields);
        var current = value; var consumer = store; var seen = new HashSet<LocalVariable>();
        while (current is LocalVariable local)
        {
            if (!seen.Add(local) || !ArrayElementAddressRecovery.Stable(local, context)) return null;
            if (!context.Definitions.TryGetValue(local, out var definition)) break;
            if (!context.Dominates(definition, consumer)) return null;
            if (definition.OpCode != OpCode.Move || definition.Operands.Count != 2) break;
            if (definition.MemoryAccessSize != 0 && definition.MemoryAccessSize != width || !Ordinary(definition, width)) return null;
            if (definition.MemoryAccessSize == width
                && ReadRegion(definition, width, destination.Count > 1, context) is { } region
                && region.Parts is { Count: > 0 } fields
                && (fields.Count > 1 || local.Type == null || !Same(local.Type, fields[0].Type)))
            {
                // A typed scalar can merely name the first field of an original wide transfer. Its
                // original read width, exact layout and matching destination prove every captured part.
                if (fields.Count != destination.Count) return null;
                for (var i = 0; i < fields.Count; i++)
                    if (fields[i].Offset - region.Offset != destination[i].Offset - destination[0].Offset
                        || fields[i].Size != destination[i].Size || !Same(fields[i].Type, destination[i].Type)) return null;
                return new(null, definition, region.Owner, fields);
            }
            // A wide read with an incomplete or conflicting layout is not a scalar assignment.
            if (definition.Operands[1] is FieldReference scalar && definition.MemoryAccessSize == width
                && TypeSizes.SizeAndAlignment(scalar.Field.FieldType, pointerSize)?.Size != width) return null;
            if (definition.Operands[1] is not LocalVariable copied) break;
            current = copied; consumer = definition;
        }
        if (destination.Count != 1) return null;
        var expected = destination[0].Type;
        // Literal propagation must not erase the managed reference type of the
        // original pointer lane (including lanes carried by a SIMD register).
        if (value is StringLiteral && expected.FullName == "System.String" && width == pointerSize)
            return new(value, null, null, null);
        var actual = context.TypeOf(value);
        return actual != null && (Same(actual, expected) || SameIntegerBits(actual, expected, width, store))
            && TypeSizes.SizeAndAlignment(actual, pointerSize)?.Size == width
            ? new(value, null, null, null) : null;
    }

    // A wide native lane may already have been named after its first nested
    // field. Recover the enclosing storage before asking for the full byte range;
    // crossing a nested value boundary is legal, crossing its parent's extent is not.
    private static (LocalVariable Owner, long Offset, List<Part> Parts)? ReadRegion(
        Instruction read, int width, bool flatten, MatchContext context)
    {
        var pointerSize = context.Method.AppContext.Binary.PointerSizeBytes;
        LocalVariable owner; long offset;
        if (read.Operands[1] is FieldReference field)
        {
            if (!Valid(field)) return null;
            owner = field.Local; offset = field.Offset;
        }
        else if (read.Operands[1] is LocalVariable { Type.IsValueType: true } value
            && !ScalarMemoryRecovery.IsScalar(value.Type!))
        { owner = value; offset = 0; }
        else return null;
        var consumer = read;
        for (var depth = 0; depth < 8; depth++)
        {
            if (OwnerType(owner) is not { } type) return null;
            if (Region(type, offset, width, pointerSize, 0, flatten) is { Count: > 0 } parts)
                return (owner, offset, parts);
            if (owner.Type is not ByRefTypeAnalysisContext || context.MultiplyDefined.Contains(owner)
                || !context.Definitions.TryGetValue(owner, out var address) || !context.Dominates(address, consumer)
                || address is not { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    IntegerMoveWidth: 0 or 64, Operands: [_, AddressOf { Target: FieldReference parent }] }
                || !Valid(parent) || parent.Field.FieldType.IsValueType != true
                || !Same(type, parent.Field.FieldType)
                || parent.Local.Type is ByRefTypeAnalysisContext && context.MultiplyDefined.Contains(parent.Local)
                || parent.Local.Type?.IsValueType != true && parent.Local.Type is not ByRefTypeAnalysisContext
                    && !ArrayElementAddressRecovery.Stable(parent.Local, context)) return null;
            offset += parent.Offset; owner = parent.Local; consumer = address;
        }
        return null;

        bool Valid(FieldReference field) => OwnerType(field.Local) is { } type
            && !field.Field.IsStatic && GenericInstanceFieldLayout.Layout(type, pointerSize).Any(f => f.Offset == field.Offset
                && f.Field.Name == field.Field.Name && Same(f.Field.DeclaringType, field.Field.DeclaringType)
                && Same(f.Type, field.Field.FieldType));
    }

    private static bool SameIntegerBits(TypeAnalysisContext actual, TypeAnalysisContext expected, int width, Instruction store)
    {
        if (store.NativeMemoryAccess is not { Floating: false, Ordered: false, Signed: false } native
            || native.ByteCount != width || native.RegisterWidth != width * 8
            || !ReferenceEquals(actual.DeclaringAssembly, expected.DeclaringAssembly)) return false;
        // A complete GP store writes the same bits for the signed/unsigned pair. This does not
        // permit numeric FP conversions, partial fields, enums, or an inferred access width.
        return width == 4 && (actual.FullName, expected.FullName) is ("System.Int32", "System.UInt32") or ("System.UInt32", "System.Int32")
            || width == 8 && (actual.FullName, expected.FullName) is ("System.Int64", "System.UInt64") or ("System.UInt64", "System.Int64");
    }

    private static IReadOnlyList<IOperand>? PackedConstants(IOperand value, int width, Instruction use,
        List<Part> parts, MatchContext context)
    {
        if (!context.Method.AppContext.Binary.IsLittleEndian || width is < 1 or > 8) return null;
        // Both GP and FP stores transfer bits. Their source representations must
        // agree with the native access; a Double holding two Singles is not a
        // numeric conversion to either destination field.
        var nativeBits = use.NativeMemoryAccess is { Signed: false, Ordered: false } native
            && native.ByteCount == width && native.RegisterWidth == Math.Max(32, width * 8);
        var fpRegister = nativeBits && use.NativeMemoryAccess!.Floating
            && context.TypeOf(value)?.FullName is "System.Single" or "System.Double";
        var floatingBits = nativeBits && (!use.NativeMemoryAccess!.Floating || fpRegister);
        var seen = new HashSet<LocalVariable>();
        ulong mask = ulong.MaxValue;
        while (value is LocalVariable local)
        {
            if (!seen.Add(local) || !ArrayElementAddressRecovery.Stable(local, context)
                || !context.Definitions.TryGetValue(local, out var definition) || !context.Dominates(definition, use)
                || definition is not { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    NativeMemoryLane: null, IntegerToFloatBitMoveWidth: 0,
                    Operands: [_, LocalVariable or Immediate or FloatLiteral or DoubleLiteral] }) return null;
            if (fpRegister)
            {
                if (definition.IntegerMoveWidth != 0 || definition.SimdMoveWidth != 0
                    || definition.FloatingMoveWidth != 0 && definition.FloatingMoveWidth != width * 8
                    || local.Type?.FullName != (width == 8 ? "System.Double" : "System.Single")) return null;
            }
            else
            {
                if (definition.IntegerMoveWidth is not (0 or 32 or 64) || definition.FloatingMoveWidth != 0
                    || definition.SimdMoveWidth != 0) return null;
                if (definition.IntegerMoveWidth == 32) mask &= uint.MaxValue;
            }
            value = definition.Operands[1]; use = definition;
        }
        ulong bits;
        if (fpRegister && value is DoubleLiteral d && width == 8)
            bits = unchecked((ulong)BitConverter.DoubleToInt64Bits(d.Value));
        else if (fpRegister && value is FloatLiteral f && width == 4)
            bits = unchecked((uint)BitConverter.SingleToInt32Bits(f.Value));
        else if (!fpRegister && value is Immediate immediate)
            bits = unchecked((ulong)immediate.Value) & mask;
        else return null;
        var values = new List<IOperand>();
        foreach (var part in parts)
        {
            var offset = part.Offset - parts[0].Offset;
            if (offset < 0 || part.Size <= 0 || offset + part.Size > width
                || part.Type.FullName is not ("System.Boolean" or "System.Byte" or "System.SByte" or "System.Char"
                    or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
                    or "System.Single" or "System.Double")) return null;
            var slice = bits >> checked((int)offset * 8);
            if (part.Size < 8) slice &= (1UL << (part.Size * 8)) - 1;
            if (part.Type.FullName is "System.Single" or "System.Double")
            {
                if (!floatingBits) return null;
                if (part.Type.FullName == "System.Single" && part.Size == 4)
                    values.Add(new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)slice))));
                else if (part.Type.FullName == "System.Double" && part.Size == 8)
                    values.Add(new DoubleLiteral(BitConverter.Int64BitsToDouble(unchecked((long)slice))));
                else return null;
                continue;
            }
            if (part.Type.FullName == "System.Boolean" && slice > 1) return null;
            long scalar = part.Type.FullName switch
            {
                "System.SByte" => unchecked((sbyte)slice), "System.Int16" => unchecked((short)slice),
                "System.Int32" => unchecked((int)slice), _ => unchecked((long)slice),
            };
            values.Add(new Immediate(scalar));
        }
        return values;
    }

    private static bool Ordinary(Instruction instruction, int width) => instruction.NativeMemoryAccess is not { Ordered: true }
        && (instruction.NativeMemoryAccess is not { } native || native.ByteCount == width);
    private static bool Same(TypeAnalysisContext a, TypeAnalysisContext b) => a.FullName == b.FullName && ReferenceEquals(a.DeclaringAssembly, b.DeclaringAssembly);

    private static bool CompleteValue(LocalVariable value, int width, Instruction consumer, MatchContext context, HashSet<LocalVariable> seen)
    {
        if (!seen.Add(value) || !ArrayElementAddressRecovery.Stable(value, context)) return false;
        if (!context.Definitions.TryGetValue(value, out var definition)) return context.Method.ParameterLocals.Contains(value);
        if (!context.Dominates(definition, consumer) || !Ordinary(definition, width)
            || definition.MemoryAccessSize != 0 && definition.MemoryAccessSize != width) return false;
        if (definition.AggregateStoreSize == width) return true;
        if (definition is not { OpCode: OpCode.Move, Operands: [_, var source] }) return false;
        if (source is LocalVariable copied && copied.Type != null && Same(copied.Type, value.Type!))
            return CompleteValue(copied, width, definition, context, seen);
        if (source is MemoryOperand memory)
            return definition.MemoryAccessSize == width && AggregateArrayStoreRecovery.TryAccess(memory, value, width, definition, context) != null;
        var sourceType = source switch
        {
            ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => array.ElementType,
            FieldReference field => field.Field.FieldType,
            _ => null,
        };
        return sourceType != null && Same(sourceType, value.Type!);
    }

    private static TypeAnalysisContext? OwnerType(LocalVariable owner) => owner.Type switch
    {
        ByRefTypeAnalysisContext { ElementType: { IsValueType: true } value } => value,
        WrappedTypeAnalysisContext => null,
        { } type => type,
        _ => null,
    };

    // Exact coverage only. Identical scalar aliases in a metadata-backed explicit
    // layout name the same storage; differing/partial overlaps remain ambiguous.
    private static List<Part>? Region(TypeAnalysisContext type, long start, int width, int pointerSize, int depth, bool flatten = false,
        bool zeroPadding = false)
    {
        var definition = type is GenericInstanceTypeAnalysisContext generic ? generic.GenericType : type;
        if (depth > 8 || type.HasAnyGenericParameters() || start < 0
            || definition.Definition is { SpecifiedPackingSize: > 0 }) return null;
        // Zeroing may include native alignment padding. It may skip only bytes
        // proved outside every field and inside the exact metadata extent.
        // Never use this relaxation for nonzero copies or ambiguous unions.
        var extent = TypeSizes.SizeAndAlignment(type, pointerSize)?.Size;
        if (zeroPadding && ((definition.Attributes & TypeAttributes.LayoutMask) != TypeAttributes.SequentialLayout
            || extent is not > 0
            || width > extent || start > extent - width)) return null;
        if (ScalarAliasLayout.Read(type, pointerSize) is not { } layout) return null;
        var end = start + width; long covered = start; var parts = new List<Part>();
        foreach (var field in layout)
        {
            if (TypeSizes.SizeAndAlignment(field.Type, pointerSize)?.Size is not (> 0 and <= 4096 and var size)) return null;
            if (zeroPadding && (field.Offset < 0 || field.Offset > extent - size)) return null;
            if (field.Offset >= end || field.Offset + size <= start) continue;
            if (field.Type is PointerTypeAnalysisContext or ByRefTypeAnalysisContext || field.Type.HasAnyGenericParameters()) return null;
            if (field.Offset < 0 || (zeroPadding ? Math.Max(start, field.Offset) < covered : Math.Max(start, field.Offset) != covered)) return null;
            if (zeroPadding) covered = Math.Max(start, field.Offset);
            if (field.Offset < start || field.Offset + size > end
                || flatten && field.Type.IsValueType && !ScalarMemoryRecovery.IsScalar(field.Type))
            {
                if (!field.Type.IsValueType || ScalarMemoryRecovery.IsScalar(field.Type)) return null;
                var innerStart = Math.Max(start, field.Offset) - field.Offset;
                var innerWidth = (int)(Math.Min(end, field.Offset + size) - Math.Max(start, field.Offset));
                if (Region(field.Type, innerStart, innerWidth, pointerSize, depth + 1, flatten, zeroPadding) is not { } inner) return null;
                foreach (var part in inner)
                {
                    part.Path.Insert(0, (field.Field, field.Offset)); parts.Add(part with { Offset = part.Offset + field.Offset });
                }
                covered += innerWidth;
            }
            else
            {
                parts.Add(new([(field.Field, field.Offset)], field.Offset, (int)size, field.Type)); covered += size;
            }
        }
        return covered == end || zeroPadding && covered <= end ? parts : null;
    }

    private static LocalVariable NewLocal(string name, TypeAnalysisContext type, MatchContext context)
    {
        var number = context.Method.Locals.Count;
        string candidate;
        do { candidate = name + number++; }
        while (context.Method.Locals.Any(l => l.Name == candidate) || context.Method.Parameters.Any(p => p.ParameterName == candidate));
        var local = context.NewLocal(candidate, type); context.Method.Locals.Add(local); return local;
    }

    private static FieldReference Field(LocalVariable owner, List<(FieldAnalysisContext Field, long Offset)> path, Instruction before, MatchContext context)
    {
        for (var i = 0; i < path.Count; i++)
        {
            var field = new FieldReference(path[i].Field, owner, (int)path[i].Offset);
            if (i == path.Count - 1) return field;
            var nested = NewLocal("fieldOwner", new ByRefTypeAnalysisContext(path[i].Field.FieldType), context);
            context.InsertBefore(before, new(-1, OpCode.Move, nested, new AddressOf(field)) { Address = before.Address }); owner = nested;
        }
        throw new InvalidOperationException("Empty field region path.");
    }
}
