using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Recover native lane provenance after field resolution. A wide load starting at a
// scalar field is not itself that scalar's value; only a complete, unmodified native
// span can be promoted to a snapshot of its containing metadata-backed value field.
internal sealed class StructFieldReadDetector(MatchContext context)
{
    private HashSet<LocalVariable>? _addressedLocals;
    internal sealed record Evidence(FieldReference Source, TypeAnalysisContext Type, long Size,
        IReadOnlyList<StructValueReadDetector.Part> Parts, int LastPosition);

    internal Evidence? Probe(Block block, int start)
    {
        FieldReference? source = null;
        long size = 0;
        var parts = new List<StructValueReadDetector.Part>();
        for (var at = start; at < block.Instructions.Count && at - start < 128; at++)
        {
            var read = block.Instructions[at];
            if (read.OpCode == OpCode.Nop) continue;
            if (parts.Count > 0 && read is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                IntegerMoveWidth: 0 or 64, Operands: [LocalVariable temporary, AddressOf { Target: FieldReference address }] }
                && ArrayElementAddressRecovery.Stable(temporary, context)
                && !ReferenceEquals(temporary, source!.Local) && ValidField(address)) continue;
            if (read is not { OpCode: OpCode.Move, MemoryAccessSize: > 0, AggregateStoreSize: 0,
                    Operands: [LocalVariable lane, var operand] }
                || read.NativeMemoryAccess is { Ordered: true } or { Signed: true }
                || read.NativeMemoryAccess is { } native && (native.ByteCount != read.MemoryAccessSize || native.RegisterWidth < read.MemoryAccessSize * 8)
                || !ArrayElementAddressRecovery.Stable(lane, context)
                || Origin(operand, read) is not { } origin) return null;
            if (source == null)
            {
                source = origin.Field;
                size = NativeGenericValueSize.Get(context.Method, source.Field.FieldType, context.Method.AppContext.Binary.PointerSizeBytes);
                if (size is <= 0 or > 4096 || ScalarMemoryRecovery.IsScalar(source.Field.FieldType)) return null;
            }
            if (source.Field.FieldType.HasAnyGenericParameters() && read.NativeMemoryAccess == null
                && (read.NativeMemoryLane is not { Ordered: false, Offset: >= 0, TransferByteCount: > 0 } nativeLane
                    || nativeLane.ByteCount != read.MemoryAccessSize
                    || nativeLane.Offset > nativeLane.TransferByteCount - nativeLane.ByteCount
                    || origin.Offset < nativeLane.Offset
                    || origin.Offset - nativeLane.Offset > size - nativeLane.TransferByteCount)) return null;
            if (!ReferenceEquals(source.Local, origin.Field.Local) || !ReferenceEquals(source.Field, origin.Field.Field)
                || source.Offset != origin.Field.Offset || origin.Offset < 0 || read.MemoryAccessSize > size - origin.Offset
                || ReferenceEquals(lane, source.Local)
                || parts.Any(p => p.Offset < origin.Offset + read.MemoryAccessSize && origin.Offset < p.Offset + p.Width)) return null;
            parts.Add(new(read, origin.Offset, read.MemoryAccessSize));
            long end = 0;
            foreach (var part in parts.OrderBy(p => p.Offset))
            {
                if (part.Offset != end) break;
                end += part.Width;
            }
            if (end == size) return new(source, source.Field.FieldType, size, parts, at);
        }
        return null;
    }

    private (FieldReference Field, long Offset)? Origin(IOperand operand, Instruction use)
    {
        if (operand is MemoryOperand { Base: LocalVariable owner, Index: null, Scale: 0 } memory
            && owner.Type is { IsValueType: false } ownerType && ownerType is not WrappedTypeAnalysisContext)
        {
            if (ownerType.HasAnyGenericParameters())
            {
                if (NativeGenericFieldLayout.Get(context.Method, ownerType) is not { } nativeLayout) return null;
                var containingNative = nativeLayout.Where(f => memory.Addend >= f.Offset && memory.Addend - f.Offset < f.Size).ToArray();
                if (containingNative is not [var genericPart]
                    || NativeGenericValueSize.Get(context.Method, genericPart.Field.FieldType, 8) != genericPart.Size
                    || ScalarMemoryRecovery.IsScalar(genericPart.Field.FieldType)) return null;
                var genericRoot = new FieldReference(genericPart.Field, owner, (int)genericPart.Offset);
                return Canonical(genericRoot, use) is { } nativeField ? (nativeField, memory.Addend - genericPart.Offset) : null;
            }
            var layout = TypeMemoryLayoutIndex.GetOrCreate(context.Method.AppContext)
                .GetLayout(ownerType, context.Method.AppContext.Binary.PointerSizeBytes);
            if (layout.IsVariableSize || layout.InstanceFields.Any(f => f.Offset is null or < 0 || f.Size is null or <= 0)) return null;
            var containing = layout.InstanceFields.Where(f => memory.Addend >= f.Offset!.Value
                && memory.Addend - f.Offset.Value < f.Size!.Value).ToArray();
            if (containing.Length != 1 || containing[0].FieldType is not { IsValueType: true } valueType
                || valueType.HasAnyGenericParameters() || containing[0].Offset > int.MaxValue
                || ScalarMemoryRecovery.IsScalar(valueType) || containing[0].Size is <= 0 or > 4096) return null;
            var part = containing[0];
            var root = new FieldReference(part.Field, owner, (int)part.Offset!.Value);
            if (!ValidField(root) || Canonical(root, use) is not { } canonical) return null;
            return (canonical, memory.Addend - part.Offset.Value);
        }
        if (operand is not FieldReference field) return null;
        long offset = 0;
        (FieldReference Field, long Offset)? candidate = null;
        for (var depth = 0; depth < 8; depth++)
        {
            if (!ValidField(field) || context.Definitions.TryGetValue(field.Local, out var definition)
                && !context.Dominates(definition, use)) return null;
            if (!ScalarMemoryRecovery.IsScalar(field.Field.FieldType)
                && NativeGenericValueSize.Get(context.Method, field.Field.FieldType, context.Method.AppContext.Binary.PointerSizeBytes) > 0)
                candidate = Canonical(field, use) is { } canonical ? (canonical, offset) : candidate;
            offset += field.Offset;
            if (field.Local.Type is not ByRefTypeAnalysisContext || context.MultiplyDefined.Contains(field.Local)
                || !context.Definitions.TryGetValue(field.Local, out var address) || !context.Dominates(address, use)
                || address is not { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    IntegerMoveWidth: 0 or 64, Operands: [_, AddressOf { Target: FieldReference parent }] }) return candidate;
            field = parent; use = address;
        }
        return null;
    }

    private FieldReference? Canonical(FieldReference field, Instruction use)
    {
        var owner = field.Local;
        var seen = new HashSet<LocalVariable>();
        while (context.Definitions.TryGetValue(owner, out var definition))
        {
            if (!seen.Add(owner) || context.MultiplyDefined.Contains(owner) || !context.Dominates(definition, use)) return null;
            if (definition is not { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    IntegerMoveWidth: 0 or 64, Operands: [_, LocalVariable source] }
                || source.Type == null || owner.Type == null || !Inference.ReferenceTypeConstraints.Same(source.Type, owner.Type)) break;
            owner = source; use = definition;
        }
        var canonical = new FieldReference(field.Field, owner, field.Offset);
        return ValidField(canonical) ? canonical : null;
    }

    private bool ValidField(FieldReference field)
    {
        _addressedLocals ??= context.Cfg.Instructions.SelectMany(i => i.Operands)
            .OfType<AddressOf>().Select(a => a.Target).OfType<LocalVariable>().ToHashSet();
        var owner = field.Local.Type;
        if (owner is ByRefTypeAnalysisContext byRef) owner = byRef.ElementType;
        if (owner == null || field.Field.IsStatic
            || owner is PointerTypeAnalysisContext || context.MultiplyDefined.Contains(field.Local)
            || FrameSlots.OffsetOf(field.Local) != null || _addressedLocals.Contains(field.Local)) return false;
        if (owner.HasAnyGenericParameters())
            return NativeGenericFieldLayout.Get(context.Method, owner)?.Any(f => ReferenceEquals(f.Field, field.Field) && f.Offset == field.Offset) == true;
        var layout = GenericInstanceFieldLayout.Layout(owner, context.Method.AppContext.Binary.PointerSizeBytes).ToArray();
        return layout.Any(f => ReferenceEquals(f.Field, field.Field) && f.Offset == field.Offset);
    }
}
