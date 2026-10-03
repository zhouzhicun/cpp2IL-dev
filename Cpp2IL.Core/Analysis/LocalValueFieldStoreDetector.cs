using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Identify writes confined to a local value's metadata-backed storage; heap, array and ref parameter writes are excluded.</summary>
internal sealed class LocalValueFieldStoreDetector(MethodAnalysisContext method)
{
    private readonly MatchContext _context = new(method);

    internal Dictionary<Instruction, LocalVariable> Probe()
    {
        var result = new Dictionary<Instruction, LocalVariable>();
        var frameReads = _context.Cfg.Instructions.SelectMany(MatchContext.ReadLocals).Distinct()
            .Where(l => FrameSlots.OffsetOf(l) != null).ToArray();
        foreach (var store in _context.Cfg.Instructions)
        {
            if (store is not { OpCode: OpCode.Move, Operands: [FieldReference field, LocalVariable or Immediate or FloatLiteral or DoubleLiteral or StringLiteral or FieldReference] }
                || store.NativeMemoryAccess is { Ordered: true } || store.NativeMemoryLane is { Ordered: true }
                || FieldRoot(field, store, [], 0) is not { } storage
                || method.ParameterLocals.Contains(storage.Root)
                || storage.Root.Type is not { IsValueType: true } type || type.HasAnyGenericParameters()
                || TypeSizes.UnboxedSize(type, method.AppContext.Binary.PointerSizeBytes) is not (> 0 and <= 4096 and var size)) continue;
            var width = store.MemoryAccessSize > 0 ? store.MemoryAccessSize
                : TypeSizes.SizeAndAlignment(field.Field.FieldType, method.AppContext.Binary.PointerSizeBytes)?.Size ?? 0;
            if (store.NativeMemoryAccess is { } native) width = Math.Max(width, native.ByteCount);
            if (store.NativeMemoryLane is { } lane) width = Math.Max(width, lane.ByteCount);
            if (width <= 0 || storage.Offset < 0 || storage.Offset > size - width) continue;
            // A field-to-field copy between owned local values has no external
            // effect. A heap/array/ref-parameter source can still fault or observe
            // external storage and must not be erased as a local assignment.
            if (store.Operands[1] is FieldReference input
                && (FieldRoot(input, store, [], 0) is not { } source || method.ParameterLocals.Contains(source.Root)
                    || source.Root.Type is not { IsValueType: true } sourceType
                    || TypeSizes.UnboxedSize(sourceType, method.AppContext.Binary.PointerSizeBytes) is not (> 0 and var sourceSize)
                    || source.Offset < 0 || source.Offset > sourceSize - width)) continue;
            // An unresolved interior frame-cell read may still observe the bytes.
            // Leave it to frame recovery rather than assuming a typed field is the only reader.
            if (FrameSlots.OffsetOf(storage.Root) is { } start
                && frameReads.Any(l => FrameSlots.OffsetOf(l) is { } at && at > start && at - start < size)) continue;
            result[store] = storage.Root;
        }
        return result;
    }

    private (LocalVariable Root, long Offset)? FieldRoot(FieldReference field, Instruction use, HashSet<LocalVariable> seen, int depth)
    {
        if (depth > 12 || field.Field.IsStatic) return null;
        var owner = field.Local.Type is ByRefTypeAnalysisContext byRef ? byRef.ElementType : field.Local.Type;
        if (owner is not { IsValueType: true } || owner.HasAnyGenericParameters()
            || !GenericInstanceFieldLayout.Layout(owner, method.AppContext.Binary.PointerSizeBytes)
                .Any(f => ReferenceEquals(f.Field, field.Field) && f.Offset == field.Offset)
            || OwnerRoot(field.Local, use, seen, depth + 1) is not { } storage) return null;
        try { return (storage.Root, checked(storage.Offset + field.Offset)); }
        catch (OverflowException) { return null; }
    }

    private (LocalVariable Root, long Offset)? OwnerRoot(LocalVariable owner, Instruction use, HashSet<LocalVariable> seen, int depth)
    {
        if (depth > 12 || !seen.Add(owner)) return null;
        if (owner.Type is { IsValueType: true } && owner.Type is not WrappedTypeAnalysisContext)
        {
            // A type alone does not prove ownership. Definitionless storage can
            // be the ABI's hidden return buffer, whose reads exist only in emission.
            if (!_context.Definitions.TryGetValue(owner, out var origin) || !_context.Dominates(origin, use)) return null;
            return (owner, 0);
        }
        if (owner.Type is not ByRefTypeAnalysisContext || _context.MultiplyDefined.Contains(owner)
            || !_context.Definitions.TryGetValue(owner, out var definition) || !_context.Dominates(definition, use)
            || definition is not { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null, NativeMemoryLane: null,
                FloatingMoveWidth: 0, IntegerMoveWidth: 0 or 64, Operands.Count: 2 }) return null;
        return definition.Operands[1] switch
        {
            AddressOf { Target: FieldReference parent } => FieldRoot(parent, definition, seen, depth + 1),
            AddressOf { Target: LocalVariable local } when Inference.ReferenceTypeConstraints.Same(
                ((ByRefTypeAnalysisContext)owner.Type).ElementType, local.Type) => OwnerRoot(local, definition, seen, depth + 1),
            LocalVariable source when Inference.ReferenceTypeConstraints.Same(source.Type, owner.Type)
                => OwnerRoot(source, definition, seen, depth + 1),
            _ => null,
        };
    }
}
