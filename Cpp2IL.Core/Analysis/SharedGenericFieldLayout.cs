using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Native generic sharing supplies layout evidence for this method body only. The emitted
// field references keep the original managed generic arguments; the global layout stays open.
internal static class SharedGenericFieldLayout
{
    private const string CacheKey = "SharedGenericFieldLayout.Evidence";
    private sealed record Evidence(TypeMemoryLayout Managed, TypeMemoryLayout[] Native);

    // A native entry can be a reference-shared body, a value specialization, or a
    // fully-shared body. Only registered instantiations of THIS method at THIS entry
    // supply evidence. Their field identity, extent and alignment must all agree.
    internal static FieldAnalysisContext? DirectField(MethodAnalysisContext method, TypeAnalysisContext owner,
        long offset, int pointerSize, bool isStatic, int accessSize)
    {
        if (accessSize <= 0 || GetEvidence(method, owner, pointerSize) is not { } evidence) return null;
        FieldMemoryLayout? agreed = null;
        foreach (var layout in evidence.Native)
        {
            var fields = isStatic ? layout.StaticFields : layout.InstanceFields;
            var matches = fields.Where(f => f.Offset == offset && f.Size == accessSize).Take(2).ToArray();
            if (matches.Length != 1 || agreed != null && !Same(agreed, matches[0])) return null;
            agreed = matches[0];
        }
        var managedFields = isStatic ? evidence.Managed.StaticFields : evidence.Managed.InstanceFields;
        return agreed == null ? null : managedFields.FirstOrDefault(f => ReferenceEquals(Raw(f.Field), Raw(agreed.Field)))?.Field;
    }

    private static Evidence? GetEvidence(MethodAnalysisContext method, TypeAnalysisContext owner, int pointerSize)
    {
        var definition = owner is GenericInstanceTypeAnalysisContext instance ? instance.GenericType : owner;
        if (pointerSize != method.AppContext.Binary.PointerSizeBytes || method is ConcreteGenericMethodAnalysisContext || definition.GenericParameters.Count == 0
            || method.UnderlyingPointer == 0) return null;
        var cache = method.GetExtraData<Dictionary<(TypeAnalysisContext, int), Evidence?>>(CacheKey);
        if (cache == null) method.PutExtraData(CacheKey, cache = new());
        var key = (owner, pointerSize);
        if (cache.TryGetValue(key, out var cached)) return cached;
        // Cache failed proofs too: the registered metadata is immutable during analysis.
        cache[key] = null;
        var managedOwner = owner as GenericInstanceTypeAnalysisContext
            ?? new GenericInstanceTypeAnalysisContext(definition, definition.GenericParameters);
        if (!managedOwner.GenericArguments.All(a => BelongsToMethod(a, method))
            || !method.AppContext.MethodsByAddress.TryGetValue(method.UnderlyingPointer, out var methods)) return null;
        var candidates = methods.OfType<ConcreteGenericMethodAnalysisContext>()
            .Where(m => ReferenceEquals(m.BaseMethodContext, method)).ToArray();
        if (candidates.Length == 0) return null;
        var index = TypeMemoryLayoutIndex.GetOrCreate(method.AppContext);
        var native = new TypeMemoryLayout[candidates.Length];
        for (var i = 0; i < candidates.Length; i++)
        {
            var candidate = candidates[i];
            var arguments = managedOwner.GenericArguments.Select(a => GenericInstantiation.Instantiate(
                a, candidate.TypeGenericParameters, candidate.MethodGenericParameters)).ToArray();
            if (arguments.Any(HasUnresolvedRepresentation)) return null;
            native[i] = index.GetInstantiatedLayout(definition, arguments);
        }
        return cache[key] = new(index.GetLayout(managedOwner, pointerSize), native);
    }

    private static bool HasUnresolvedRepresentation(TypeAnalysisContext type) => type switch
    {
        GenericParameterTypeAnalysisContext => true,
        GenericInstanceTypeAnalysisContext generic => generic.GenericArguments.Any(HasUnresolvedRepresentation),
        WrappedTypeAnalysisContext wrapper => HasUnresolvedRepresentation(wrapper.ElementType),
        _ => Arm64FullySharedBody.IsMarker(type) || type.GenericParameters.Count != 0
    };

    internal static (FieldAnalysisContext Containing, long ContainingOffset, FieldAnalysisContext Sub, long SubOffset)?
        NestedField(MethodAnalysisContext method, TypeAnalysisContext owner, long offset, int pointerSize)
    {
        if (GetEvidence(method, owner, pointerSize) is not { } evidence) return null;
        var index = TypeMemoryLayoutIndex.GetOrCreate(method.AppContext);
        (FieldMemoryLayout Outer, FieldMemoryLayout Inner)? agreed = null;
        foreach (var native in evidence.Native)
        {
            (FieldMemoryLayout Outer, FieldMemoryLayout Inner)? match = null;
            foreach (var field in native.InstanceFields)
            {
                if (field.Offset is not { } start || field.Size is not { } size || offset < start || offset >= start + size
                    || !field.FieldType.IsValueType || field.FieldType.IsEnumType) continue;
                foreach (var sub in index.GetLayout(field.FieldType, pointerSize).InstanceFields)
                {
                    if (sub.Offset != offset - start || sub.Size == null) continue;
                    if (match != null) return null;
                    match = (field, sub);
                }
            }
            if (match is not { } found) return null;
            if (agreed is { } previous && (!Same(previous.Outer, found.Outer) || !Same(previous.Inner, found.Inner))) return null;
            agreed = found;
        }
        if (agreed is not { } pair) return null;
        var outerDefinition = Raw(pair.Outer.Field);
        var containing = evidence.Managed.InstanceFields.FirstOrDefault(f => ReferenceEquals(Raw(f.Field), outerDefinition))?.Field;
        if (containing == null) return null;
        var innerDefinition = Raw(pair.Inner.Field);
        var managedInnerDefinition = containing.FieldType is GenericInstanceTypeAnalysisContext nested ? nested.GenericType : containing.FieldType;
        if (!ReferenceEquals(innerDefinition.DeclaringType, managedInnerDefinition)) return null;
        FieldAnalysisContext inner = containing.FieldType is GenericInstanceTypeAnalysisContext innerOwner
            ? new ConcreteGenericFieldAnalysisContext(innerDefinition, innerOwner) : innerDefinition;
        return (containing, pair.Outer.Offset!.Value, inner, pair.Inner.Offset!.Value);
    }

    private static bool BelongsToMethod(TypeAnalysisContext type, MethodAnalysisContext method)
        => type switch
        {
            GenericParameterTypeAnalysisContext parameter => ReferenceEquals(parameter.Owner, method.DeclaringType) || ReferenceEquals(parameter.Owner, method),
            GenericInstanceTypeAnalysisContext generic => generic.GenericArguments.All(a => BelongsToMethod(a, method)),
            WrappedTypeAnalysisContext wrapper => BelongsToMethod(wrapper.ElementType, method),
            _ => type.GenericParameters.Count == 0
        };

    private static FieldAnalysisContext Raw(FieldAnalysisContext field)
    {
        while (field is ConcreteGenericFieldAnalysisContext concrete) field = concrete.BaseFieldContext;
        return field;
    }

    private static bool Same(FieldMemoryLayout left, FieldMemoryLayout right)
        => ReferenceEquals(Raw(left.Field), Raw(right.Field)) && left.Offset == right.Offset
            && left.Size == right.Size && left.Alignment == right.Alignment;
}
