using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Physical extent of a value in this native body only. Never changes the managed
// type or the global metadata layout. Consumers must prove a COMPLETE value copy.
internal static class NativeGenericValueSize
{
    private const string Key = "NativeGenericValueSize";

    internal static long Get(MethodAnalysisContext method, TypeAnalysisContext type, int pointerSize)
    {
        if (!type.HasAnyGenericParameters()) return type.IsValueType ? TypeSizes.UnboxedSize(type, pointerSize) : 0;
        if (pointerSize != method.AppContext.Binary.PointerSizeBytes || method.UnderlyingPointer == 0
            || method is ConcreteGenericMethodAnalysisContext || !Owned(type, method)) return 0;
        var cache = method.GetExtraData<Dictionary<TypeAnalysisContext, long>>(Key);
        if (cache == null) method.PutExtraData(Key, cache = new());
        if (cache.TryGetValue(type, out var prior)) return prior;
        cache[type] = 0;
        if (!method.AppContext.MethodsByAddress.TryGetValue(method.UnderlyingPointer, out var entries)) return 0;
        var candidates = entries.OfType<ConcreteGenericMethodAnalysisContext>()
            .Where(c => ReferenceEquals(c.BaseMethodContext, method)).ToArray();
        if (candidates.Length == 0) return 0;
        (long Size, long Alignment)? agreed = null;
        foreach (var candidate in candidates)
        {
            var physical = GenericInstantiation.Instantiate(type, candidate.TypeGenericParameters, candidate.MethodGenericParameters);
            if (physical.HasAnyGenericParameters() || !physical.IsValueType || Arm64FullySharedBody.IsMarker(physical)
                || TypeSizes.SizeAndAlignment(physical, pointerSize) is not { Size: > 0 and <= 4096 } layout
                || agreed != null && agreed != layout) return 0;
            agreed = layout;
        }
        return cache[type] = agreed!.Value.Size;
    }

    internal static bool Owned(TypeAnalysisContext type, MethodAnalysisContext method) => type switch
    {
        GenericParameterTypeAnalysisContext parameter => ReferenceEquals(parameter.Owner, method)
            || ReferenceEquals(parameter.Owner, method.DeclaringType),
        GenericInstanceTypeAnalysisContext instance => instance.GenericArguments.All(t => Owned(t, method)),
        WrappedTypeAnalysisContext wrapper => Owned(wrapper.ElementType, method),
        _ => !type.HasAnyGenericParameters()
    };
}
