using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Native ABI evidence is local to this method entry. These leaves describe
// physical lanes only; their concrete fields must never be emitted as fields of T.
internal static class NativeGenericHfaLayout
{
    private const string Key = "NativeGenericHfaLayout";

    internal static List<Arm64HfaLayout.Leaf>? Get(MethodAnalysisContext method, TypeAnalysisContext type)
    {
        if (!type.HasAnyGenericParameters() || NativeGenericValueSize.Get(method, type, 8) is not (> 0 and var size)) return null;
        var cache = method.GetExtraData<Dictionary<TypeAnalysisContext, List<Arm64HfaLayout.Leaf>?>>(Key);
        if (cache == null) method.PutExtraData(Key, cache = new());
        if (cache.TryGetValue(type, out var prior)) return prior;
        cache[type] = null;
        if (!method.AppContext.MethodsByAddress.TryGetValue(method.UnderlyingPointer, out var entries)) return null;
        List<Arm64HfaLayout.Leaf>? agreed = null;
        foreach (var candidate in entries.OfType<ConcreteGenericMethodAnalysisContext>().Where(c => ReferenceEquals(c.BaseMethodContext, method)))
        {
            var physical = GenericInstantiation.Instantiate(type, candidate.TypeGenericParameters, candidate.MethodGenericParameters);
            if (Arm64HfaLayout.Get(physical) is not { Count: > 0 } layout || Arm64HfaLayout.Size(layout) != size
                || agreed != null && (agreed.Count != layout.Count || agreed.Where((leaf, i) =>
                    leaf.Offset != layout[i].Offset || leaf.Type.FullName != layout[i].Type.FullName).Any())) return null;
            agreed = layout;
        }
        return cache[type] = agreed;
    }
}
