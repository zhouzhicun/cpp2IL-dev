using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Method-local native storage evidence paired with the OPEN managed field.
// Consumers still have to prove a complete value copy; these offsets do not
// become the global layout of the managed generic definition.
internal static class NativeGenericFieldLayout
{
    internal sealed record Entry(FieldAnalysisContext Field, long Offset, long Size, long Alignment);
    private const string Key = "NativeGenericFieldLayout";

    internal static IReadOnlyList<Entry>? Get(MethodAnalysisContext method, TypeAnalysisContext owner)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8 || method is ConcreteGenericMethodAnalysisContext
            || owner is not GenericInstanceTypeAnalysisContext || owner.IsValueType
            || !owner.HasAnyGenericParameters() || !NativeGenericValueSize.Owned(owner, method)) return null;
        var cache = method.GetExtraData<Dictionary<TypeAnalysisContext, IReadOnlyList<Entry>?>>(Key);
        if (cache == null) method.PutExtraData(Key, cache = new());
        if (cache.TryGetValue(owner, out var prior)) return prior;
        cache[owner] = null;
        if (!method.AppContext.MethodsByAddress.TryGetValue(method.UnderlyingPointer, out var methods)) return null;
        var index = TypeMemoryLayoutIndex.GetOrCreate(method.AppContext);
        var managed = index.GetLayout(owner, 8).InstanceFields;
        if (managed.Count == 0 || managed.GroupBy(f => Definition(f.Field)).Any(g => g.Count() != 1)) return null;
        var byDefinition = managed.ToDictionary(f => Definition(f.Field), f => f.Field);
        List<Entry>? agreed = null;
        foreach (var candidate in methods.OfType<ConcreteGenericMethodAnalysisContext>()
                     .Where(c => ReferenceEquals(c.BaseMethodContext, method)))
        {
            var physical = GenericInstantiation.Instantiate(owner, candidate.TypeGenericParameters, candidate.MethodGenericParameters);
            if (physical.HasAnyGenericParameters()) return null;
            var layout = index.GetLayout(physical, 8);
            // Generic reference classes may have no reported total instance size.
            // Prove each field's occupied extent; do not invent object tail padding
            // or use this table as evidence for copying the entire object.
            if (layout.IsVariableSize || layout.InstanceFields.Count != managed.Count) return null;
            var entries = new List<Entry>();
            foreach (var field in layout.InstanceFields.OrderBy(f => f.Offset))
            {
                if (field.Offset is not (>= 16 and <= int.MaxValue and var offset)
                    || field.Size is not (> 0 and var size) || field.Alignment is not (> 0 and var alignment)
                    || size > int.MaxValue - offset
                    || layout.InstanceSize is { } total && offset > total - size
                    || !byDefinition.TryGetValue(Definition(field.Field), out var openField)
                    || entries.Count > 0 && entries[^1].Offset + entries[^1].Size > offset) return null;
                entries.Add(new(openField, offset, size, alignment));
            }
            if (agreed != null && !agreed.SequenceEqual(entries)) return null;
            agreed = entries;
        }
        return cache[owner] = agreed;
    }

    private static FieldAnalysisContext Definition(FieldAnalysisContext field)
    {
        while (field is ConcreteGenericFieldAnalysisContext concrete) field = concrete.BaseFieldContext;
        return field;
    }
}
