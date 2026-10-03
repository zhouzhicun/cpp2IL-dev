using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Canonicalize names, not bytes: only exact scalar aliases with the same
// managed type share one cell. Reject genuine unions and partial overlaps.
internal static class ScalarAliasLayout
{
    internal static List<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)>? Read(
        TypeAnalysisContext type, int pointerSize)
    {
        var layout = GenericInstanceFieldLayout.Layout(type, pointerSize).OrderBy(f => f.Offset).ToList();
        var definition = type is GenericInstanceTypeAnalysisContext generic ? generic.GenericType : type;
        if ((definition.Attributes & TypeAttributes.LayoutMask) != TypeAttributes.ExplicitLayout) return layout;
        if (type is GenericInstanceTypeAnalysisContext || layout.Count == 0
            || TypeSizes.SizeAndAlignment(type, pointerSize)?.Size is not (> 0 and var extent)
            || type.Fields.Any(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0 && f.BackingData == null)) return null;
        var canonical = new List<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)>();
        long end = 0;
        foreach (var aliases in layout.GroupBy(f => f.Offset))
        {
            var first = aliases.First();
            if (first.Offset < end || !ScalarMemoryRecovery.IsScalar(first.Type)
                || TypeSizes.SizeAndAlignment(first.Type, pointerSize)?.Size is not (> 0 and var size)
                || first.Offset > extent - size
                || aliases.Any(f => !ConstructorInitializationSummary.SameType(f.Type, first.Type))) return null;
            canonical.Add(first); end = first.Offset + size;
        }
        return canonical;
    }
}
