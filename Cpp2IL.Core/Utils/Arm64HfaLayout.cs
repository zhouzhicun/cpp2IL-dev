using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

/// <summary>AAPCS64 homogeneous floating aggregates, classified after complete metadata layout.</summary>
internal static class Arm64HfaLayout
{
    internal sealed record Leaf(long Offset, TypeAnalysisContext Type, IReadOnlyList<(FieldAnalysisContext Field, long Offset)> Path);

    internal static List<Leaf>? Get(TypeAnalysisContext type)
    {
        if (!type.IsValueType || type.IsEnumType || type is WrappedTypeAnalysisContext or GenericParameterTypeAnalysisContext
            || type.FullName is "System.Single" or "System.Double") return null;
        return Visit(type, 0);

        List<Leaf>? Visit(TypeAnalysisContext current, int depth)
        {
            if (depth > 8) return null;
            if (current.FullName is "System.Single" or "System.Double")
                return [new(0, current, [])];
            if (!current.IsValueType || current.IsEnumType || current is WrappedTypeAnalysisContext or GenericParameterTypeAnalysisContext
                || (current.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout
                || current is GenericInstanceTypeAnalysisContext { GenericType.Definition.SpecifiedPackingSize: > 0 }) return null;
            var definition = current is GenericInstanceTypeAnalysisContext generic ? generic.GenericType : current;
            // For an instantiated homogeneous record every nested member has the base scalar's
            // alignment, not min(sizeof(nested), sizeof(pointer)). An explicit size needs separate proof.
            if (current is GenericInstanceTypeAnalysisContext &&
                ((current.Attributes & TypeAttributes.LayoutMask) != TypeAttributes.SequentialLayout
                 || definition.Definition is { ClassSizeIsDefault: false })) return null;
            var fields = current is GenericInstanceTypeAnalysisContext instance
                ? definition.Fields.Where(f => !f.IsStatic).Select(f => (FieldAnalysisContext)new ConcreteGenericFieldAnalysisContext(f, instance)).ToArray()
                : GenericInstanceFieldLayout.Layout(current, 8).OrderBy(f => f.Offset).Select(f => f.Field).ToArray();
            if (fields.Length == 0 || fields.Length != definition.Fields.Count(f => !f.IsStatic)) return null;
            var leaves = new List<Leaf>();
            long end = 0;
            foreach (var field in fields)
            {
                var offset = current is GenericInstanceTypeAnalysisContext ? end : field.Offset;
                if (offset != end || Visit(field.FieldType, depth + 1) is not { Count: > 0 } nested) return null;
                if (leaves.Count + nested.Count > 4 || nested.Any(l => l.Type.FullName != nested[0].Type.FullName)
                    || leaves.Count > 0 && leaves[0].Type.FullName != nested[0].Type.FullName) return null;
                var width = nested[0].Type.FullName == "System.Single" ? 4 : 8;
                leaves.AddRange(nested.Select(l => new Leaf(offset + l.Offset, l.Type, [(field, offset), .. l.Path])));
                end = offset + nested.Count * width;
            }
            return current is GenericInstanceTypeAnalysisContext || end == TypeSizes.UnboxedSize(current, 8) ? leaves : null;
        }
    }

    internal static long Size(IReadOnlyList<Leaf> layout) => layout.Count * (layout[0].Type.FullName == "System.Single" ? 4L : 8L);
}
