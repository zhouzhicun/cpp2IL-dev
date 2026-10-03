using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

public static class TypeSizes
{
    // Unboxed size of a value type, so the metadata's boxed size - the two pointer fields in the header. 0 if we
    // don't know (no definition, e.g. an open generic).
    public static long UnboxedSize(TypeAnalysisContext type, int pointerSize)
    {
        var header = 2L * pointerSize;

        if (type.Definition?.RawSizes is { instance_size: var boxed } && boxed > header && type is not GenericInstanceTypeAnalysisContext)
            return boxed - header;

        // The metadata has no size for a generic instantiation, so lay its fields out with the arguments substituted
        if (type is GenericInstanceTypeAnalysisContext { GenericType: { } definition, GenericArguments: { } arguments } && type.IsValueType)
            return Layout(definition, arguments, pointerSize, 0)?.Size ?? 0;

        return 0;
    }

    private static (long Size, long Alignment)? Layout(TypeAnalysisContext definition, IReadOnlyList<TypeAnalysisContext> arguments, int pointerSize, int depth)
    {
        if (depth > 8 || (definition.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout
            || definition.Definition is { PackingSize: > 0 } or { SpecifiedPackingSize: > 0 })
            return null;

        long offset = 0;
        long maxAlignment = 1;

        foreach (var field in definition.Fields)
        {
            if (field.IsStatic)
                continue;

            var fieldType = Cpp2IL.Core.Utils.GenericInstantiation.Instantiate(field.FieldType, arguments, []);
            if (SizeAndAlignment(fieldType, pointerSize, depth + 1) is not var (size, alignment) || size == 0)
                return null;

            offset = (offset + alignment - 1) & ~(alignment - 1);
            offset += size;
            if (alignment > maxAlignment)
                maxAlignment = alignment;
        }

        if (offset == 0)
            return null;

        return ((offset + maxAlignment - 1) & ~(maxAlignment - 1), maxAlignment);
    }

    /// <summary>Size and alignment of a field of the given type, or null if it cannot be determined.</summary>
    public static (long Size, long Alignment)? SizeAndAlignment(TypeAnalysisContext fieldType, int pointerSize, int depth = 0)
    {
        if (depth > 8) return null;
        if (fieldType is GenericParameterTypeAnalysisContext parameter)
            return Model.TypeMemoryLayoutIndex.IsReferenceParameter(parameter) ? (pointerSize, pointerSize) : null;
        if (fieldType is PointerTypeAnalysisContext || !fieldType.IsValueType)
            return (pointerSize, pointerSize);

        if (fieldType.IsEnumType && fieldType.Fields.FirstOrDefault(f => !f.IsStatic) is { } underlying)
            return SizeAndAlignment(underlying.FieldType, pointerSize, depth);

        switch (fieldType.FullName)
        {
            case "System.Boolean" or "System.Byte" or "System.SByte":
                return (1, 1);
            case "System.Int16" or "System.UInt16" or "System.Char":
                return (2, 2);
            case "System.Int32" or "System.UInt32" or "System.Single":
                return (4, 4);
            case "System.Int64" or "System.UInt64" or "System.Double":
                return (8, 8);
            case "System.IntPtr" or "System.UIntPtr":
                return (pointerSize, pointerSize);
        }

        // Size does not determine alignment: a 16-byte record of four floats remains 4-byte aligned.
        // For instantiated generics the same recursive field layout must determine both quantities.
        if (fieldType is GenericInstanceTypeAnalysisContext { GenericType: { } definition, GenericArguments: { } arguments })
            return Layout(definition, arguments, pointerSize, depth);
        var nested = UnboxedSize(fieldType, pointerSize);
        if (nested == 0) return null;
        if ((fieldType.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout)
            return ExplicitLayoutFromMetadata(fieldType, pointerSize, nested, depth + 1);
        long alignmentOfType = 1;
        foreach (var field in fieldType.Fields.Where(f => !f.IsStatic))
        {
            if (SizeAndAlignment(field.FieldType, pointerSize, depth + 1) is not { } part) return null;
            alignmentOfType = System.Math.Max(alignmentOfType, part.Alignment);
        }
        if (fieldType.Definition is { PackingSize: > 0 } metadata)
            alignmentOfType = System.Math.Min(alignmentOfType, metadata.PackingSize);
        // An incompatible metadata extent needs more layout evidence, not a guessed alignment.
        return nested % alignmentOfType == 0 ? (nested, alignmentOfType) : null;
    }

    // Metadata gives the exact extent and offsets for a non-generic explicit value type.
    // Naturally aligned overlapping fields have a known ABI alignment too. Selecting
    // a managed field view is a separate transfer-width/type proof, not a layout-size
    // decision. Gaps, packing, misaligned offsets and unknown extents remain unsupported.
    private static (long Size, long Alignment)? ExplicitLayoutFromMetadata(
        TypeAnalysisContext type, int pointerSize, long size, int depth)
    {
        if (type is GenericInstanceTypeAnalysisContext || type.Definition?.SpecifiedPackingSize > 0)
            return null;
        var spans = new List<(long Start, long End, TypeAnalysisContext Type)>();
        long alignment = 1;
        foreach (var field in type.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0))
        {
            var start = field.Offset;
            if (start < 0
                || SizeAndAlignment(field.FieldType, pointerSize, depth) is not { } part
                || start % part.Alignment != 0 || start > size - part.Size)
                return null;
            alignment = System.Math.Max(alignment, part.Alignment);
            var end = start + part.Size;
            if (spans.Any(span => span.Start == start && span.End == end &&
                ReferenceEquals(span.Type, field.FieldType))) continue;
            spans.Add((start, end, field.FieldType));
        }
        if (spans.Count == 0 || size % alignment != 0) return null;
        spans.Sort((left, right) => left.Start.CompareTo(right.Start));
        long covered = 0;
        foreach (var span in spans)
        {
            if (span.Start > covered) return null;
            covered = System.Math.Max(covered, span.End);
        }
        return covered == size ? (size, alignment) : null;
    }
}
