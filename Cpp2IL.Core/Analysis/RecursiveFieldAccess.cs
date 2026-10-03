using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Resolve an ordinary transfer wholly contained in one leaf of nested value fields.</summary>
internal static class RecursiveFieldAccess
{
    /// <summary>Resolve an address to actual managed field definitions, without inventing a transfer width.</summary>
    internal static List<(FieldAnalysisContext Field, long Offset)>? AddressPath(TypeAnalysisContext owner, long offset,
        int pointerSize, int depth = 0)
    {
        if (depth >= 8 || offset < 0 || owner.HasAnyGenericParameters()
            || owner is WrappedTypeAnalysisContext or GenericParameterTypeAnalysisContext
            || ScalarMemoryRecovery.IsScalar(owner)
            || owner is GenericInstanceTypeAnalysisContext { GenericType.Definition.SpecifiedPackingSize: > 0 }) return null;
        var layout = TypeMemoryLayoutIndex.GetOrCreate(owner.AppContext).GetLayout(owner, pointerSize);
        // An unknown field could overlap the candidate. Do not silently omit it from the proof.
        if (layout.IsVariableSize || layout.InstanceFields.Any(f => f.Offset is null or < 0 || f.Size is null or <= 0)) return null;
        var candidates = layout.InstanceFields.Where(f => offset >= f.Offset!.Value && offset - f.Offset.Value < f.Size!.Value).ToArray();
        var field = EquivalentAlias(candidates);
        if (field == null) return null;
        if (field.Offset > int.MaxValue) return null;
        var relative = offset - field.Offset!.Value;
        if (relative == 0) return [(field.Field, field.Offset.Value)];
        // Only inline value storage contributes nested offsets. A reference field requires a load first.
        if (!field.FieldType.IsValueType || field.FieldType.IsEnumType) return null;
        var suffix = AddressPath(field.FieldType, relative, pointerSize, depth + 1);
        if (suffix == null) return null;
        suffix.Insert(0, (field.Field, field.Offset.Value));
        return suffix;
    }

    internal static FieldReference? Resolve(TypeAnalysisContext owner, LocalVariable storage, long offset,
        Instruction instruction, int pointerSize, List<(Instruction Before, Instruction Inserted)> insertions)
    {
        var width = instruction.MemoryAccessSize;
        if (instruction.OpCode != OpCode.Move || width <= 0 || offset < 0
            || instruction.NativeMemoryAccess is { Ordered: true }
            || instruction.NativeMemoryAccess is { } access && access.ByteCount != width) return null;
        var path = Path(owner, offset, width, pointerSize, 0);
        if (path == null || path.Count < 2) return null;
        FieldReference? current = null;
        foreach (var part in path)
        {
            if (current != null)
            {
                var holder = new LocalVariable("nestedOwner", new Register(null, "NESTEDOWNER"),
                    new ByRefTypeAnalysisContext(current.Field.FieldType));
                insertions.Add((instruction, new Instruction(-1, OpCode.Move, holder, new AddressOf(current))));
                storage = holder;
            }
            current = new FieldReference(part.Field, storage, checked((int)part.Offset));
        }
        return current;
    }

    internal static List<(FieldAnalysisContext Field, long Offset)>? Path(TypeAnalysisContext owner, long offset,
        int width, int pointerSize, int depth)
    {
        if (depth >= 8 || owner.HasAnyGenericParameters()
            || owner is GenericInstanceTypeAnalysisContext { GenericType.Definition.SpecifiedPackingSize: > 0 }) return null;
        var candidates = GenericInstanceFieldLayout.Layout(owner, pointerSize)
            .Select(f => (f.Offset, f.Field, f.Type, Size: TypeSizes.SizeAndAlignment(f.Type, pointerSize)?.Size ?? 0))
            .Where(f => f.Offset >= 0 && f.Size > 0 && offset >= f.Offset && offset - f.Offset < f.Size).ToArray();
        if (candidates.Length == 0) return null;
        // A union can expose both a packed word and its individual byte fields.
        // An exact native transfer span selects one managed view without inventing
        // bit extraction. Same-span views of different managed types remain ambiguous.
        if (candidates.Length > 1 && (owner.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout)
        {
            var exact = candidates.Where(f => f.Offset == offset && f.Size == width).ToArray();
            if (exact.Length > 0) candidates = exact;
        }
        var field = candidates[0];
        // Explicit-layout aliases such as Vector2i.y and Vector2i.height are
        // interchangeable storage only when their complete native spans and
        // managed types agree. A true union or a partial overlap remains unknown.
        if (candidates.Skip(1).Any(other => other.Offset != field.Offset || other.Size != field.Size
            || !ReferenceEquals(other.Type, field.Type))) return null;
        var relative = offset - field.Offset;
        if (field.Offset > int.MaxValue || width > field.Size - relative) return null;
        if (relative == 0 && width == field.Size) return [(field.Field, field.Offset)];
        if (!field.Type.IsValueType || field.Type.IsEnumType
            || field.Type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext) return null;
        var suffix = Path(field.Type, relative, width, pointerSize, depth + 1);
        if (suffix == null) return null;
        suffix.Insert(0, (field.Field, field.Offset));
        return suffix;
    }

    private static FieldMemoryLayout? EquivalentAlias(FieldMemoryLayout[] candidates)
    {
        if (candidates.Length == 0) return null;
        var first = candidates[0];
        return candidates.Skip(1).Any(other => other.Offset != first.Offset || other.Size != first.Size
            || !ReferenceEquals(other.FieldType, first.FieldType)) ? null : first;
    }
}
