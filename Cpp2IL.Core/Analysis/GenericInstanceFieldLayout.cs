using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

//Resolves field offsets on generic types, which are all 0 in the metadata.
public static class GenericInstanceFieldLayout
{
    public static FieldAnalysisContext? FindFieldAtOffset(TypeAnalysisContext definition, long targetOffset)
        => FindFieldAtOffset(definition, targetOffset, null);

    /// <summary>
    /// Lays the generic definition's instance fields out with <paramref name="arguments"/> substituted (so a
    /// <c>T</c> field of a value-type argument gets that argument's size) and returns the one at
    /// <paramref name="targetOffset"/>. A value type is laid out unboxed - from offset 0 - because a struct local is
    /// addressed directly, whereas a reference type carries the object header first.
    /// </summary>
    public static FieldAnalysisContext? FindFieldAtOffset(TypeAnalysisContext definition, long targetOffset, IReadOnlyList<TypeAnalysisContext>? arguments)
    {
        var field = Model.TypeMemoryLayoutIndex.GetOrCreate(definition.AppContext)
            .GetInstantiatedLayout(definition, arguments).FindFieldAtOffset(targetOffset, false);
        // Preserve this legacy API's definition-returning contract. New consumers
        // query the layout directly to retain the instantiated declaring owner.
        return field is ConcreteGenericFieldAnalysisContext concrete ? concrete.BaseFieldContext : field;
    }

    /// <summary>
    /// A static field of a generic type by its offset in the static storage: the metadata has no offsets for generic
    /// definitions, and IL2CPP lays the statics out in declaration order at their natural alignment.
    /// </summary>
    public static FieldAnalysisContext? FindStaticFieldAtOffset(TypeAnalysisContext definition, long targetOffset, IReadOnlyList<TypeAnalysisContext>? arguments)
    {
        var field = Model.TypeMemoryLayoutIndex.GetOrCreate(definition.AppContext)
            .GetInstantiatedLayout(definition, arguments).FindFieldAtOffset(targetOffset, true);
        return field is ConcreteGenericFieldAnalysisContext concrete ? concrete.BaseFieldContext : field;
    }

    private static (long Size, long Alignment)? GetSizeAndAlignment(TypeAnalysisContext fieldType, int pointerSize)
        => TypeSizes.SizeAndAlignment(fieldType, pointerSize);

    /// <summary>
    /// Every instance field of a type with its offset and (instantiated) type: from the metadata for a plain type,
    /// computed for a generic instantiation. Value types are unboxed (offset 0 based).
    /// </summary>
    public static IEnumerable<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)> Layout(TypeAnalysisContext type, int pointerSize)
        => Cpp2IL.Core.Model.TypeMemoryLayoutIndex.GetOrCreate(type.AppContext).GetLayout(type, pointerSize).LegacyFields;

    internal static IEnumerable<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)> ComputeLayout(TypeAnalysisContext type, int pointerSize)
    {
        if (type is GenericInstanceTypeAnalysisContext { GenericType: { } definition, GenericArguments: { } arguments })
        {
            var offset = definition.IsValueType ? 0L : StartOfOwnFields(definition, arguments, pointerSize);
            if (offset < 0)
                yield break;

            foreach (var field in definition.Fields)
            {
                if (field.IsStatic)
                    continue;

                var fieldType = GenericInstantiation.Instantiate(field.FieldType, arguments, []);
                if (TypeSizes.SizeAndAlignment(fieldType, pointerSize) is not var (size, alignment))
                    yield break;

                offset = (offset + alignment - 1) & ~(alignment - 1);
                yield return (offset, new ConcreteGenericFieldAnalysisContext(field, (GenericInstanceTypeAnalysisContext)type), fieldType);
                offset += size;
            }

            yield break;
        }

        for (var candidate = type; candidate != null; candidate = candidate.BaseType)
        {
            if (candidate is GenericInstanceTypeAnalysisContext)
            {
                foreach (var inherited in ComputeLayout(candidate, pointerSize))
                    yield return inherited;
                yield break;
            }

            foreach (var field in candidate.Fields)
            {
                if (field.IsStatic || field.BackingData == null || (field.Attributes & System.Reflection.FieldAttributes.Literal) != 0)
                    continue;

                yield return (field.BackingData.FieldOffset, field, field.FieldType);
            }
        }
    }

    /// <summary>Where a reference type's own instance fields begin: after the object header and the base class's storage. -1 if unknown.</summary>
    internal static long StartOfOwnFields(TypeAnalysisContext definition, IReadOnlyList<TypeAnalysisContext>? arguments, int pointerSize)
    {
        var baseType = definition.BaseType;
        if (baseType == null || baseType.FullName == "System.Object")
            return 2L * pointerSize;

        if (baseType is GenericInstanceTypeAnalysisContext { GenericType: { } baseDefinition, GenericArguments: { } baseArguments })
        {
            // instantiate the base's arguments through this type's own, when this is itself being laid out generically
            var resolvedArguments = arguments != null ? baseArguments.Select(a => GenericInstantiation.Instantiate(a, arguments, [])).ToList() : baseArguments;
            return EndOfFields(baseDefinition, resolvedArguments, pointerSize);
        }

        // The standalone instance size includes tail padding. Derived IL2CPP fields can occupy that
        // padding; using sizeof(base) here moves a 4-byte aligned member after two final bools by 4 bytes.
        // Metadata offsets fix the occupied extent, while the derived member supplies its own alignment.
        if (baseType.Definition?.RawSizes is { instance_size: var baseSize } && baseSize >= 2L * pointerSize)
        {
            if (baseType.Definition.ClassSizeIsDefault == false
                || (baseType.Attributes & System.Reflection.TypeAttributes.LayoutMask) == System.Reflection.TypeAttributes.ExplicitLayout)
                return -1;
            long end = 2L * pointerSize;
            foreach (var field in ComputeLayout(baseType, pointerSize))
            {
                if (TypeSizes.SizeAndAlignment(field.Type, pointerSize) is not { } extent
                    || field.Offset < 2L * pointerSize || field.Offset + extent.Size > baseSize) return -1;
                end = System.Math.Max(end, field.Offset + extent.Size);
            }
            return end;
        }

        return -1;
    }

    /// <summary>The end of a (generic) reference type's fields, laid out from its own start. -1 if unknown.</summary>
    private static long EndOfFields(TypeAnalysisContext definition, IReadOnlyList<TypeAnalysisContext> arguments, int pointerSize)
    {
        var offset = StartOfOwnFields(definition, arguments, pointerSize);
        if (offset < 0)
            return -1;

        foreach (var field in definition.Fields)
        {
            if (field.IsStatic)
                continue;

            var fieldType = GenericInstantiation.Instantiate(field.FieldType, arguments, []);
            if (TypeSizes.SizeAndAlignment(fieldType, pointerSize) is not var (size, alignment))
                return -1;

            offset = (offset + alignment - 1) & ~(alignment - 1);
            offset += size;
        }

        return offset;
    }
}
