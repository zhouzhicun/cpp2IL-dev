using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Model;

/// <summary>Offsets use the native object base, or the unboxed base for value types. Null means unproven.</summary>
public sealed record FieldMemoryLayout(FieldAnalysisContext Field, TypeAnalysisContext FieldType, long? Offset, long? Size, long? Alignment);

/// <summary>A snapshot of storage facts. Static offsets belong to the field's declaring type's storage.</summary>
public sealed class TypeMemoryLayout
{
    public TypeAnalysisContext Type { get; }
    public int PointerSize { get; }
    public IReadOnlyList<FieldMemoryLayout> InstanceFields { get; }
    public IReadOnlyList<FieldMemoryLayout> StaticFields { get; }
    public long? InstanceSize { get; }
    public long? Alignment { get; }
    public bool IsVariableSize { get; }
    public long? ArrayDataOffset { get; }
    public long? ArrayElementStride { get; }
    public IReadOnlyList<string> UnknownReasons { get; }
    internal IReadOnlyList<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)> LegacyFields { get; }
    private readonly Dictionary<long, FieldAnalysisContext> _instanceByOffset;
    private readonly Dictionary<long, FieldAnalysisContext> _staticByOffset;

    internal TypeMemoryLayout(TypeAnalysisContext type, int pointerSize, List<FieldMemoryLayout> instanceFields,
        List<FieldMemoryLayout> staticFields, long? instanceSize, long? alignment, bool variableSize,
        long? arrayDataOffset, long? arrayElementStride, List<string> unknownReasons,
        List<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)> legacyFields)
    {
        Type = type;
        PointerSize = pointerSize;
        InstanceFields = instanceFields.AsReadOnly();
        StaticFields = staticFields.AsReadOnly();
        InstanceSize = instanceSize;
        Alignment = alignment;
        IsVariableSize = variableSize;
        ArrayDataOffset = arrayDataOffset;
        ArrayElementStride = arrayElementStride;
        UnknownReasons = unknownReasons.Distinct().ToList().AsReadOnly();
        LegacyFields = legacyFields.AsReadOnly();
        _instanceByOffset = Index(instanceFields);
        // Static storage belongs to exactly one declaring type. A base type's
        // offset zero must never fill an unknown/missing offset in derived storage.
        _staticByOffset = Index(staticFields.Where(f => ReferenceEquals(f.Field.DeclaringType, type)));
    }

    private static Dictionary<long, FieldAnalysisContext> Index(IEnumerable<FieldMemoryLayout> fields)
    {
        var result = new Dictionary<long, FieldAnalysisContext>();
        // Preserve the existing most-derived-first convention, including explicit layout overlaps.
        foreach (var field in fields)
            if (field.Offset is { } offset) result.TryAdd(offset, field.Field);
        return result;
    }

    public FieldAnalysisContext? FindFieldAtOffset(long offset, bool isStatic)
        => (isStatic ? _staticByOffset : _instanceByOffset).GetValueOrDefault(offset);
}
