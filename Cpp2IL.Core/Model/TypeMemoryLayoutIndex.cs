using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Diagnostics;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Model;

/// <summary>Application-scoped, read-only layout snapshots. Definitions must be stable until Clear is called.</summary>
public sealed class TypeMemoryLayoutIndex
{
    private const string ExtraDataKey = "TypeMemoryLayoutIndex";
    private readonly ApplicationAnalysisContext _app;
    private readonly ConcurrentDictionary<(TypeAnalysisContext Type, int PointerSize), Lazy<TypeMemoryLayout>> _layouts = new(new KeyComparer());
    private readonly ConcurrentDictionary<InstantiationKey, GenericInstanceTypeAnalysisContext> _instances = new(new InstantiationComparer());
    private readonly object _prepareLock = new();
    private volatile bool _prepared;
    public int CachedLayoutCount => _layouts.Count;
    public bool IsPrepared => _prepared;
    public TimeSpan PreparationTime { get; private set; }

    private TypeMemoryLayoutIndex(ApplicationAnalysisContext app) => _app = app;

    public static TypeMemoryLayoutIndex GetOrCreate(ApplicationAnalysisContext app)
    {
        if (app.GetExtraData<TypeMemoryLayoutIndex>(ExtraDataKey) is { } existing) return existing;
        lock (app)
        {
            if (app.GetExtraData<TypeMemoryLayoutIndex>(ExtraDataKey) is { } raced) return raced;
            var created = new TypeMemoryLayoutIndex(app);
            app.PutExtraData(ExtraDataKey, created);
            return created;
        }
    }

    public TypeMemoryLayout GetLayout(TypeAnalysisContext type, int? pointerSize = null)
    {
        if (!ReferenceEquals(type.AppContext, _app)) throw new ArgumentException("Type belongs to a different application.", nameof(type));
        var width = pointerSize ?? _app.Binary.PointerSizeBytes;
        if (width is not (4 or 8)) throw new ArgumentOutOfRangeException(nameof(pointerSize));
        return _layouts.GetOrAdd((type, width), key => new Lazy<TypeMemoryLayout>(() => Build(key.Type, key.PointerSize))).Value;
    }

    internal TypeMemoryLayout GetInstantiatedLayout(TypeAnalysisContext definition, IReadOnlyList<TypeAnalysisContext>? arguments)
    {
        if (arguments == null) return GetLayout(definition);
        // Cache by metadata identity, not a printed name: unrelated generic parameters
        // can have identical names. Repeated field queries must not build new layouts.
        var key = new InstantiationKey(definition, arguments.ToArray());
        var instance = _instances.GetOrAdd(key, k => new GenericInstanceTypeAnalysisContext(k.Definition, k.Arguments));
        return GetLayout(instance);
    }

    /// <summary>Call after metadata injection and before method analysis. Newly discovered types are cached on demand.</summary>
    public void EnsurePrepared()
    {
        if (_prepared) return;
        lock (_prepareLock)
        {
            if (_prepared) return;
            var timer = Stopwatch.StartNew();
            foreach (var type in _app.AllTypes.ToArray()) GetLayout(type);
            // Take one snapshot: do not recursively enumerate arbitrary generic combinations.
            foreach (var instance in _app.GenericInstanceTypesByIl2CppType.Values.ToArray()) GetLayout(instance.Value);
            PreparationTime = timer.Elapsed;
            _prepared = true;
            Logger.InfoNewline($"Prepared {CachedLayoutCount} type layouts in {PreparationTime.TotalMilliseconds:F0} ms.", "TypeMemoryLayout");
        }
    }

    /// <summary>Invalidate after changing definitions, only while method analysis is stopped.</summary>
    public void Clear()
    {
        lock (_prepareLock)
        {
            _layouts.Clear();
            _instances.Clear();
            PreparationTime = TimeSpan.Zero;
            _prepared = false;
        }
    }

    private TypeMemoryLayout Build(TypeAnalysisContext type, int pointerSize)
    {
        var instance = new List<FieldMemoryLayout>();
        var statics = new List<FieldMemoryLayout>();
        var unknown = new List<string>();
        var legacy = new List<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)>();
        bool legacyRange = true;
        var visited = new HashSet<TypeAnalysisContext>(ReferenceEqualityComparer.Instance);
        for (var current = type; current != null;)
        {
            var generic = current as GenericInstanceTypeAnalysisContext;
            var definition = generic?.GenericType ?? current;
            if (!visited.Add(definition)) { unknown.Add("Cyclic base type hierarchy."); break; }
            var open = IsOpen(current);
            var calculated = generic != null || definition.GenericParameters.Count > 0;
            var layoutOwner = generic ?? (calculated ? new GenericInstanceTypeAnalysisContext(definition, definition.GenericParameters) : current);
            var unsupported = calculated && !CanComputeHierarchy(layoutOwner, pointerSize);
            var offsets = new Dictionary<FieldAnalysisContext, long>(ReferenceEqualityComparer.Instance);
            if (calculated && !unsupported)
            {
                var arguments = generic?.GenericArguments ?? definition.GenericParameters.Cast<TypeAnalysisContext>().ToList();
                long? end = definition.IsValueType ? 0 : GenericInstanceFieldLayout.StartOfOwnFields(definition, arguments, pointerSize);
                if (end < 0) end = null;
                foreach (var raw in definition.Fields.Where(f => !f.IsStatic && (f.Attributes & FieldAttributes.Literal) == 0))
                {
                    var fieldType = GenericInstantiation.Instantiate(raw.FieldType, arguments, []);
                    var extent = Storage(fieldType, pointerSize);
                    if (end is { } start && extent is { } part)
                    {
                        var offset = Align(start, part.Alignment);
                        offsets.Add(raw, offset);
                        end = checked(offset + part.Size);
                    }
                    else
                    {
                        // Zero is aligned for any field. An unknown size only hides subsequent offsets.
                        if (end == 0) offsets.Add(raw, 0);
                        end = null;
                    }
                }
            }
            else if (!calculated && pointerSize == _app.Binary.PointerSizeBytes)
            {
                foreach (var field in definition.Fields.Where(f => !f.IsStatic && (f.BackingData != null || f is InjectedFieldAnalysisContext { Offset: >= 0 })
                    && (f.Attributes & FieldAttributes.Literal) == 0))
                    offsets.TryAdd(field, field.Offset);
            }
            long? staticEnd = calculated && UnsupportedDefinition(definition) ? null : 0;
            foreach (var raw in definition.Fields)
            {
                if ((raw.Attributes & FieldAttributes.Literal) != 0) continue;
                // Base static blocks are separate allocations. This snapshot describes
                // only this type's static storage, even while walking inherited instance fields.
                if (raw.IsStatic && !ReferenceEquals(current, type)) continue;
                var field = generic == null ? raw : new ConcreteGenericFieldAnalysisContext(raw, generic);
                var fieldType = field.FieldType;
                var extent = Storage(fieldType, pointerSize);
                long? offset = null;
                if (raw.IsStatic)
                {
                    if (calculated)
                    {
                        if (staticEnd is { } start && extent is { } part)
                        {
                            offset = Align(start, part.Alignment);
                            staticEnd = offset + part.Size;
                        }
                        else staticEnd = null;
                    }
                    else if (!open && pointerSize == _app.Binary.PointerSizeBytes && raw.Offset >= 0
                        && (raw.BackingData != null || raw is InjectedFieldAnalysisContext))
                        offset = raw.Offset;
                }
                else if (offsets.TryGetValue(raw, out var known) && known >= 0) offset = known;
                var item = new FieldMemoryLayout(field, fieldType, offset, extent?.Size, extent?.Alignment);
                (raw.IsStatic ? statics : instance).Add(item);
                if (offset == null || extent == null) unknown.Add($"Unproven field layout: {definition.FullName}::{raw.Name}");
                if (!raw.IsStatic && legacyRange && offset is { } address) legacy.Add((address, field, fieldType));
            }
            if (open) unknown.Add("Open generic arguments: only independently proven field layouts are available.");
            if (unsupported) unknown.Add("Generic layout or base storage extent is not proven.");
            if (generic != null) legacyRange = false;
            current = generic?.GenericType.BaseType is { } parent
                ? GenericInstantiation.Instantiate(parent, generic.GenericArguments, [])
                : generic == null ? current.BaseType : null;
        }

        var variable = type is SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext || type.FullName == "System.String";
        var storage = Storage(type, pointerSize);
        long? size = null;
        long? alignment = type.IsValueType ? storage?.Alignment : null;
        if (!variable && !IsOpen(type))
        {
            if (type.IsValueType) size = storage?.Size;
            else if (pointerSize == _app.Binary.PointerSizeBytes && type.Definition?.RawSizes is { instance_size: var native } && native >= 2L * pointerSize)
                size = native;
            // Closed reference generics have no native instance-size record. Keep total size unknown;
            // their individual proven field offsets remain usable.
        }
        long? dataOffset = null, stride = null;
        if (type is SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext)
        {
            dataOffset = pointerSize * 4L;
            stride = Storage(((WrappedTypeAnalysisContext)type).ElementType, pointerSize)?.Size;
        }
        if (variable) unknown.Add("Variable-length object: total instance size depends on runtime length.");
        else if (size == null) unknown.Add("Total instance size is not proven.");
        return new TypeMemoryLayout(type, pointerSize, instance, statics, size, alignment, variable, dataOffset, stride, unknown, legacy);
    }

    private static long Align(long offset, long alignment) => checked((offset + alignment - 1) / alignment * alignment);

    private static bool IsOpen(TypeAnalysisContext type, int depth = 0)
    {
        if (depth > 32) return true;
        return type switch
        {
            GenericParameterTypeAnalysisContext parameter => !IsReferenceParameter(parameter),
            GenericInstanceTypeAnalysisContext generic => generic.GenericArguments.Any(a => IsOpen(a, depth + 1)),
            WrappedTypeAnalysisContext wrapper => IsOpen(wrapper.ElementType, depth + 1),
            _ => type.GenericParameters.Count > 0
        };
    }

    internal static bool IsReferenceParameter(GenericParameterTypeAnalysisContext parameter)
        => (parameter.Attributes & GenericParameterAttributes.ReferenceTypeConstraint) != 0
            || parameter.ConstraintTypes.Any(t => t is not GenericParameterTypeAnalysisContext && !t.IsValueType
                && (t.Attributes & TypeAttributes.Interface) == 0
                && t.FullName is not ("System.Object" or "System.ValueType" or "System.Enum"));

    private static (long Size, long Alignment)? Storage(TypeAnalysisContext type, int pointerSize, int depth = 0)
    {
        if (depth > 16) return null;
        if (type is GenericParameterTypeAnalysisContext parameter)
            return IsReferenceParameter(parameter) ? (pointerSize, pointerSize) : null;
        if (!type.IsValueType || type is PointerTypeAnalysisContext) return (pointerSize, pointerSize);
        if (type.IsEnumType && type.Fields.FirstOrDefault(f => !f.IsStatic) is { } underlying)
            return Storage(underlying.FieldType, pointerSize, depth + 1);
        if (type.FullName is "System.Boolean" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
            or "System.Char" or "System.Int32" or "System.UInt32" or "System.Single" or "System.Int64" or "System.UInt64"
            or "System.Double" or "System.IntPtr" or "System.UIntPtr") return TypeSizes.SizeAndAlignment(type, pointerSize);
        var generic = type as GenericInstanceTypeAnalysisContext;
        // Native metadata describes one ABI. It cannot prove a struct's size under another ABI.
        if (generic == null && pointerSize != type.AppContext.Binary.PointerSizeBytes) return null;
        var definition = generic?.GenericType ?? type;
        if (generic != null && UnsupportedDefinition(definition)) return null;
        foreach (var field in definition.Fields.Where(f => !f.IsStatic))
            if (Storage(generic == null ? field.FieldType : GenericInstantiation.Instantiate(field.FieldType, generic.GenericArguments, []), pointerSize, depth + 1) == null)
                return null;
        return TypeSizes.SizeAndAlignment(type, pointerSize);
    }

    private static bool UnsupportedDefinition(TypeAnalysisContext type)
        => (type.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout
            || type.Definition is { PackingSize: > 0 } or { SpecifiedPackingSize: > 0 } or { ClassSizeIsDefault: false };

    private static bool CanComputeHierarchy(TypeAnalysisContext type, int pointerSize)
    {
        var seen = new HashSet<TypeAnalysisContext>(ReferenceEqualityComparer.Instance);
        bool own = true;
        for (var current = type; current != null;)
        {
            var generic = current as GenericInstanceTypeAnalysisContext;
            var definition = generic?.GenericType ?? current;
            if (!seen.Add(definition) || generic != null && UnsupportedDefinition(definition)) return false;
            if (generic == null && pointerSize != type.AppContext.Binary.PointerSizeBytes && definition.FullName != "System.Object") return false;
            if (!own)
                foreach (var field in definition.Fields.Where(f => !f.IsStatic))
                    if (Storage(generic == null ? field.FieldType : GenericInstantiation.Instantiate(field.FieldType, generic.GenericArguments, []), pointerSize) == null) return false;
            own = false;
            // Unboxed value storage has no inherited System.ValueType/Object header.
            if (current.IsValueType) return true;
            current = generic?.GenericType.BaseType is { } parent
                ? GenericInstantiation.Instantiate(parent, generic.GenericArguments, []) : generic == null ? current.BaseType : null;
        }
        return true;
    }

    private sealed class KeyComparer : IEqualityComparer<(TypeAnalysisContext Type, int PointerSize)>
    {
        public bool Equals((TypeAnalysisContext Type, int PointerSize) x, (TypeAnalysisContext Type, int PointerSize) y)
            => ReferenceEquals(x.Type, y.Type) && x.PointerSize == y.PointerSize;
        public int GetHashCode((TypeAnalysisContext Type, int PointerSize) obj)
            => HashCode.Combine(RuntimeHelpers.GetHashCode(obj.Type), obj.PointerSize);
    }

    private sealed record InstantiationKey(TypeAnalysisContext Definition, TypeAnalysisContext[] Arguments);
    private sealed class InstantiationComparer : IEqualityComparer<InstantiationKey>
    {
        public bool Equals(InstantiationKey? x, InstantiationKey? y) => ReferenceEquals(x, y)
            || x != null && y != null && ReferenceEquals(x.Definition, y.Definition)
            && x.Arguments.Length == y.Arguments.Length && x.Arguments.Where((a, n) => !ReferenceEquals(a, y.Arguments[n])).Any() == false;
        public int GetHashCode(InstantiationKey key)
        {
            var hash = RuntimeHelpers.GetHashCode(key.Definition);
            foreach (var argument in key.Arguments) hash = HashCode.Combine(hash, RuntimeHelpers.GetHashCode(argument));
            return hash;
        }
    }
}
