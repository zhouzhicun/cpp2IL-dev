using System;
using System.Collections.Generic;
using System.Collections.Concurrent;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Analysis.Inference;
using System.Reflection;
using Disarm;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Unity;

public sealed record UnityFieldMapping(FieldMemoryLayout Layout, bool IsStatic, string StorageKind);
public sealed record UnityAccessorMapping(PropertyAnalysisContext Property, MethodAnalysisContext Method,
    bool IsWrite, AccessorFieldProof? FieldProof, string Status);

public sealed class UnityMemberMap
{
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, UnityMemberMap> Maps = new();
    private readonly ApplicationAnalysisContext _app;
    private readonly ConcurrentDictionary<TypeAnalysisContext, IReadOnlyList<UnityFieldMapping>> _fields = new();
    private readonly Lazy<Dictionary<MethodAnalysisContext, List<UnityAccessorMapping>>> _accessors;
    private UnityMemberMap(ApplicationAnalysisContext app)
    {
        _app = app;
        _accessors = new(BuildAccessors);
    }
    public static UnityMemberMap GetOrCreate(ApplicationAnalysisContext app) => Maps.GetValue(app, a => new(a));
    public static bool IsUnityType(TypeAnalysisContext type) => type.DeclaringAssembly.CleanAssemblyName is "UnityEngine"
        || type.DeclaringAssembly.CleanAssemblyName.StartsWith("UnityEngine.", StringComparison.Ordinal);
    public IReadOnlyList<UnityFieldMapping> Fields(TypeAnalysisContext type)
    {
        if (!ReferenceEquals(type.AppContext, _app) || !IsUnityType(type)) return Array.Empty<UnityFieldMapping>();
        return _fields.GetOrAdd(type, owner =>
        {
            var layout = TypeMemoryLayoutIndex.GetOrCreate(_app).GetLayout(owner);
            return layout.InstanceFields.Select(f => new UnityFieldMapping(f, false, Kind(f.Field)))
                .Concat(layout.StaticFields.Select(f => new UnityFieldMapping(f, true, Kind(f.Field)))).ToList().AsReadOnly();
        });
    }
    public UnityAccessorMapping? Accessor(MethodAnalysisContext method)
        => _accessors.Value.TryGetValue(method, out var found) && found.Count == 1 ? found[0] : null;
    public UnityAccessorMapping? EquivalentAccessor(FieldAnalysisContext field, bool write)
    {
        var candidates = _accessors.Value.Values.Where(v => v.Count == 1).Select(v => v[0])
            .Where(a => a.IsWrite == write && a.Method.Visibility == MethodAttributes.Public
                && a.FieldProof is { } proof && ReferenceEquals(proof.Field, field)).Take(2).ToArray();
        return candidates.Length == 1 ? candidates[0] : null;
    }
    public IReadOnlyList<UnityAccessorMapping> Accessors => _accessors.Value.Values.SelectMany(v => v).ToList().AsReadOnly();

    private static string Kind(FieldAnalysisContext field) => field.DeclaringType.FullName == "UnityEngine.Object"
        && field.Name == "m_CachedPtr" && field.FieldType.FullName == "System.IntPtr" ? "managed_native_handle" : "managed_field";

    private Dictionary<MethodAnalysisContext, List<UnityAccessorMapping>> BuildAccessors()
    {
        var result = new Dictionary<MethodAnalysisContext, List<UnityAccessorMapping>>();
        foreach (var type in _app.AllTypes.Where(IsUnityType))
        {
            _ = Fields(type);
            foreach (var property in type.Properties)
            {
                Add(property, property.Getter, false);
                Add(property, property.Setter, true);
            }
        }
        return result;

        void Add(PropertyAnalysisContext property, MethodAnalysisContext? method, bool write)
        {
            if (method == null) return;
            AccessorFieldProof? proof = null;
            var status = "metadata_accessor_without_field_equivalence";
            if (_app.InstructionSet is NewArmV8InstructionSet && method.UnderlyingPointer != 0
                && !method.IsAbstract && !method.IsStatic && !method.IsVirtual)
            {
                try
                {
                    method.EnsureRawBytes();
                    if (method.RawBytes.Length == 8)
                        proof = Arm64AccessorProof.Describe(method, write,
                            TypeMemoryLayoutIndex.GetOrCreate(_app).GetLayout(property.DeclaringType),
                            Disassembler.Disassemble(method.RawBytes.ToArray(), method.UnderlyingPointer).ToArray());
                    if (proof != null && !ReferenceTypeConstraints.Same(property.PropertyType, proof.Field.FieldType)) proof = null;
                    if (proof != null) status = "native_field_equivalence";
                }
                catch (Exception) { status = "native_proof_unavailable"; }
            }
            if (!result.TryGetValue(method, out var list)) result[method] = list = [];
            list.Add(new(property, method, write, proof, status));
        }
    }
}
