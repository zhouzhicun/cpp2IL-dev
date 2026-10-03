using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Model;

/// <summary>
/// Fast, cached answers to the metadata questions analysis asks over and over: "which context is the instantiation
/// of this generic method with these arguments", "which field of this type sits at this offset", "which type has
/// this full name". Instantiations are answered from the contexts the binary already has (the ones with real method
/// pointers) before a fresh context is made, so a retargeted call keeps its address and its MethodRef.
/// </summary>
public sealed class MetadataQueryIndex
{
    private const string ExtraDataKey = "MetadataQueryIndex";

    private readonly ApplicationAnalysisContext _appContext;
    private readonly ConcurrentDictionary<InstantiationKey, ConcreteGenericMethodAnalysisContext> _instantiations = new(new InstantiationComparer());
    private readonly ConcurrentDictionary<string, TypeAnalysisContext?> _typesByName = new();
    private readonly Lazy<bool> _instantiationsIndexed;

    private MetadataQueryIndex(ApplicationAnalysisContext appContext)
    {
        _appContext = appContext;
        _instantiationsIndexed = new Lazy<bool>(IndexExistingInstantiations);
    }

    public static MetadataQueryIndex GetOrCreate(ApplicationAnalysisContext appContext)
    {
        if (appContext.GetExtraData<MetadataQueryIndex>(ExtraDataKey) is { } existing)
            return existing;

        lock (appContext)
        {
            if (appContext.GetExtraData<MetadataQueryIndex>(ExtraDataKey) is { } raced)
                return raced;

            var created = new MetadataQueryIndex(appContext);
            appContext.PutExtraData(ExtraDataKey, created);
            return created;
        }
    }

    #region Generic instantiations

    /// <summary>
    /// The instantiation of <paramref name="baseMethod"/> with the given arguments: the binary's own context for it
    /// when one exists (so it carries the method pointer), otherwise a cached synthetic one.
    /// </summary>
    public ConcreteGenericMethodAnalysisContext GetInstantiation(MethodAnalysisContext baseMethod, IReadOnlyList<TypeAnalysisContext> typeArguments, IReadOnlyList<TypeAnalysisContext> methodArguments)
    {
        _ = _instantiationsIndexed.Value;

        var definition = baseMethod;
        while (definition is ConcreteGenericMethodAnalysisContext concrete) definition = concrete.BaseMethodContext;
        var key = new InstantiationKey(definition, typeArguments, methodArguments);

        return _instantiations.GetOrAdd(key, k => k.Definition.MakeConcreteGenericMethod(k.TypeArguments, k.MethodArguments));
    }

    // Display names are not metadata identity. In particular A<T>.T and B<T>.T
    // both print "T", but returning A's cached List<T>.ctor to B makes the call
    // reference a parameter outside B's scope. Whichever caller ran first used
    // to determine the result of all other callers, even with a concurrent map.
    // Snapshot the argument lists as callers may reuse their mutable lists.
    private sealed class InstantiationKey(MethodAnalysisContext definition,
        IReadOnlyList<TypeAnalysisContext> typeArguments, IReadOnlyList<TypeAnalysisContext> methodArguments)
    {
        internal readonly MethodAnalysisContext Definition = definition;
        internal readonly TypeAnalysisContext[] TypeArguments = typeArguments.ToArray();
        internal readonly TypeAnalysisContext[] MethodArguments = methodArguments.ToArray();
    }

    private sealed class InstantiationComparer : IEqualityComparer<InstantiationKey>
    {
        public bool Equals(InstantiationKey? a, InstantiationKey? b) => ReferenceEquals(a, b)
            || a != null && b != null && MethodIdentity.Same(a.Definition, b.Definition)
                && MethodIdentity.SameArguments(a.TypeArguments, b.TypeArguments)
                && MethodIdentity.SameArguments(a.MethodArguments, b.MethodArguments);

        public int GetHashCode(InstantiationKey key)
        {
            var hash = new HashCode();
            hash.Add(MethodHash(key.Definition));
            hash.Add(key.TypeArguments.Length);
            foreach (var argument in key.TypeArguments) hash.Add(TypeHash(argument));
            hash.Add(key.MethodArguments.Length);
            foreach (var argument in key.MethodArguments) hash.Add(TypeHash(argument));
            return hash.ToHashCode();
        }

        // Hash the same structural identity that MethodIdentity compares: actual
        // definitions and assembly contexts, parameter owner/kind/index, and
        // recursively instantiated/wrapped types. Names and native addresses are
        // intentionally absent (generic sharing gives distinct methods one VA).
        private static int MethodHash(MethodAnalysisContext method)
        {
            var definition = method;
            while (definition is ConcreteGenericMethodAnalysisContext generic) definition = generic.BaseMethodContext;
            var hash = new HashCode();
            hash.Add(RuntimeHelpers.GetHashCode((object?)definition.Definition ?? definition));
            hash.Add(TypeHash(method.DeclaringType));
            if (method is ConcreteGenericMethodAnalysisContext concrete)
            {
                foreach (var argument in concrete.TypeGenericParameters) hash.Add(TypeHash(argument));
                foreach (var argument in concrete.MethodGenericParameters) hash.Add(TypeHash(argument));
            }
            return hash.ToHashCode();
        }

        private static int TypeHash(TypeAnalysisContext? type)
        {
            if (type == null) return 0;
            var hash = new HashCode();
            hash.Add(RuntimeHelpers.GetHashCode(type.DeclaringAssembly));
            switch (type)
            {
                case GenericInstanceTypeAnalysisContext instance:
                    hash.Add(TypeHash(instance.GenericType));
                    foreach (var argument in instance.GenericArguments) hash.Add(TypeHash(argument));
                    break;
                case GenericParameterTypeAnalysisContext parameter:
                    hash.Add(parameter.Type); hash.Add(parameter.Index);
                    hash.Add(parameter.Owner is MethodAnalysisContext method ? MethodHash(method)
                        : parameter.Owner is TypeAnalysisContext owner ? TypeHash(owner)
                        : RuntimeHelpers.GetHashCode(parameter.Owner));
                    break;
                case WrappedTypeAnalysisContext wrapped:
                    hash.Add(type.GetType());
                    if (type is ArrayTypeAnalysisContext array) hash.Add(array.Rank);
                    hash.Add(TypeHash(wrapped.ElementType));
                    break;
                default:
                    hash.Add(RuntimeHelpers.GetHashCode((object?)type.Definition ?? type));
                    break;
            }
            return hash.ToHashCode();
        }
    }

    private bool IndexExistingInstantiations()
    {
        foreach (var methods in _appContext.MethodsByAddress.Values)
        {
            foreach (var method in methods)
            {
                if (method is not ConcreteGenericMethodAnalysisContext concrete)
                    continue;

                // a partial instantiation (open method generics) is not a usable target
                if (concrete.IsPartialInstantiation)
                    continue;

                var key = new InstantiationKey(concrete.BaseMethodContext, concrete.TypeGenericParameters, concrete.MethodGenericParameters);
                _instantiations.TryAdd(key, concrete);
            }
        }

        return true;
    }

    #endregion

    #region Fields

    /// <summary>
    /// The field of <paramref name="owner"/> (or a base type) at <paramref name="offset"/>, as the metadata records it.
    /// Constants are skipped, since they have no storage but record offset 0.
    /// </summary>
    public FieldAnalysisContext? FindFieldAtOffset(TypeAnalysisContext owner, long offset, bool isStatic)
        => TypeMemoryLayoutIndex.GetOrCreate(_appContext).GetLayout(owner).FindFieldAtOffset(offset, isStatic);

    #endregion

    #region Types

    /// <summary>The type with this full name in any assembly, or null.</summary>
    public TypeAnalysisContext? FindType(string fullName)
    {
        return _typesByName.GetOrAdd(fullName, name =>
        {
            foreach (var assembly in _appContext.Assemblies)
            {
                if (assembly.GetTypeByFullName(name) is { } type)
                    return type;
            }

            return null;
        });
    }

    #endregion
}
