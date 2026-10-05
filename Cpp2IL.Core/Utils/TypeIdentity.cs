using System;
using System.Collections.Generic;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// Structural identity of analysis types and runtime handles. Display names and
/// referring assemblies are not definitions. No global cache: contexts can be
/// completed or changed while the application model is being built.
/// </summary>
internal static class TypeIdentity
{
    internal static readonly IEqualityComparer<TypeAnalysisContext> Comparer = new TypeComparer();

    internal static bool Same(TypeAnalysisContext? a, TypeAnalysisContext? b)
    {
        var comparison = new Comparison();
        return comparison.Types(a, b);
    }

    internal static bool SameMethod(MethodAnalysisContext a, MethodAnalysisContext b)
    {
        var comparison = new Comparison();
        return comparison.Methods(a, b);
    }

    private struct Comparison
    {
        private HashSet<(object, object)>? _seen;
        private bool Seen(object a, object b) => !(_seen ??= new(PairComparer.Instance)).Add((a, b));

        internal bool Types(TypeAnalysisContext? a, TypeAnalysisContext? b)
        {
            if (ReferenceEquals(a, b)) return true;
            if (a == null || b == null || a.GetType() != b.GetType() || !ReferenceEquals(a.AppContext, b.AppContext)) return false;
            // Non-composite definitions are the hot path and require no allocations.
            if (a is not ReferencedTypeAnalysisContext)
                return a.Definition != null && ReferenceEquals(a.Definition, b.Definition)
                    && ReferenceEquals(a.DeclaringAssembly, b.DeclaringAssembly);
            // Only generic graphs can cycle through an owner/argument. Ordinary
            // wrappers and runtime handles lead to those graphs or to a definition;
            // do not allocate a visited set for each repeated scalar/handle query.
            if (a is GenericInstanceTypeAnalysisContext or GenericParameterTypeAnalysisContext && Seen(a, b)) return true;
            return (a, b) switch
            {
                (GenericInstanceTypeAnalysisContext x, GenericInstanceTypeAnalysisContext y) =>
                    Types(x.GenericType, y.GenericType) && Arguments(x.GenericArguments, y.GenericArguments),
                (GenericParameterTypeAnalysisContext x, GenericParameterTypeAnalysisContext y) =>
                    x.Type == y.Type && x.Index == y.Index && Owners(x.Owner, y.Owner),
                (CustomModifierTypeAnalysisContext x, CustomModifierTypeAnalysisContext y) =>
                    x.Required == y.Required && Types(x.ModifierType, y.ModifierType) && Types(x.ElementType, y.ElementType),
                (ArrayTypeAnalysisContext x, ArrayTypeAnalysisContext y) => x.Rank == y.Rank && Types(x.ElementType, y.ElementType),
                (WrappedTypeAnalysisContext x, WrappedTypeAnalysisContext y) => Types(x.ElementType, y.ElementType),
                (RuntimeClassTypeAnalysisContext x, RuntimeClassTypeAnalysisContext y) => Types(x.RepresentedType, y.RepresentedType),
                (StaticFieldStorageTypeAnalysisContext x, StaticFieldStorageTypeAnalysisContext y) => Types(x.OwnerType, y.OwnerType),
                (RgctxTableTypeAnalysisContext x, RgctxTableTypeAnalysisContext y) => Types(x.OwnerType, y.OwnerType),
                (MethodRgctxTableTypeAnalysisContext x, MethodRgctxTableTypeAnalysisContext y) => Methods(x.OwnerMethod, y.OwnerMethod),
                (RuntimeMethodInfoAnalysisContext x, RuntimeMethodInfoAnalysisContext y) =>
                    x.RequiresVirtualDispatch == y.RequiresVirtualDispatch
                    && (!x.RequiresVirtualDispatch || ReferenceEquals(x.VirtualDispatchReceiver, y.VirtualDispatchReceiver))
                    && Methods(x.RepresentedMethod, y.RepresentedMethod),
                (RuntimeFieldInfoAnalysisContext x, RuntimeFieldInfoAnalysisContext y) => Fields(x.RepresentedField, y.RepresentedField),
                (SentinelTypeAnalysisContext, SentinelTypeAnalysisContext) => true,
                _ => false // Unknown synthetic kinds must establish an explicit identity contract.
            };
        }

        private bool Owners(HasGenericParameters a, HasGenericParameters b) => ReferenceEquals(a, b) || (a, b) switch
        {
            (TypeAnalysisContext x, TypeAnalysisContext y) => Types(x, y),
            (MethodAnalysisContext x, MethodAnalysisContext y) => Methods(x, y),
            _ => false
        };

        private bool Arguments(IReadOnlyList<TypeAnalysisContext> a, IReadOnlyList<TypeAnalysisContext> b)
        {
            if (a.Count != b.Count) return false;
            for (var i = 0; i < a.Count; i++) if (!Types(a[i], b[i])) return false;
            return true;
        }

        internal bool Methods(MethodAnalysisContext a, MethodAnalysisContext b)
        {
            if (ReferenceEquals(a, b)) return true;
            if (!ReferenceEquals(a.AppContext, b.AppContext)) return false;
            var x = MethodDefinition(a); var y = MethodDefinition(b);
            if (!ReferenceEquals(x, y) && (x.Definition == null || !ReferenceEquals(x.Definition, y.Definition))) return false;
            if (Seen(a, b)) return true;
            return Types(a.DeclaringType, b.DeclaringType)
                && Arguments(a is ConcreteGenericMethodAnalysisContext ga ? ga.TypeGenericParameters : [],
                    b is ConcreteGenericMethodAnalysisContext gb ? gb.TypeGenericParameters : [])
                && Arguments(a is ConcreteGenericMethodAnalysisContext ma ? ma.MethodGenericParameters : [],
                    b is ConcreteGenericMethodAnalysisContext mb ? mb.MethodGenericParameters : []);
        }

        private bool Fields(FieldAnalysisContext a, FieldAnalysisContext b)
        {
            if (ReferenceEquals(a, b)) return true;
            var x = FieldDefinition(a); var y = FieldDefinition(b);
            return (ReferenceEquals(x, y) || x.BackingData != null && ReferenceEquals(x.BackingData.Field, y.BackingData?.Field))
                && Types(a.DeclaringType, b.DeclaringType);
        }
    }

    private static MethodAnalysisContext MethodDefinition(MethodAnalysisContext method)
    {
        while (method is ConcreteGenericMethodAnalysisContext generic) method = generic.BaseMethodContext;
        return method;
    }

    private static FieldAnalysisContext FieldDefinition(FieldAnalysisContext field)
    {
        while (field is ConcreteGenericFieldAnalysisContext generic) field = generic.BaseFieldContext;
        return field;
    }

    private sealed class PairComparer : IEqualityComparer<(object, object)>
    {
        internal static readonly PairComparer Instance = new();
        public bool Equals((object, object) x, (object, object) y) => ReferenceEquals(x.Item1, y.Item1) && ReferenceEquals(x.Item2, y.Item2);
        public int GetHashCode((object, object) pair) => HashCode.Combine(RuntimeHelpers.GetHashCode(pair.Item1), RuntimeHelpers.GetHashCode(pair.Item2));
    }

    private sealed class TypeComparer : IEqualityComparer<TypeAnalysisContext>
    {
        public bool Equals(TypeAnalysisContext? x, TypeAnalysisContext? y) => Same(x, y);
        public int GetHashCode(TypeAnalysisContext value) => Hash(value, 4);
    }

    // A bounded structural prefix is sufficient for hashing; collisions are resolved
    // by full equality. Depth truncation is independent of object sharing and handles
    // recursive generic owners without using mutable names or unbounded recursion.
    private static int Hash(TypeAnalysisContext? type, int depth)
    {
        if (type == null || depth == 0) return 0;
        var hash = new HashCode(); hash.Add(type.GetType()); hash.Add(RuntimeHelpers.GetHashCode(type.AppContext));
        switch (type)
        {
            case GenericInstanceTypeAnalysisContext g:
                hash.Add(Hash(g.GenericType, depth - 1)); AddArguments(ref hash, g.GenericArguments, depth); break;
            case GenericParameterTypeAnalysisContext p:
                hash.Add(p.Type); hash.Add(p.Index);
                hash.Add(p.Owner is TypeAnalysisContext t ? Hash(t, depth - 1) : p.Owner is MethodAnalysisContext ownerMethod ? HashMethod(ownerMethod, depth - 1) : RuntimeHelpers.GetHashCode(p.Owner)); break;
            case CustomModifierTypeAnalysisContext c:
                hash.Add(c.Required); hash.Add(Hash(c.ModifierType, depth - 1)); hash.Add(Hash(c.ElementType, depth - 1)); break;
            case WrappedTypeAnalysisContext w:
                if (w is ArrayTypeAnalysisContext a) hash.Add(a.Rank);
                hash.Add(Hash(w.ElementType, depth - 1)); break;
            case RuntimeClassTypeAnalysisContext c: hash.Add(Hash(c.RepresentedType, depth - 1)); break;
            case StaticFieldStorageTypeAnalysisContext s: hash.Add(Hash(s.OwnerType, depth - 1)); break;
            case RgctxTableTypeAnalysisContext r: hash.Add(Hash(r.OwnerType, depth - 1)); break;
            case MethodRgctxTableTypeAnalysisContext r: hash.Add(HashMethod(r.OwnerMethod, depth - 1)); break;
            case RuntimeMethodInfoAnalysisContext m:
                hash.Add(m.RequiresVirtualDispatch);
                if (m.RequiresVirtualDispatch) hash.Add(m.VirtualDispatchReceiver == null ? 0 : RuntimeHelpers.GetHashCode(m.VirtualDispatchReceiver));
                hash.Add(HashMethod(m.RepresentedMethod, depth - 1)); break;
            case RuntimeFieldInfoAnalysisContext f:
                var definition = FieldDefinition(f.RepresentedField);
                hash.Add(RuntimeHelpers.GetHashCode((object?)definition.BackingData?.Field ?? definition));
                hash.Add(Hash(f.RepresentedField.DeclaringType, depth - 1)); break;
            case SentinelTypeAnalysisContext: break;
            default:
                hash.Add(RuntimeHelpers.GetHashCode((object?)type.Definition ?? type));
                hash.Add(RuntimeHelpers.GetHashCode(type.DeclaringAssembly)); break;
        }
        return hash.ToHashCode();
    }

    private static int HashMethod(MethodAnalysisContext method, int depth)
    {
        if (depth == 0) return 0;
        var definition = MethodDefinition(method);
        var hash = new HashCode(); hash.Add(RuntimeHelpers.GetHashCode((object?)definition.Definition ?? definition));
        hash.Add(Hash(method.DeclaringType, depth - 1));
        AddArguments(ref hash, method is ConcreteGenericMethodAnalysisContext g ? g.TypeGenericParameters : [], depth);
        AddArguments(ref hash, method is ConcreteGenericMethodAnalysisContext m ? m.MethodGenericParameters : [], depth);
        return hash.ToHashCode();
    }

    private static void AddArguments(ref HashCode hash, IReadOnlyList<TypeAnalysisContext> arguments, int depth)
    {
        hash.Add(arguments.Count);
        // Bound branching as well as depth. Equality still inspects every argument.
        for (var i = 0; i < arguments.Count && i < 4; i++) hash.Add(Hash(arguments[i], depth - 1));
    }
}
