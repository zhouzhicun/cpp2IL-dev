using System.Collections.Generic;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

internal static class MethodIdentity
{
    internal static bool Same(MethodAnalysisContext a, MethodAnalysisContext b)
    {
        if (ReferenceEquals(a, b))
            return true;

        var aDefinition = Definition(a);
        var bDefinition = Definition(b);
        if (!ReferenceEquals(aDefinition, bDefinition)
            && (aDefinition.Definition == null || !ReferenceEquals(aDefinition.Definition, bDefinition.Definition)))
            return false;

        return SameType(a.DeclaringType, b.DeclaringType)
            && SameArguments(a is ConcreteGenericMethodAnalysisContext ga ? ga.TypeGenericParameters : [],
                b is ConcreteGenericMethodAnalysisContext gb ? gb.TypeGenericParameters : [])
            && SameArguments(a is ConcreteGenericMethodAnalysisContext ma ? ma.MethodGenericParameters : [],
                b is ConcreteGenericMethodAnalysisContext mb ? mb.MethodGenericParameters : []);
    }

    private static MethodAnalysisContext Definition(MethodAnalysisContext method)
    {
        while (method is ConcreteGenericMethodAnalysisContext generic)
            method = generic.BaseMethodContext;
        return method;
    }

    internal static bool SameArguments(IReadOnlyList<TypeAnalysisContext> a, IReadOnlyList<TypeAnalysisContext> b)
    {
        if (a.Count != b.Count)
            return false;
        for (var i = 0; i < a.Count; i++)
            if (!SameType(a[i], b[i]))
                return false;
        return true;
    }

    internal static bool SameType(TypeAnalysisContext? a, TypeAnalysisContext? b)
    {
        if (ReferenceEquals(a, b))
            return true;
        if (a == null || b == null || !ReferenceEquals(a.DeclaringAssembly, b.DeclaringAssembly))
            return false;

        if (a is GenericInstanceTypeAnalysisContext ga && b is GenericInstanceTypeAnalysisContext gb)
            return SameType(ga.GenericType, gb.GenericType) && SameArguments(ga.GenericArguments, gb.GenericArguments);
        if (a is GenericParameterTypeAnalysisContext pa && b is GenericParameterTypeAnalysisContext pb)
            return pa.Type == pb.Type && pa.Index == pb.Index && SameOwner(pa.Owner, pb.Owner);
        if (a is WrappedTypeAnalysisContext wa && b is WrappedTypeAnalysisContext wb)
            return a.GetType() == b.GetType()
                && (a is not ArrayTypeAnalysisContext aa || b is ArrayTypeAnalysisContext ab && aa.Rank == ab.Rank)
                && SameType(wa.ElementType, wb.ElementType);

        // Metadata definitions and injected contexts carry identity; display names do not.
        return a.Definition != null && ReferenceEquals(a.Definition, b.Definition);
    }

    private static bool SameOwner(HasGenericParameters a, HasGenericParameters b) =>
        ReferenceEquals(a, b) || (a, b) switch
        {
            (MethodAnalysisContext ma, MethodAnalysisContext mb) => Same(ma, mb),
            (TypeAnalysisContext ta, TypeAnalysisContext tb) => SameType(ta, tb),
            _ => false
        };
}
