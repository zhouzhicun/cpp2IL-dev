using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Analysis;

/// <summary>Resolve a declaring type's arguments through instantiated metadata inheritance.
/// Distinct implementations of the same generic interface are ambiguous; a search
/// limit or an invalid substitution never supplies a guessed contract.</summary>
internal static class GenericReceiverContract
{
    internal static TypeAnalysisContext? Resolve(TypeAnalysisContext receiver, TypeAnalysisContext declaration, int budget = 128)
    {
        if (budget < 1 || !ReferenceEquals(receiver.AppContext, declaration.AppContext)) return null;
        if (declaration is GenericInstanceTypeAnalysisContext declaredInstance) declaration = declaredInstance.GenericType;
        TypeAnalysisContext Definition(TypeAnalysisContext type) => type is GenericInstanceTypeAnalysisContext instance ? instance.GenericType : type;
        if (TypeIdentity.Same(Definition(receiver), declaration)) return receiver;

        var work = new Queue<TypeAnalysisContext>(); work.Enqueue(receiver);
        var visited = new HashSet<TypeAnalysisContext>(TypeIdentity.Comparer);
        TypeAnalysisContext? match = null;
        while (work.TryDequeue(out var current))
        {
            if (!visited.Add(current)) continue;
            if (visited.Count > budget) return null;
            var definition = Definition(current);
            if (TypeIdentity.Same(definition, declaration))
            {
                if (match != null && !TypeIdentity.Same(match, current)) return null;
                match = current;
            }
            if (current is GenericParameterTypeAnalysisContext parameter)
            {
                foreach (var constraint in parameter.ConstraintTypes) work.Enqueue(constraint);
                continue;
            }
            var arguments = current is GenericInstanceTypeAnalysisContext generic ? generic.GenericArguments
                : definition.GenericParameters.Cast<TypeAnalysisContext>().ToList();
            var parent = current.BaseType ?? definition.BaseType;
            if (parent != null)
            {
                if (!CanSubstitute(parent, definition, arguments.Count, 0)) return null;
                work.Enqueue(GenericInstantiation.Instantiate(parent, arguments, []));
            }
            foreach (var contract in definition.InterfaceContexts)
            {
                if (!CanSubstitute(contract, definition, arguments.Count, 0)) return null;
                work.Enqueue(GenericInstantiation.Instantiate(contract, arguments, []));
            }
        }
        return match;
    }

    // A VAR index is meaningful only in its owner's scope. Reject incomplete or
    // foreign templates instead of binding another type's T merely by its ordinal.
    // Limit nesting before Instantiate, including malformed cyclic templates.
    private static bool CanSubstitute(TypeAnalysisContext type, TypeAnalysisContext owner, int count, int depth) => depth <= 32 && type switch
    {
        GenericParameterTypeAnalysisContext p => p.Type == Il2CppTypeEnum.IL2CPP_TYPE_VAR && p.Index >= 0 && p.Index < count
            && p.Owner is TypeAnalysisContext parameterOwner && TypeIdentity.Same(parameterOwner, owner),
        GenericInstanceTypeAnalysisContext g => g.GenericArguments.All(a => CanSubstitute(a, owner, count, depth + 1)),
        CustomModifierTypeAnalysisContext c => CanSubstitute(c.ElementType, owner, count, depth + 1)
            && CanSubstitute(c.ModifierType, owner, count, depth + 1),
        WrappedTypeAnalysisContext w => CanSubstitute(w.ElementType, owner, count, depth + 1),
        _ => true
    };
}
