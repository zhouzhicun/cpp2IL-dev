using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Keeps generic code precisely typed. IL2CPP shares one body between all reference-type instantiations of a generic
/// method and names it after the shared instantiation (<c>Dictionary&lt;object, object&gt;.TryGetValue</c>), so a
/// naive reading of the call erases the real type arguments - and with them the types of every argument, return
/// value, field access and further call downstream. This module recovers the precise instantiation from two
/// independent sources and retargets the call to it:
/// <list type="bullet">
/// <item>the receiver's static type, when it is known to be a more specific instantiation of the same generic type;</item>
/// <item>the hidden <c>MethodInfo*</c> argument IL2CPP passes to shared bodies, which always names the exact
/// instantiation (type and method arguments).</item>
/// </list>
/// Because inferred types are set once and never revised, the retargeting has to happen before the shared
/// signature's types are stamped onto locals; <see cref="ShouldDeferSharedGenericTyping"/> holds typing back while
/// the receiver is still unknown.
/// </summary>
public static class GenericTypePreservation
{
    private const string ObjectFullName = "System.Object";

    /// <summary>Retargets every shared generic call whose precise instantiation can be determined. Returns whether any changed.</summary>
    public static bool RefineCalls(MethodAnalysisContext method)
    {
        var changed = false;
        var index = MetadataQueryIndex.GetOrCreate(method.AppContext);

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (!instruction.IsCall || instruction.Operands[0] is not ConcreteGenericMethodAnalysisContext target)
                continue;

            var refined = FromMethodInfoArgument(instruction, target) ?? FromReceiver(method, instruction, target, index);
            if (refined == null || ReferenceEquals(refined, target))
            {
                if (refined != null)
                    Logging.Logger.VerboseNewline($"refine {target.FullName}<{string.Join(",", target.MethodGenericParameters.Select(g => g.FullName))}>: already the precise one", "Generic");
                continue;
            }

            instruction.SetOperand(0, refined);

            // the result local may already carry the shared body's erased return type (object/T): the exact one wins
            if (instruction.OpCode == OpCode.Call && instruction.Operands.Count > 1 && instruction.Operands[1] is LocalVariable result
                && (result.Type == null || ReferenceEquals(result.Type, target.ReturnType) || result.Type.FullName == "System.Object")
                && !refined.IsVoid && refined.ReturnType is { } exactReturn && exactReturn.FullName != "System.Object")
                result.Type = exactReturn;

            changed = true;
        }

        return changed;
    }

    /// <summary>The exact instantiation named by the hidden MethodInfo argument, if it refines the current target.</summary>
    private static ConcreteGenericMethodAnalysisContext? FromMethodInfoArgument(Instruction call, ConcreteGenericMethodAnalysisContext target)
    {
        if (MetadataResolver.GetMethodInfoArgument(call) is not { RepresentedMethod: var represented })
            return null;
        if (represented is not ConcreteGenericMethodAnalysisContext precise)
        {
            Logging.Logger.VerboseNewline($"refine {target.FullName}: MethodInfo argument {represented.FullName} is not an instantiation", "Generic");
            return null;
        }

        if (!SameMethodDefinition(precise.BaseMethodContext, target.BaseMethodContext) || precise.IsPartialInstantiation)
        {
            Logging.Logger.VerboseNewline($"refine {target.FullName}: MethodInfo argument {precise.FullName} has base {precise.BaseMethodContext.FullName} (partial {precise.IsPartialInstantiation})", "Generic");
            return null;
        }

        var changed = false;
        if (!CompatibleArguments(target.TypeGenericParameters, precise.TypeGenericParameters, ref changed, 0)
            || !CompatibleArguments(target.MethodGenericParameters, precise.MethodGenericParameters, ref changed, 0) || !changed)
        {
            Logging.Logger.VerboseNewline($"refine {target.FullName}: [{string.Join(",", target.MethodGenericParameters.Select(t => t.FullName))}] -> [{string.Join(",", precise.MethodGenericParameters.Select(t => t.FullName))}] not a refinement", "Generic");
            return null;
        }

        return precise;
    }

    /// <summary>The instantiation implied by the receiver's static type, if it refines the current target.</summary>
    private static ConcreteGenericMethodAnalysisContext? FromReceiver(MethodAnalysisContext caller, Instruction call, ConcreteGenericMethodAnalysisContext target, MetadataQueryIndex index)
    {
        if (target.IsStatic)
            return null;

        var receiverIndex = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (receiverIndex >= call.Operands.Count)
            return null;

        var receiverType = StaticTypeOf(call.Operands[receiverIndex]);
        TypeAnalysisContext genericType;
        IReadOnlyList<TypeAnalysisContext> arguments;
        if (receiverType is GenericInstanceTypeAnalysisContext instance)
        {
            genericType = instance.GenericType;
            arguments = instance.GenericArguments;
        }
        else if (receiverType is { GenericParameters.Count: > 0 } definition)
        {
            // The implicit `this` of an open generic method is the definition,
            // not a separately allocated GenericInstanceTypeAnalysisContext.
            genericType = definition;
            arguments = definition.GenericParameters.Cast<TypeAnalysisContext>().ToArray();
        }
        else return null;

        var baseMethod = target.BaseMethodContext;
        if (baseMethod.DeclaringType is not { } declaringType)
            return null;

        if (!ReferenceEquals(genericType, declaringType) && (genericType.Definition == null || genericType.Definition != declaringType.Definition))
            return null;

        if (!IsRefinement(target.TypeGenericParameters, arguments)
            && !IsOpenCallerRebinding(caller, target.TypeGenericParameters, arguments))
            return null;

        return index.GetInstantiation(baseMethod, arguments, target.MethodGenericParameters);
    }

    // A native body for an open C# generic definition may be compiled from one concrete
    // instantiation (for example List<int>.GetRange inside CATListValue<T>.GetRange).
    // The concrete callee is then only a native sharing artifact: the managed receiver
    // List<T> is the authoritative call-site contract. Rebind only if at least one of
    // its generic arguments is the *caller's own* open parameter; ordinary concrete
    // callers and unrelated generic parameters cannot use this exception.
    private static bool IsOpenCallerRebinding(MethodAnalysisContext caller,
        IReadOnlyList<TypeAnalysisContext> nativeArguments, IReadOnlyList<TypeAnalysisContext> receiverArguments)
    {
        if (nativeArguments.Count != receiverArguments.Count || caller.DeclaringType == null)
            return false;

        var changed = false;
        for (var i = 0; i < nativeArguments.Count; i++)
        {
            if (SameDefinition(nativeArguments[i], receiverArguments[i])) continue;
            if (nativeArguments[i] is GenericParameterTypeAnalysisContext ||
                !ContainsCallerParameter(receiverArguments[i], caller, 0))
                return false;
            changed = true;
        }
        return changed;
    }

    private static bool ContainsCallerParameter(TypeAnalysisContext type, MethodAnalysisContext caller, int depth)
    {
        if (depth > 32) return false;
        return type switch
        {
            GenericParameterTypeAnalysisContext parameter =>
                ReferenceEquals(parameter.Owner, caller.DeclaringType)
                || ReferenceEquals(parameter.Owner, caller),
            GenericInstanceTypeAnalysisContext generic => generic.GenericArguments.Any(
                argument => ContainsCallerParameter(argument, caller, depth + 1)),
            WrappedTypeAnalysisContext wrapped => ContainsCallerParameter(wrapped.ElementType, caller, depth + 1),
            _ => false
        };
    }

    private static TypeAnalysisContext? StaticTypeOf(IOperand operand)
    {
        var type = operand switch
        {
            LocalVariable local => local.Type,
            AddressOf { Target: LocalVariable addressed } => addressed.Type,
            AddressOf { Target: FieldReference field } => field.Field.FieldType,
            FieldReference field => field.Field.FieldType,
            _ => null
        };
        // The ABI passes a value-type receiver by address; its generic arguments belong to the pointee.
        return type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext && type is WrappedTypeAnalysisContext wrapped
            ? wrapped.ElementType : type;
    }

    /// <summary>
    /// True if <paramref name="precise"/> is the same list with at least one shared placeholder (System.Object) replaced
    /// by a concrete reference type, and nothing else different.
    /// </summary>
    private static bool IsRefinement(IReadOnlyList<TypeAnalysisContext> shared, IReadOnlyList<TypeAnalysisContext> precise)
    {
        var refined = false;
        return CompatibleArguments(shared, precise, ref refined, 0) && refined;
    }

    // A shared method argument can itself be a value type, e.g. Envelope<object>. The
    // containing definition and every non-erased argument must agree before its leaf
    // reference arguments can be refined. Type and method arguments form one contract.
    private static bool CompatibleArguments(IReadOnlyList<TypeAnalysisContext> shared,
        IReadOnlyList<TypeAnalysisContext> precise, ref bool refined, int depth)
    {
        if (shared.Count != precise.Count || depth > 32) return false;
        for (var i = 0; i < shared.Count; i++)
        {
            if (!CompatibleType(shared[i], precise[i], ref refined, depth + 1)) return false;
        }
        return true;
    }

    private static bool CompatibleType(TypeAnalysisContext shared, TypeAnalysisContext precise, ref bool refined, int depth)
    {
        if (ReferenceEquals(shared, precise)) return true;
        if (depth > 32) return false;
        if (shared is GenericInstanceTypeAnalysisContext a && precise is GenericInstanceTypeAnalysisContext b)
            return SameDefinition(a.GenericType, b.GenericType)
                && CompatibleArguments(a.GenericArguments, b.GenericArguments, ref refined, depth);
        if (shared is WrappedTypeAnalysisContext left && precise is WrappedTypeAnalysisContext right)
            return shared.GetType() == precise.GetType()
                && (left is not ArrayTypeAnalysisContext array || right is ArrayTypeAnalysisContext other && array.Rank == other.Rank)
                && CompatibleType(left.ElementType, right.ElementType, ref refined, depth + 1);
        if (shared is GenericParameterTypeAnalysisContext first && precise is GenericParameterTypeAnalysisContext second)
            return ReferenceEquals(first.Owner, second.Owner) && first.Type == second.Type && first.Index == second.Index;
        if (SameDefinition(shared, precise)) return true;
        if (ReferenceEquals(shared, shared.AppContext.SystemTypes.SystemObjectType)
            && precise.FullName != ObjectFullName && !precise.IsValueType
            && precise is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext)
            && (precise is not GenericParameterTypeAnalysisContext parameter
                || (parameter.Attributes & System.Reflection.GenericParameterAttributes.NotNullableValueTypeConstraint) == 0))
        { refined = true; return true; }
        // Preserve the existing enum-sharing rule; nested containers must still match.
        if (IsEnumPlaceholder(shared) && precise.IsEnumType) { refined = true; return true; }
        return false;
    }

    private static bool SameDefinition(TypeAnalysisContext a, TypeAnalysisContext b) => ReferenceEquals(a, b)
        || a.Definition != null && ReferenceEquals(a.Definition, b.Definition) && ReferenceEquals(a.DeclaringAssembly, b.DeclaringAssembly);

    private static bool SameMethodDefinition(MethodAnalysisContext a, MethodAnalysisContext b) => ReferenceEquals(a, b)
        || a.Definition != null && ReferenceEquals(a.Definition, b.Definition) && ReferenceEquals(a.CustomAttributeAssembly, b.CustomAttributeAssembly);

    private static bool IsEnumPlaceholder(TypeAnalysisContext type) =>
        type.FullName is "System.SByteEnum" or "System.ByteEnum" or "System.Int16Enum" or "System.UInt16Enum"
            or "System.Int32Enum" or "System.UInt32Enum" or "System.Int64Enum" or "System.UInt64Enum";

    /// <summary>
    /// A call to an object-instantiated shared generic method says nothing precise about its arguments until the
    /// receiver's type is known and the call can be retargeted. Types are set once, so typing from the shared
    /// signature now would lock in "object" for good; wait while the receiver is still untyped.
    /// </summary>
    public static bool ShouldDeferSharedGenericTyping(Instruction instruction, MethodAnalysisContext calledMethod)
    {
        if (calledMethod is not ConcreteGenericMethodAnalysisContext target)
            return false;
        // A callee's unbound MVAR is not the caller's T. Wait for a complete MethodInfo instantiation.
        if (target.IsPartialInstantiation) return true;

        // A precise receiver only supplies the declaring type arguments. Method arguments
        // still come from MethodInfo, which may be an unresolved RGCTX load this round.
        // Do not stamp an erased nested value type onto a ref argument before that load
        // resolves. A matching concrete MethodInfo can also prove a genuine object argument.
        var firstArg = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
        var hiddenIndex = firstArg + (target.IsStatic ? 0 : 1) + target.Parameters.Count;
        if (instruction.HasSignatureArguments && hiddenIndex < instruction.Operands.Count
            && (target.MethodGenericParameters.Any(t => ContainsErasedReference(t, 0))
                || target.TypeGenericParameters.Any(t => ContainsErasedReference(t, 0))))
        {
            var changed = false;
            if (MetadataResolver.GetMethodInfoArgument(instruction) is not { RepresentedMethod: ConcreteGenericMethodAnalysisContext precise }
                || !SameMethodDefinition(target.BaseMethodContext, precise.BaseMethodContext)
                || precise.IsPartialInstantiation
                || !CompatibleArguments(target.TypeGenericParameters, precise.TypeGenericParameters, ref changed, 0)
                || !CompatibleArguments(target.MethodGenericParameters, precise.MethodGenericParameters, ref changed, 0) || changed)
                return true;
        }

        if (calledMethod.IsStatic) return false;
        var typeArguments = target.TypeGenericParameters;

        if (!typeArguments.Any(t => t.FullName == ObjectFullName))
            return false;

        var receiverIndex = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
        if (receiverIndex >= instruction.Operands.Count)
            return false;

        return instruction.Operands[receiverIndex] switch
        {
            LocalVariable { Type: null } => true,
            AddressOf { Target: LocalVariable { Type: null } } => true,
            MemoryOperand => true, // a field access that has not resolved to a field yet
            _ => false
        };
    }

    private static bool ContainsErasedReference(TypeAnalysisContext type, int depth) => depth <= 32
        && (ReferenceEquals(type, type.AppContext.SystemTypes.SystemObjectType)
            || type is GenericInstanceTypeAnalysisContext generic && generic.GenericArguments.Any(t => ContainsErasedReference(t, depth + 1))
            || type is WrappedTypeAnalysisContext wrapped && ContainsErasedReference(wrapped.ElementType, depth + 1));
}
