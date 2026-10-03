using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// ABI of an actual fully-shared implementation, not the standard-signature adapter exposed
/// by MethodInfo.methodPointer/virtualMethodPointer. Evidence comes from the registered
/// generic instantiation at the same native entry and for the same managed definition.
/// </summary>
internal static class Arm64FullySharedBody
{
    internal static ConcreteGenericMethodAnalysisContext? Find(MethodAnalysisContext method)
    {
        if (method.UnderlyingPointer == 0
            || !method.AppContext.MethodsByAddress.TryGetValue(method.UnderlyingPointer, out var entries)) return null;
        var definition = Definition(method);
        return entries.OfType<ConcreteGenericMethodAnalysisContext>().FirstOrDefault(candidate =>
            ReferenceEquals(Definition(candidate), definition)
            && candidate.TypeGenericParameters.Concat(candidate.MethodGenericParameters).Any(IsMarker));
    }

    private static MethodAnalysisContext Definition(MethodAnalysisContext method) =>
        method is ConcreteGenericMethodAnalysisContext concrete ? concrete.BaseMethodContext : method;

    // Runtime.cpp DEFAULTS_GEN_INIT_OPTIONAL registers these IL2CPP ABI types. A user
    // generic named T, or a reference-shared System.Object instantiation, is not evidence.
    internal static bool IsMarker(TypeAnalysisContext type) => type.DefaultNamespace == "Unity.IL2CPP.Metadata"
        && type.DefaultName is "__Il2CppFullySharedGenericType" or "__Il2CppFullySharedGenericStructType";

    internal static bool VariableSize(TypeAnalysisContext type) => VariableSize(type, new HashSet<TypeAnalysisContext>());

    private static bool VariableSize(TypeAnalysisContext type, HashSet<TypeAnalysisContext> active)
    {
        // Type::HasVariableRuntimeSizeWhenFullyShared: byref/reference/pointer values
        // retain a pointer-sized representation; only inline variable-sized values change ABI.
        if (type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext) return false;
        if (IsMarker(type)) return true;
        if (type is GenericParameterTypeAnalysisContext generic)
            return !IsReferenceConstrained(generic);
        if (!type.IsValueType || !active.Add(type)) return false;
        try
        {
            if (type is GenericInstanceTypeAnalysisContext instance)
                return instance.GenericType.Fields.Where(f => !f.IsStatic).Any(f => VariableSize(
                    GenericInstantiation.Instantiate(f.FieldType, instance.GenericArguments, []), active));
            return type.GenericParameters.Count != 0 && type.Fields.Where(f => !f.IsStatic).Any(f => VariableSize(f.FieldType, active));
        }
        finally { active.Remove(type); }
    }

    private static bool IsReferenceConstrained(GenericParameterTypeAnalysisContext generic)
    {
        if ((generic.Attributes & GenericParameterAttributes.ReferenceTypeConstraint) != 0) return true;
        if ((generic.Attributes & GenericParameterAttributes.NotNullableValueTypeConstraint) != 0) return false;
        foreach (var constraint in generic.ConstraintTypes)
        {
            // Match MetadataCache::IsReferenceTypeGenericConstraint: another generic
            // parameter or an interface does not by itself prove a reference representation.
            if (constraint is GenericParameterTypeAnalysisContext || constraint.IsInterface || constraint.FullName == "System.ValueType") continue;
            if (constraint.FullName == "System.Enum") return false;
            return true;
        }
        return false;
    }
}
