using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core.Analysis;

/// <summary>Lower an exact type value to a CLR token only where the managed consumer requires a type handle.</summary>
internal static class TypeHandleEmission
{
    public static bool TryEmit(IOperand operand, TypeAnalysisContext? expectedType, CilInstructionCollection il)
    {
        if (expectedType?.FullName != "System.RuntimeTypeHandle") return false;
        var represented = operand switch
        {
            RuntimeClassTypeAnalysisContext runtimeClass => runtimeClass.RepresentedType,
            TypeAnalysisContext type => type,
            // A local's runtime-class type can describe only its static bound, not its exact dynamic class.
            _ => null,
        };
        if (represented == null || represented is ReferencedTypeAnalysisContext
            and not (GenericParameterTypeAnalysisContext or GenericInstanceTypeAnalysisContext or WrappedTypeAnalysisContext))
            return false;
        il.Add(CilOpCodes.Ldtoken, represented.ToTypeSignature().ToTypeDefOrRef());
        return true;
    }
}
