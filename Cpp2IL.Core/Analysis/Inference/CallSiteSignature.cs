using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>One interpretation of the call's managed contract, shared by forward and backward inference.</summary>
internal readonly record struct CallSiteSignature(MethodAnalysisContext Method, IReadOnlyList<TypeAnalysisContext>? ReceiverArguments)
{
    internal static CallSiteSignature? Read(Instruction instruction)
    {
        if (!instruction.HasSignatureArguments || instruction.Operands[0] is not MethodAnalysisContext method
            || GenericTypePreservation.ShouldDeferSharedGenericTyping(instruction, method)) return null;
        var first = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
        var receiverArguments = !method.IsStatic && first < instruction.Operands.Count
            ? LocalVariables.ReceiverInstantiation(method, instruction.Operands[first]) : null;
        // An unbound declaring T belongs to the callee, not the caller. A missing
        // or ambiguous receiver contract cannot type results/ref storage with it.
        if (!method.IsStatic && method is not ConcreteGenericMethodAnalysisContext
            && method.DeclaringType is { GenericParameters.Count: > 0 } && receiverArguments == null)
            return null;
        return new(method, receiverArguments);
    }

    private TypeAnalysisContext Instantiate(TypeAnalysisContext type) => ReceiverArguments == null ? type
        : GenericInstantiation.Instantiate(type, ReceiverArguments, Method.GenericParameters ?? []);

    internal TypeAnalysisContext? ReceiverType => ReceiverArguments != null && Method.DeclaringType is { } owner
        ? new GenericInstanceTypeAnalysisContext(owner, ReceiverArguments) : Method.DeclaringType;

    internal TypeAnalysisContext? ResultType => Method.Name is ".ctor" or ".cctor" ? ReceiverType : Instantiate(Method.ReturnType);
    internal TypeAnalysisContext ParameterType(int index) => Instantiate(Method.Parameters[index].ParameterType);
}
