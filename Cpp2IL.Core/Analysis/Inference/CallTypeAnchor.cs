using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>
/// Instantiated managed call contract captured once per inference epoch. Forward
/// result evidence and backward use constraints must interpret the same receiver
/// and generic arguments. A contract is not proof of an exact dynamic type.
/// </summary>
internal sealed record CallTypeAnchor(MethodAnalysisContext Method, TypeAnalysisContext? ReceiverType,
    TypeAnalysisContext? ResultType, IReadOnlyList<TypeAnalysisContext> ParameterTypes)
{
    internal static Dictionary<Instruction, CallTypeAnchor> Capture(IEnumerable<Instruction> instructions)
    {
        var anchors = new Dictionary<Instruction, CallTypeAnchor>();
        foreach (var instruction in instructions)
            if (CallSiteSignature.Read(instruction) is { } signature)
                anchors.Add(instruction, new(signature.Method, signature.ReceiverType, signature.ResultType,
                    Enumerable.Range(0, signature.Method.Parameters.Count).Select(signature.ParameterType).ToArray()));
        return anchors;
    }
}
