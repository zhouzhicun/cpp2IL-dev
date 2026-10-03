using System.Collections.Generic;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>
/// The type inference driver: builds the shared facts once, then applies every inferrer to every instruction, in
/// declared order, and repeats while anything changes. Inferrers are disjoint by instruction shape and monotonic, so
/// the fixed point exists and the order only decides which rule gets to a local first.
/// </summary>
public static class TypeInference
{
    public static readonly IReadOnlyList<ITypeInferrer> Inferrers =
    [
        new TypeTestResultInferrer(),
        new ValueTransferInferrer(),
        new LiteralWidthInferrer(),
        new ComparisonTypeInferrer(),
        new ArithmeticResultInferrer(),
    ];

    private const int MaxRounds = 16;

    public static bool RunOnce(MethodAnalysisContext method)
    {
        // A narrowed frame read must select its metadata leaf before the transfer
        // inferrer can spread the enclosing aggregate through copies and phi inputs.
        var changed = FrameScalarLoadRecovery.Run(method);
        changed |= NativeIntegerLoadRecovery.Run(method);
        var context = InferenceContext.Build(method);
        LocalVariables.DereferencedLocals = context.Dereferenced;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            foreach (var inferrer in Inferrers)
            {
                var before = LocalVariables.TracingTypeChanges(method) ? instruction.ToString() : null;
                var inferred = inferrer.Infer(instruction, context);
                changed |= inferred;
                if (inferred && before != null) LocalVariables.TraceTypeChange(method, inferrer.Name, before, instruction);
            }
        changed |= NativeFloatBitRecovery.Run(method);
        changed |= NativeWordResultTyping.Run(method);
        return changed;
    }

    public static bool Run(MethodAnalysisContext method)
    {
        var changed = false;
        for (var i = 0; i < MaxRounds && RunOnce(method); i++)
            changed = true;
        return changed;
    }
}
