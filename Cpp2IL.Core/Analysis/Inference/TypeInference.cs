using System.Collections.Generic;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>
/// The type inference driver: builds the shared facts once, then applies every inferrer to every instruction, in
/// declared order, and repeats while anything changes. Convergence must be observed; overlapping producer and
/// consumer rules can otherwise oscillate or report a change without changing the semantic type.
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

    private static readonly int MaxRounds = IterationDiagnostics.Limit("CPP2IL_TYPE_INFERENCE_ROUNDS", 16);

    public static bool RunOnce(MethodAnalysisContext method)
    {
        // A narrowed frame read must select its metadata leaf before the transfer
        // inferrer can spread the enclosing aggregate through copies and phi inputs.
        static bool Observe(bool changed, string rule) { if (changed) IterationDiagnostics.Changed(rule); return changed; }
        var changed = Observe(FrameScalarLoadRecovery.Run(method), "FrameScalarLoadRecovery");
        changed |= Observe(NativeIntegerLoadRecovery.Run(method), "NativeIntegerLoadRecovery");
        changed |= Observe(ConstantPhiIntegerRecovery.Run(method), "ConstantPhiIntegerRecovery");
        var context = InferenceContext.Build(method);
        LocalVariables.DereferencedLocals = context.Dereferenced;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            foreach (var inferrer in Inferrers)
            {
                var before = LocalVariables.TracingTypeChanges(method) ? instruction.ToString() : null;
                var inferred = inferrer.Infer(instruction, context);
                changed |= inferred;
                if (inferred) IterationDiagnostics.Changed(inferrer.Name);
                if (inferred && before != null) LocalVariables.TraceTypeChange(method, inferrer.Name, before, instruction);
            }
        changed |= Observe(NativeFloatBitRecovery.Run(method), "NativeFloatBitRecovery");
        changed |= Observe(NativeWordResultTyping.Run(method), "NativeWordResultTyping");
        return changed;
    }

    public static bool Run(MethodAnalysisContext method)
    {
        var changed = false;
        using var iterations = new IterationDiagnostics(method, "type-inference", MaxRounds);
        var again = true;
        for (var i = 0; i < MaxRounds && again; i++)
        {
            iterations.BeginRound();
            again = RunOnce(method);
            changed |= again;
            iterations.EndRound(again);
        }
        if (again) iterations.AtExistingCap();
        return changed;
    }
}
