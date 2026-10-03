using System.Collections.Generic;
using Cpp2IL.Core.Analysis.Pipeline;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Revisit retained semantic operations after the final construction/type-handle recoveries.
/// This runs on the method CFG before emission or diagnostic placeholders, not on warning text.
/// Only post-SSA consumers belong here: incoming SSA identities cannot be recreated by replaying
/// the early native passes after phi removal. Unproved operations retain their native evidence.
/// </summary>
internal static class LateSemanticReview
{
    private static readonly IReadOnlyList<IAnalysisPass> Passes =
    [
        DelegatePass.Of("LateReview.ResolveTypesAndFields", AnalysisPhase.PostSsa,
            m => LocalVariables.ResolveTypesAndFields(m)),
        DelegatePass.Of("LateReview.NamedWholeMemoryCopies", AnalysisPhase.PostSsa,
            m => MemoryCopyRecovery.RunFinalTypedCopies(m)),
        DelegatePass.Of("LateReview.MultiDimArrayRecovery", AnalysisPhase.PostSsa,
            m => MultiDimArrayRecovery.Run(m)),
        DelegatePass.Of("LateReview.NullableReaders", AnalysisPhase.PostSsa,
            m => NullableSemanticRecovery.Run(m)),
        DelegatePass.Of("LateReview.KeyValuePairReaders", AnalysisPhase.PostSsa,
            m => NullableSemanticRecovery.RunKeyValuePairs(m)),
    ];

    internal static void Run(MethodAnalysisContext method)
        => PassManager.Run(method, "late-semantic-review", Passes);
}
