using System.Collections.Generic;
using AsmResolver.DotNet;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

/// <summary>Single emission boundary for native exception evidence. Runtime markers alone
/// never create a managed handler, and partial recovery never discharges the native contract.</summary>
internal static class NativeExceptionRecovery
{
    internal static string? Apply(MethodAnalysisContext method, MethodDefinition definition,
        Dictionary<Instruction, List<CilInstruction>> instructionMap, bool typedCatchEmitted = false)
    {
        var issue = NativeExceptionDiagnostics.Describe(method);
        // This emission completed ManagedCatchRecovery's whole native typed-catch
        // contract and CilRegionCatch's region/stack proof. A stale plan or a partial
        // native-handler discovery is insufficient; only the successful emitter sets it.
        if (typedCatchEmitted)
        {
            if (issue != null) method.AnalysisWarnings.Remove(issue);
            return null;
        }
        if (issue != null && (Arm64RegionFieldFinally.Apply(method, definition, instructionMap)
            || Arm64StackCleanupFinally.Apply(method, definition, instructionMap)))
        {
            method.AnalysisWarnings.Remove(issue);
            return null;
        }
        // No native handler evidence: ordinary calls retain CLR exception propagation.
        // Unknown evidence also retains the calls; it does not justify synthesizing a catch.
        Arm64FieldFinally.Apply(method, definition, instructionMap);
        if(Arm64MonitorFinally.Apply(method, definition, instructionMap))
        {
            if(issue!=null)method.AnalysisWarnings.Remove(issue);
            return null;
        }
        if (!Arm64CallCatchReturn.Apply(method, definition, instructionMap))
        {
            // A whole native exception CFG consisting solely of proven empty cleanup
            // and exception-preserving ABI bookkeeping has no managed handler effect.
            // Never infer this from Dispose's name, from an old cached proof, or from
            // a partial recovery of a nonempty finally.
            if (issue == null || definition.CilMethodBody?.ExceptionHandlers.Count != 0
                || Arm64TransparentFinally.Find(method) is not { } transparent) return issue;
            method.PutExtraData("NativeTransparentFinallyProof", transparent);
        }
        // All native clauses are either emitted or proven observationally empty.
        // Use this emission's proof, never one left over from a prior generation.
        if (issue != null) method.AnalysisWarnings.Remove(issue);
        return null;
    }
}
