using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Pipeline;

/// <summary>
/// Runs a phase's passes to a fixed point: a round runs every pass whose inputs changed, and rounds repeat until one
/// of them changes nothing. Change is detected by the model's mutation counter and a structural checksum of the
/// graph, so a pass need not report it. Bounded by <see cref="MaxRounds"/>; at the bound the passes still changing
/// are logged (source "Pass") as non-converging or non-idempotent.
/// </summary>
public static class PassManager
{
    /// <summary>CPP2IL_PASS_ROUNDS; 1 reproduces the single-pass pipeline for A/B comparison.</summary>
    public static readonly int MaxRounds = int.TryParse(Environment.GetEnvironmentVariable("CPP2IL_PASS_ROUNDS"), out var rounds) && rounds > 0 ? rounds : 6;

    private static readonly bool AssertMonotonic = Environment.GetEnvironmentVariable("CPP2IL_PASS_ASSERT") == "1";
    private static readonly bool Stats = Environment.GetEnvironmentVariable("CPP2IL_PASS_STATS") == "1";
    /// <summary>CPP2IL_PASS_DEBUG=&lt;name substring&gt;: for matching passes, log what they rewrote (first differing instructions).</summary>
    private static readonly string? DebugPass = Environment.GetEnvironmentVariable("CPP2IL_PASS_DEBUG");

    public static void Run(MethodAnalysisContext method, string phase, IReadOnlyList<IAnalysisPass> passes)
    {
        using var iterations = new IterationDiagnostics(method, "pipeline:" + phase, MaxRounds);
        var dirty = AnalysisFacts.All;
        var changedThisRound = new List<string>();
        var round = 0;
        long? checksum = null;

        for (; round < MaxRounds; round++)
        {
            iterations.BeginRound();
            var written = AnalysisFacts.None;
            changedThisRound.Clear();

            foreach (var pass in passes)
            {
                if ((pass.Reads & dirty) == 0)
                    continue;

                var typesBefore = AssertMonotonic ? SnapshotTypes(method) : null;
                var textBefore = DebugPass != null && round > 0 && pass.Name.Contains(DebugPass) ? SnapshotText(method) : null;
                var mutationsBefore = AnalysisMutation.Count;
                // An unchanged pass leaves an exact checksum for its successor. Reuse
                // that observation instead of scanning the same graph twice per pass.
                // Any reported/mutated pass invalidates it, including mutations not
                // represented in this structural checksum (types and operand identity).
                var checksumBefore = checksum ?? Checksum(method);

                if (textBefore != null)
                    AnalysisMutation.Capture = [];
                method.InstructionEvidence?.BeginStage(method.ControlFlowGraph!, phase + ":" + pass.Name);
                bool reported;
                var previousStage = IterationDiagnostics.Stage;
                IterationDiagnostics.Stage = phase + ":" + pass.Name;
                try { reported = pass.Run(method); }
                finally { IterationDiagnostics.Stage = previousStage; method.InstructionEvidence?.EndStage(); }
                var captured = AnalysisMutation.Capture;
                AnalysisMutation.Capture = null;
                LocalVariables.Watch(method, pass.Name);

                var changed = reported || mutationsBefore != AnalysisMutation.Count;
                checksum = changed ? null : Checksum(method);
                changed |= checksum.HasValue && checksumBefore != checksum.Value;
                if (textBefore != null && changed)
                {
                    ReportDifferences(method, pass, round, textBefore, reported, mutationsBefore != AnalysisMutation.Count, checksumBefore != Checksum(method));
                    foreach (var site in captured ?? [])
                        Logger.VerboseNewline($"pass debug mutation site: {site}", "Pass");
                }
                if (typesBefore != null)
                    CheckMonotonic(method, pass, typesBefore);

                if (changed)
                {
                    written |= pass.Writes;
                    changedThisRound.Add(pass.Name);
                    iterations.Rule(true, pass.Name);
                }
            }

            iterations.EndRound(written != AnalysisFacts.None);
            if (written == AnalysisFacts.None)
                break;
            dirty = written;
        }

        if (round >= MaxRounds) iterations.AtExistingCap();

        if (Stats)
            Logger.VerboseNewline($"pass stats {method.FullName} [{phase}]: rounds={Math.Min(round + 1, MaxRounds)}{(round >= MaxRounds ? " (cap) still changing: " + string.Join(", ", changedThisRound) : "")}", "Pass");
    }

    private static List<string> SnapshotText(MethodAnalysisContext method)
        => method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToList();

    private static void ReportDifferences(MethodAnalysisContext method, IAnalysisPass pass, int round, List<string> before, bool reported, bool mutated, bool restructured)
    {
        var after = SnapshotText(method);
        var shown = 0;
        var common = Math.Min(before.Count, after.Count);
        for (var i = 0; i < common && shown < 3; i++)
            if (before[i] != after[i])
            {
                Logger.VerboseNewline($"pass debug {method.DeclaringType?.Name}::{method.Name} {pass.Name} round {round}: '{before[i]}' -> '{after[i]}'", "Pass");
                shown++;
            }
        if (shown == 0)
            Logger.VerboseNewline($"pass debug {method.DeclaringType?.Name}::{method.Name} {pass.Name} round {round}: no textual change (reported={reported} mutated={mutated} restructured={restructured} count {before.Count}->{after.Count})", "Pass");
    }

    // blocks, edges, instruction count, opcodes and operand counts: what a pass changes when it does not touch the
    // mutation counter (direct list edits on Block.Instructions)
    private static long Checksum(MethodAnalysisContext method)
    {
        unchecked
        {
            var h = 1469598103934665603L;
            foreach (var block in method.ControlFlowGraph!.Blocks)
            {
                h = (h ^ block.ID) * 1099511628211L;
                h = (h ^ block.Instructions.Count) * 1099511628211L;
                h = (h ^ block.Successors.Count) * 1099511628211L;
                foreach (var instruction in block.Instructions)
                {
                    h = (h ^ (int)instruction.OpCode) * 1099511628211L;
                    h = (h ^ instruction.Operands.Count) * 1099511628211L;
                }
            }
            return h;
        }
    }

    private static Dictionary<LocalVariable, TypeAnalysisContext?> SnapshotTypes(MethodAnalysisContext method)
    {
        var snapshot = new Dictionary<LocalVariable, TypeAnalysisContext?>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            foreach (var operand in instruction.Operands)
            {
                var local = operand switch
                {
                    LocalVariable direct => direct,
                    MemoryOperand { Base: LocalVariable memoryBase } => memoryBase,
                    FieldReference { Local: { } fieldLocal } => fieldLocal,
                    AddressOf { Target: LocalVariable addressed } => addressed,
                    _ => null,
                };
                if (local != null)
                    snapshot.TryAdd(local, local.Type);
            }
        return snapshot;
    }

    // a type may only get more precise: null -> T, object -> class, interface -> class. Anything else is a pass
    // undoing another's work, which stops the fixed point from being one.
    private static void CheckMonotonic(MethodAnalysisContext method, IAnalysisPass pass, Dictionary<LocalVariable, TypeAnalysisContext?> before)
    {
        foreach (var (local, was) in before)
        {
            var now = local.Type;
            if (ReferenceEquals(was, now) || was == null)
                continue;

            var widened = now == null
                || (now.FullName == "System.Object" && was.FullName != "System.Object")
                || (now.IsInterface && !was.IsInterface && !was.IsValueType && was.FullName != "System.Object");
            if (widened)
                Logger.VerboseNewline($"monotonic violation in {method.FullName} after {pass.Name}: {local.Name} @ {local.Register} {was.FullName} -> {now?.FullName ?? "null"}", "Pass");
        }
    }
}
