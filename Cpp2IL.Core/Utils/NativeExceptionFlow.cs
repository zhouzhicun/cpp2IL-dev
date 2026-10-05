using System;
using System.Collections.Generic;
using System.Collections.ObjectModel;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Utils;

internal enum NativeExceptionRoute { Unknown, Caller, LandingPad }

/// <summary>An exceptional edge, separate from normal ISIL CFG edges and their SSA merges.
/// LandingPad means native dispatch, not a proven managed catch/finally. Unknown callees
/// may throw; no recursive analysis of A is required to preserve propagation through B.</summary>
internal sealed record NativeExceptionCall(ulong Address, ulong? Target, bool TailCall,
    NativeExceptionOperation? Operation, NativeExceptionRoute Route, ElfUnwindIndex.CallSite? Region)
{
    internal bool DoesNotReturn => Operation is NativeExceptionOperation.ResumeUnwind
        or NativeExceptionOperation.Terminate or NativeExceptionOperation.BeginCatchAndTerminate
        or NativeExceptionOperation.Throw or NativeExceptionOperation.Rethrow;
}

/// <summary>Immutable native exception evidence captured before instruction lifting and CFG pruning.
/// Runtime identity does not authorize deleting user code or emitting managed EH tables.</summary>
internal sealed class NativeExceptionFlow
{
    internal ElfUnwindIndex.Frame? Frame { get; }
    internal string? UnwindIssue { get; }
    internal IReadOnlyDictionary<ulong, NativeExceptionCall> Calls { get; }
    internal NativeExceptionRegionGraph? Regions { get; }
    internal bool HasLocalHandlers => Frame?.CallSites.Any(s => s.LandingPad != 0 && s.End > s.Start) == true;
    internal bool HasUnwindContinuation => Calls.Values.Any(c => c.Operation == NativeExceptionOperation.ResumeUnwind);

    private NativeExceptionFlow(ElfUnwindIndex.Frame? frame, string? issue, Dictionary<ulong, NativeExceptionCall> calls,
        NativeExceptionRegionGraph? regions)
    { Frame = frame; UnwindIssue = issue; Calls = new ReadOnlyDictionary<ulong, NativeExceptionCall>(calls); Regions = regions; }

    internal static NativeExceptionFlow Capture(MethodAnalysisContext method, List<Arm64Instruction> body,
        Arm64CallPreanalysis preanalysis)
    {
        var prober = Arm64FunctionBoundaryProber.GetOrCreate(method.AppContext);
        return Describe(method.NativeUnwindInfo, method.NativeUnwindIssue, body, preanalysis.Calls,
            target => Arm64ExceptionRuntimeProof.Find(method.AppContext, target)?.Operation,
            prober.IsNoReturnTarget, index => method.NativeUnwindInfo is { } f
                && prober.TryResolveJumpTable(body, index, f.Start, f.End, out var table) && table.HasExactBounds
                    ? table.Targets : null);
    }

    internal static NativeExceptionFlow Describe(ElfUnwindIndex.Frame? frame, string? issue,
        IReadOnlyList<Arm64Instruction> body, IReadOnlyDictionary<ulong, Arm64CallPreanalysis.CallSite> targets,
        Func<ulong, NativeExceptionOperation?> runtime, Func<ulong, bool>? noReturn = null,
        Func<int, IReadOnlyList<ulong>?>? indirectTargets = null)
    {
        var calls = new Dictionary<ulong, NativeExceptionCall>();
        var regions = frame?.CallSites.OrderBy(s => s.Start).ToArray() ?? [];
        var valid = issue == null && frame != null && frame.ExceptionDataIssue == null;
        for (var n = 0; n < regions.Length; n++)
        {
            var s = regions[n];
            if (s.Start < frame!.Start || s.End > frame.End || s.End <= s.Start
                || s.LandingPad != 0 && (s.LandingPad < frame.Start || s.LandingPad >= frame.End)
                || n > 0 && regions[n - 1].End > s.Start) valid = false;
        }
        var start = body.Count == 0 ? 0 : body[0].Address;
        var end = body.Count == 0 ? 0 : body[body.Count - 1].Address + 4;
        foreach (var insn in body)
        {
            var tail = insn.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.BR;
            if (insn.Mnemonic is not (Arm64Mnemonic.BL or Arm64Mnemonic.BLR) && !tail) continue;
            // Intraprocedural branches are never call sites. Unknown BR can be a switch,
            // so only a resolved, external destination establishes an indirect tail call.
            targets.TryGetValue(insn.Address, out var call);
            if (tail && (call == null || call.Target.Address is { } destination && destination >= start && destination < end)) continue;
            if (tail && insn.Mnemonic == Arm64Mnemonic.BR && call!.Target.Address == null && call.Target.ImportName == null
                && call.Methods.Count == 0) continue;
            var operation = Arm64ExceptionRuntimeProof.Known(call?.Target.ImportName);
            if (operation == null && call is { Methods.Count: 0, Target.Address: { } address }) operation = runtime(address);
            var route = NativeExceptionRoute.Unknown;
            ElfUnwindIndex.CallSite? region = null;
            if (valid && insn.Address >= frame!.Start && insn.Address < frame.End)
            {
                // Binary lookup keeps a method with many calls/LSDA rows O(N log R).
                var lo = 0; var hi = regions.Length;
                while (lo < hi) { var mid = lo + (hi - lo) / 2; if (regions[mid].Start <= insn.Address) lo = mid + 1; else hi = mid; }
                if (lo > 0 && insn.Address < regions[lo - 1].End) region = regions[lo - 1];
                if (region != null) route = region.LandingPad == 0 ? NativeExceptionRoute.Caller : NativeExceptionRoute.LandingPad;
                else if (frame.Lsda == 0) route = NativeExceptionRoute.Caller;
                // A gap in a nonempty LSDA is not proof of ordinary propagation (e.g. noexcept).
            }
            calls[insn.Address] = new(insn.Address, call?.Target.Address, tail, operation, route, region);
        }
        var graph = frame?.CallSites.Any(s => s.LandingPad != 0) == true
            ? NativeExceptionRegionGraph.Describe(frame, issue, body, calls, noReturn, indirectTargets: indirectTargets) : null;
        return new(frame, issue, calls, graph);
    }
}
