using System;
using System.Collections.Generic;
using System.Collections.ObjectModel;
using System.Linq;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

internal sealed record NativeExceptionEntry(int Id, ulong LandingPad,
    IReadOnlyList<ElfUnwindIndex.CallSite> Regions);
internal sealed record NativeExceptionNode(ulong Address, IReadOnlyList<ulong> Successors,
    ulong? ExceptionalSuccessor, bool MayReachNormally, IReadOnlyList<int> PossibleExceptionOrigins);

/// <summary>
/// Immutable control-flow evidence, separate from the mutable ISIL projection. Roots
/// are native landing pads, not managed handler kinds. Reachability is structural:
/// shared dispatcher blocks are deliberately retained on every possible path until
/// a later exception-state proof resolves the selector/pending-exception branches.
/// </summary>
internal sealed class NativeExceptionRegionGraph
{
    public IReadOnlyList<NativeExceptionEntry> Entries { get; }
    public IReadOnlyDictionary<ulong, NativeExceptionNode> Nodes { get; }
    public IReadOnlyList<string> Issues { get; }
    public bool IsComplete => Issues.Count == 0;
    public string? ActionIssue { get; }
    public int WorkItems { get; }
    public IReadOnlyList<ElfUnwindIndex.CallSite> PossibleNormalRegions { get; }

    private NativeExceptionRegionGraph(NativeExceptionEntry[] entries, Dictionary<ulong, NativeExceptionNode> nodes,
        IEnumerable<string> issues, string? actionIssue, int work, ElfUnwindIndex.CallSite[]? normalRegions = null)
    {
        Entries = Array.AsReadOnly(entries); Nodes = new ReadOnlyDictionary<ulong, NativeExceptionNode>(nodes);
        Issues = Array.AsReadOnly(issues.Distinct().ToArray()); ActionIssue = actionIssue; WorkItems = work;
        PossibleNormalRegions = Array.AsReadOnly(normalRegions ?? []);
    }

    // A row can protect both normal and exceptional execution. Never partition it
    // using Start/End relative to the first landing pad's physical address.
    internal static NativeExceptionRegionGraph Describe(ElfUnwindIndex.Frame? frame, string? unwindIssue,
        IReadOnlyList<Arm64Instruction> code, IReadOnlyDictionary<ulong, NativeExceptionCall> calls,
        Func<ulong, bool>? noReturn = null, int workBudget = 2_000_000,
        Func<int, IReadOnlyList<ulong>?>? indirectTargets = null)
    {
        var issues = new List<string>();
        NativeExceptionRegionGraph Invalid(string message) => new([], new(), [message], frame?.ActionDataIssue, 0);
        if (unwindIssue != null) return Invalid(unwindIssue);
        if (frame == null) return Invalid("No verified FDE");
        if (frame.ExceptionDataIssue != null) return Invalid(frame.ExceptionDataIssue);
        if (code.Count == 0 || code.Count > 65536 || (frame.Start & 3) != 0 || frame.End <= frame.Start
            || (ulong)code.Count * 4 != frame.End - frame.Start
            || code.Where((i, n) => i.Address != frame.Start + (ulong)n * 4).Any()) return Invalid("Incomplete native instruction range");
        var sites = frame.CallSites.OrderBy(r => r.Start).ToArray();
        bool InRange(ulong at) => at >= frame.Start && at < frame.End && (at - frame.Start) % 4 == 0;
        for (var n = 0; n < sites.Length; n++)
        {
            var r = sites[n];
            if (!InRange(r.Start) || r.End <= r.Start || r.End > frame.End || (r.End-frame.Start)%4 != 0
                || r.LandingPad != 0 && !InRange(r.LandingPad)
                || n > 0 && sites[n-1].End > r.Start) return Invalid("Invalid or overlapping LSDA call-site ranges");
        }
        var entries = sites.Where(r => r.LandingPad != 0).GroupBy(r => r.LandingPad).OrderBy(g => g.Key)
            .Select((g, n) => new NativeExceptionEntry(n, g.Key, Array.AsReadOnly(g.ToArray()))).ToArray();
        if (entries.Length > 512 || (long)entries.Length * code.Count > 8_000_000) return Invalid("Exception entry/state size budget exceeded");
        var successors = new List<int>[code.Count]; var exceptional = new int?[code.Count];
        var protectedRows = Enumerable.Repeat(-1, code.Count).ToArray();
        var unsupported = new Dictionary<int, string>();
        int Index(ulong at) => (int)((at - frame.Start) / 4);
        var regionIndex = 0;
        for (var n = 0; n < code.Count; n++)
        {
            var i = code[n]; successors[n] = new(); calls.TryGetValue(i.Address, out var call);
            void Edge(ulong target)
            {
                if (InRange(target)) successors[n].Add(Index(target));
                else if (target >= frame.Start && target < frame.End) unsupported[n] = "Unaligned branch target";
                // External direct branches are exits; their callee semantics remain
                // an obligation of the later semantic proof, not this topology.
            }
            var mnemonic = i.Mnemonic.ToString();
            var isCall = i.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR || mnemonic.StartsWith("BLRA", StringComparison.Ordinal);
            while (regionIndex < sites.Length && sites[regionIndex].End <= i.Address) regionIndex++;
            if (isCall || call?.TailCall == true)
            {
                if (regionIndex < sites.Length && sites[regionIndex].Start <= i.Address && sites[regionIndex].LandingPad != 0)
                { exceptional[n] = Index(sites[regionIndex].LandingPad); protectedRows[n] = regionIndex; }
            }
            if (i.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.RETAA or Arm64Mnemonic.RETAB) continue;
            if (isCall && (call?.DoesNotReturn == true || call?.Target is { } target && noReturn?.Invoke(target) == true)) continue;
            if (i.Mnemonic == Arm64Mnemonic.B)
            {
                Edge(i.BranchTarget);
                if (i.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL) continue;
            }
            else if (i.Mnemonic == Arm64Mnemonic.BC) Edge(i.Op0PcRelImm);
            else if (i.Mnemonic is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ) Edge(unchecked((ulong)((long)i.Address + i.Op1Imm)));
            else if (i.Mnemonic is Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ) Edge(unchecked((ulong)((long)i.Address + i.Op2Imm)));
            else if (i.Mnemonic == Arm64Mnemonic.BR || mnemonic.StartsWith("BRA", StringComparison.Ordinal))
            {
                if (call?.Target is { } destination) Edge(destination);
                else if (call?.TailCall != true)
                {
                    var targets = indirectTargets?.Invoke(n);
                    if (targets is { Count: > 0 } && targets.All(InRange))
                        foreach (var branch in targets) Edge(branch);
                    else unsupported[n] = targets == null ? "Unresolved indirect branch" : "Invalid proven jump-table targets";
                }
                continue;
            }
            else if (mnemonic is "BRK" or "HLT" or "UDF" or "SVC" or "HVC" or "SMC" or "ERET" or "ERETAA" or "ERETAB" or "DRPS" or "INVALID")
            { unsupported[n] = "Unproved exceptional/system exit"; continue; }
            if (n + 1 < code.Count) successors[n].Add(n + 1);
            else unsupported[n] = "Fallthrough leaves FDE";
        }

        var normal = new bool[code.Count]; var normalQueue = new Queue<int>(); normalQueue.Enqueue(0);
        while (normalQueue.TryDequeue(out var at))
        {
            if (normal[at]) continue;
            normal[at] = true;
            foreach (var next in successors[at]) normalQueue.Enqueue(next);
        }
        // Multi-source bitsets propagate handler origins along normal AND exception
        // edges. This records secondary unwind and shared blocks without recursively
        // rewalking the complete function for every LSDA row.
        var words = (entries.Length + 63) / 64;
        var masks = Enumerable.Range(0, code.Count).Select(_ => new ulong[words]).ToArray();
        var pending = new Queue<int>(); var queued = new bool[code.Count];
        foreach (var e in entries)
        {
            var at = Index(e.LandingPad); masks[at][e.Id / 64] |= 1UL << (e.Id % 64);
            if (!queued[at]) { pending.Enqueue(at); queued[at] = true; }
        }
        var work = 0;
        while (pending.TryDequeue(out var at))
        {
            queued[at] = false;
            if (++work > workBudget) { issues.Add("Exception reachability work budget exceeded"); break; }
            void Merge(int next)
            {
                var changed = false;
                for (var w = 0; w < words; w++)
                { var combined = masks[next][w] | masks[at][w]; changed |= combined != masks[next][w]; masks[next][w] = combined; }
                if (changed && !queued[next]) { pending.Enqueue(next); queued[next] = true; }
            }
            foreach (var next in successors[at]) Merge(next);
            if (exceptional[at] is { } handler) Merge(handler);
        }
        var nodes = new Dictionary<ulong, NativeExceptionNode>();
        for (var n = 0; n < code.Count; n++)
        {
            var owners = entries.Where(e => (masks[n][e.Id / 64] & (1UL << (e.Id % 64))) != 0).Select(e => e.Id).ToArray();
            if ((normal[n] || owners.Length != 0) && unsupported.TryGetValue(n, out var problem))
                issues.Add($"0x{code[n].Address:X}: {problem}");
            nodes.Add(code[n].Address, new(code[n].Address, Array.AsReadOnly(successors[n].Distinct().Select(i => code[i].Address).ToArray()),
                exceptional[n] is { } pad ? code[pad].Address : null, normal[n], Array.AsReadOnly(owners)));
        }
        var normalRows = Enumerable.Range(0, code.Count).Where(n => normal[n] && protectedRows[n] >= 0)
            .Select(n => protectedRows[n]).Distinct().Order().Select(n => sites[n]).ToArray();
        return new(entries, nodes, issues, frame.ActionDataIssue, work, normalRows);
    }
}
