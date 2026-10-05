using System;
using System.Collections.Generic;
using System.Linq;
using Disarm;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// Conservative, bounded control-flow proof. Missing evidence is not a license to remove fall-through.
/// Calls may return unless their callee is independently proved terminal; tail calls need the same proof.
/// This reader deliberately does not use the boundary prober's learned noreturn set (circular evidence).
/// </summary>
internal sealed class Arm64NoReturnProof(
    Func<ulong, Arm64Instruction?> read,
    Func<ulong, ulong?> endOfFunction,
    Func<ulong, bool> hasTerminalContract,
    int instructionBudget = 8192,
    Func<ulong, IReadOnlyList<ElfUnwindIndex.CallSite>?>? exceptionRegions = null)
{
    private readonly HashSet<ulong> _proved = [];
    // Every member completed its own normal and exceptional exit proof. Expose
    // a snapshot so callers can retain proved helper dependencies as well as
    // the original candidate, without treating visited functions as terminal.
    internal IReadOnlyCollection<ulong> ProvenEntries => _proved.ToArray();
    private sealed class Node
    {
        internal readonly List<ulong> Successors = [];
        internal ulong? Callee;
        internal bool IsCall;
        internal bool Unknown;
        internal ulong? ExceptionalSuccessor;
    }

    internal bool Proves(ulong entry)
    {
        var remaining = instructionBudget;
        return VisitFunction(entry, new HashSet<ulong>(), ref remaining);
    }

    // A short complete FDE is only a candidate, never terminal evidence by itself.
    // This also finds native wrappers absent from managed-method inventories.
    internal IEnumerable<ulong> ProveSmallWrappers(IEnumerable<ElfUnwindIndex.Frame> frames)
    {
        var visited = new HashSet<ulong>();
        foreach (var frame in frames)
        {
            if (frame.Start == 0 || (frame.Start & 3) != 0 || (frame.End & 3) != 0
                || frame.End <= frame.Start || frame.End - frame.Start > 12
                || frame.ExceptionDataIssue != null || frame.ActionDataIssue != null
                || !visited.Add(frame.Start) || endOfFunction(frame.Start) != frame.End) continue;
            var last = read(frame.End - 4);
            if (last is not { } instruction || instruction.Mnemonic != Arm64Mnemonic.BL
                && !(instruction.Mnemonic == Arm64Mnemonic.B
                    && instruction.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL)) continue;
            if (Proves(frame.Start)) yield return frame.Start;
        }
    }

    private bool VisitFunction(ulong entry, HashSet<ulong> active, ref int remaining)
    {
        if (_proved.Contains(entry) || hasTerminalContract(entry)) return true;
        if (active.Count >= 16 || !active.Add(entry)) return false;
        try
        {
            var end = endOfFunction(entry);
            if (end == null || end <= entry || (entry & 3) != 0) return false;
            var regions = exceptionRegions == null ? Array.Empty<ElfUnwindIndex.CallSite>() : exceptionRegions(entry)?.OrderBy(r => r.Start).ToArray();
            if (regions == null) return false; // unreadable EH evidence is not an empty table
            for (var n = 0; n < regions.Length; n++)
            {
                var r = regions[n];
                if (r.Start < entry || r.End > end || r.End <= r.Start || (r.Start & 3) != 0 || (r.End & 3) != 0
                    || r.LandingPad != 0 && (r.LandingPad < entry || r.LandingPad >= end || (r.LandingPad & 3) != 0)
                    || n > 0 && regions[n - 1].End > r.Start) return false;
            }
            var pending = new Stack<ulong>();
            var nodes = new Dictionary<ulong, Node>();
            pending.Push(entry);
            while (pending.TryPop(out var address))
            {
                if (nodes.ContainsKey(address)) continue;
                var node = new Node();
                nodes.Add(address, node);
                if (address < entry || address >= end || (address & 3) != 0 || --remaining < 0
                    || read(address) is not { } instruction)
                {
                    node.Unknown = true;
                    continue;
                }
                void Edge(ulong target) { node.Successors.Add(target); pending.Push(target); }
                void ExceptionEdge()
                {
                    var lo = 0; var hi = regions.Length;
                    while (lo < hi) { var mid = lo + (hi - lo) / 2; if (regions[mid].Start <= address) lo = mid + 1; else hi = mid; }
                    if (lo > 0 && address < regions[lo - 1].End && regions[lo - 1].LandingPad is var pad && pad != 0)
                    { node.ExceptionalSuccessor = pad; pending.Push(pad); }
                }
                switch (instruction.Mnemonic)
                {
                    case Arm64Mnemonic.RET:
                    case Arm64Mnemonic.RETAA:
                    case Arm64Mnemonic.RETAB:
                    case Arm64Mnemonic.ERET:
                    case Arm64Mnemonic.ERETAA:
                    case Arm64Mnemonic.ERETAB:
                    case Arm64Mnemonic.BR:
                    case Arm64Mnemonic.BRAA:
                    case Arm64Mnemonic.BRAAZ:
                    case Arm64Mnemonic.BRAB:
                    case Arm64Mnemonic.BRABZ:
                    case Arm64Mnemonic.INVALID:
                    case Arm64Mnemonic.UNIMPLEMENTED:
                    case Arm64Mnemonic.UDF:
                    case Arm64Mnemonic.BRK:
                    case Arm64Mnemonic.HLT:
                        node.Unknown = true;
                        break;
                    case Arm64Mnemonic.BL:
                        node.Callee = instruction.BranchTarget;
                        node.IsCall = true;
                        ExceptionEdge();
                        Edge(address + 4);
                        break;
                    case Arm64Mnemonic.BLR:
                    case Arm64Mnemonic.BLRAA:
                    case Arm64Mnemonic.BLRAAZ:
                    case Arm64Mnemonic.BLRAB:
                    case Arm64Mnemonic.BLRABZ:
                        node.IsCall = true;
                        ExceptionEdge();
                        Edge(address + 4);
                        break;
                    case Arm64Mnemonic.B:
                    case Arm64Mnemonic.BC:
                    {
                        var target = instruction.Mnemonic == Arm64Mnemonic.B
                            ? instruction.BranchTarget : instruction.Op0PcRelImm;
                        if (target >= entry && target < end) Edge(target);
                        else { node.Callee = target; ExceptionEdge(); }
                        if (instruction.Mnemonic != Arm64Mnemonic.B ||
                            instruction.MnemonicConditionCode is not (Arm64ConditionCode.NONE or Arm64ConditionCode.AL))
                            Edge(address + 4);
                        break;
                    }
                    case Arm64Mnemonic.CBZ:
                    case Arm64Mnemonic.CBNZ:
                        Edge(unchecked((ulong)((long)address + instruction.Op1Imm)));
                        Edge(address + 4);
                        break;
                    case Arm64Mnemonic.TBZ:
                    case Arm64Mnemonic.TBNZ:
                        Edge(unchecked((ulong)((long)address + instruction.Op2Imm)));
                        Edge(address + 4);
                        break;
                    default:
                        Edge(address + 4);
                        break;
                }
            }
            // Work backwards from terminal evidence. Inspecting every allocator/lock callee first can exhaust
            // the budget before reaching the actual throw at the end of a wrapper. A terminal continuation
            // already proves that its preceding ordinary call cannot introduce a normal return from this frame.
            var terminal = new HashSet<ulong>();
            var attempted = new HashSet<ulong>();
            var ordered = nodes.Reverse().ToArray();
            bool changed;
            do
            {
                changed = false;
                foreach (var (address, node) in ordered)
                {
                    if (node.Unknown || terminal.Contains(address)
                        || node.ExceptionalSuccessor is { } handler && !terminal.Contains(handler)) continue;
                    var continuation = node.Successors.Count > 0 && node.Successors.All(terminal.Contains);
                    var proven = continuation && (node.Callee == null || node.IsCall);
                    if (!proven && node.Callee is { } callee)
                    {
                        // Cache only independent positive proofs. A failed recursive query is not proof.
                        var calleeTerminal = _proved.Contains(callee) || hasTerminalContract(callee);
                        if (!calleeTerminal && attempted.Add(address))
                            calleeTerminal = VisitFunction(callee, active, ref remaining);
                        proven = calleeTerminal && (node.IsCall || node.Successors.Count == 0 || continuation);
                    }
                    if (proven) { terminal.Add(address); changed = true; }
                }
            } while (changed && !terminal.Contains(entry));
            // Cycles without terminal evidence never enter this least fixed point.
            if (terminal.Contains(entry)) _proved.Add(entry);
            return terminal.Contains(entry);
        }
        finally { active.Remove(entry); }
    }
}
