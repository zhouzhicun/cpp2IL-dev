using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// Determines where an ARM64 function actually ends, and understands the two code-layout artefacts that make the
/// naive answer ("up to the next function the metadata knows about") wrong.
///
/// <para><b>Unwind evidence.</b> An exact entry in a validated ELF FDE supplies the range, including unwind-only
/// landing pads described by LSDA. Interior entries, overlapping FDEs and metadata conflicts fall back to the
/// stages below with a diagnostic. FDE starts are not added to the function inventory.</para>
///
/// <para><b>Stage 1 - metadata.</b> Every function start named by the metadata (method definitions, concrete generic
/// instantiations, custom attribute generators) is sorted, and the gap up to the next start is the candidate range.</para>
///
/// <para><b>Stage 2 - reachability.</b> The candidate range is disassembled and walked from its entry, following
/// direct branches, resolved jump tables and fall-through. The function ends after the highest reachable
/// instruction. Anything after that (compiler-outlined helpers, erratum patch islands, alignment padding, leaf
/// functions the metadata never named) is left out even when it has no recognisable prologue.</para>
///
/// <para><b>Stage 3 - prologue fallback.</b> When the walk hits an indirect jump it cannot resolve, reachability is
/// incomplete, so the range is instead cut at the first interior prologue that cannot be part of this function: a
/// callee-saved register spill directly after a terminator that is not the target of a conditional branch from
/// earlier code (shrink-wrapped prologues are).</para>
///
/// <para>Two layout artefacts are recognised along the way and exposed for the instruction lifter:</para>
/// <list type="bullet">
/// <item><b>Erratum 843419 patch islands.</b> LLD's Cortex-A53 fix replaces a load near a 4 KiB page boundary with
/// <c>b island</c>, where the island holds the displaced instruction and a <c>b</c> back to the next instruction.
/// The island sits after some other function, so the site looks like a tail call and the island looks like part of
/// its host. <see cref="TryResolveBranchIsland"/> identifies these.</item>
/// <item><b>Compact jump tables.</b> <c>adr base; ldrb idx,[table,i]; add base,base,idx,lsl #2; br base</c>.
/// <see cref="TryResolveJumpTable"/> reads the table so the case blocks stay reachable.</item>
/// </list>
///
/// <para>Calls to functions that never return (IL2CPP's throw helpers) are learned from the binary itself: a target
/// that several metadata-named ranges end with a call to is only a candidate. A separate bounded CFG proof must
/// establish terminal behaviour before any fall-through is removed.</para>
/// </summary>
public sealed class Arm64FunctionBoundaryProber
{
    private const string ExtraDataKey = "Arm64FunctionBoundaryProber";

    /// <summary>
    /// Set the environment variable CPP2IL_ARM64_LEGACY_BOUNDARIES=1 to fall back to "up to the next known
    /// function" ranges, e.g. for A/B comparisons.
    /// </summary>
    public static readonly bool LegacyMode = Environment.GetEnvironmentVariable("CPP2IL_ARM64_LEGACY_BOUNDARIES") == "1";

    /// <summary>
    /// Upper bound on how far past a start address we're prepared to disassemble when the metadata gives us no
    /// next-function hint (the last known function before the runtime, for example).
    /// </summary>
    public const int MaxProbeBytes = 256 * 1024;

    /// <summary>Trailing call sites required to nominate a target for independent noreturn validation.</summary>
    public const int NoReturnMinimumSites = 3;

    /// <summary>Longest patch island we accept: displaced instructions followed by the branch back.</summary>
    private const int MaxIslandInstructions = 4;

    private const int MaxJumpTableEntries = 4096;

    public readonly record struct Boundary(ulong Start, ulong End, ulong NextKnownStart, ulong InteriorFunctionStart, BoundaryCutReason Reason)
    {
        public int Length => (int)(End - Start);
        public ElfUnwindIndex.Frame? Unwind { get; init; }
        public string? UnwindIssue { get; init; }
    }

    public enum BoundaryCutReason
    {
        /// <summary>The range ran up to the next known function start with no reason to stop earlier.</summary>
        NextKnownFunction,

        /// <summary>The function ends after the highest instruction reachable from its entry.</summary>
        Reachability,

        /// <summary>A prologue that can only start a function (callee-saved register spill onto the stack) was found inside the range.</summary>
        InteriorStrongPrologue,

        /// <summary>A weaker prologue signature (stack frame allocation, pointer-auth or BTI landing pad) directly after a terminator.</summary>
        InteriorWeakPrologue,

        /// <summary>Undecodable bytes (padding or data) were reached after the last terminator.</summary>
        UndecodableAfterTerminator,

        /// <summary>An indirect jump could not be resolved and no interior prologue was found; the range runs to the next known function.</summary>
        IndirectJumpUnresolved,

        /// <summary>No next-function hint and the probe limit was reached; the range ends at the last terminator before the limit.</summary>
        ProbeLimit,

        /// <summary>The start address could not be mapped into the binary.</summary>
        Unmappable,

        /// <summary>Exact entry anchored in a validated, unambiguous ELF FDE; includes unwind-only code.</summary>
        UnwindCoverage,
    }

    public readonly record struct JumpTable(Arm64Register IndexRegister, IReadOnlyList<ulong> Targets, ulong TableAddress, int EntrySize)
    {
        /// <summary>The add that formed the branch address and the load of the table entry: dead once the cases are explicit.</summary>
        public ulong AddAddress { get; init; }
        public ulong EntryLoadAddress { get; init; }
        /// <summary>A dominating unsigned range guard and local address definitions prove the complete table.</summary>
        public bool HasExactBounds { get; init; }
    }

    private static readonly Disassembler.Options DisassemblerOptions = new(true, true, false);

    private readonly ApplicationAnalysisContext _appContext;
    private readonly ConcurrentDictionary<ulong, Boundary> _cache = new();
    private readonly ConcurrentDictionary<ulong, byte> _discoveredStarts = new();
    private readonly object _discoveredLock = new();
    private ulong[] _discoveredSorted = [];
    private readonly HashSet<ulong> _noReturnTargets;
    private readonly ConcurrentDictionary<ulong, Arm64Instruction[]?> _islandCache = new();

    private Arm64FunctionBoundaryProber(ApplicationAnalysisContext appContext)
    {
        _appContext = appContext;
        _noReturnTargets = LearnNoReturnTargets();
    }

    public static Arm64FunctionBoundaryProber GetOrCreate(ApplicationAnalysisContext appContext)
    {
        if (appContext.GetExtraData<Arm64FunctionBoundaryProber>(ExtraDataKey) is { } existing)
            return existing;

        lock (appContext)
        {
            if (appContext.GetExtraData<Arm64FunctionBoundaryProber>(ExtraDataKey) is { } raced)
                return raced;

            var created = new Arm64FunctionBoundaryProber(appContext);
            appContext.PutExtraData(ExtraDataKey, created);
            return created;
        }
    }

    /// <summary>Function starts found inside metadata-defined ranges by prologue detection, i.e. functions the metadata never named.</summary>
    public IReadOnlyCollection<ulong> DiscoveredFunctionStarts => _discoveredStarts.Keys.ToList();

    /// <summary>Call targets learned to never return (IL2CPP throw helpers and the like).</summary>
    public IReadOnlyCollection<ulong> NoReturnTargets => _noReturnTargets;

    public bool IsNoReturnTarget(ulong address) => _noReturnTargets.Contains(address);

    public int ProbedCount => _cache.Count;

    /// <summary>Exclusive end address of the function at <paramref name="start"/>, or <paramref name="start"/> itself if the address cannot be mapped.</summary>
    public ulong GetFunctionEndAddress(ulong start) => Probe(start).End;

    public Boundary Probe(ulong start)
    {
        if (_cache.TryGetValue(start, out var cached))
            return cached;

        Boundary boundary;
        string? unwindIssue = null;
        var nextKnown = NextKnownStartAfter(start);
        var unwind = !LegacyMode && Environment.GetEnvironmentVariable("CPP2IL_ARM64_UNWIND") != "0"
            ? ElfUnwindIndex.GetOrCreate(_appContext).Select(start, nextKnown, out unwindIssue) : null;
        if (unwind != null && unwind.End - start <= MaxProbeBytes
            && _appContext.Binary.TryMapVirtualAddressToRaw(start, out var rawStart)
            && _appContext.Binary.TryMapVirtualAddressToRaw(unwind.End - 1, out var rawLast)
            && rawStart >= 0 && rawLast - rawStart == (long)(unwind.End - start - 1))
            boundary = new(start, unwind.End, nextKnown, 0, BoundaryCutReason.UnwindCoverage) { Unwind = unwind };
        else
        {
            if (unwind != null) unwindIssue = "FDE exceeds probe limit or is not file-contiguous";
            boundary = ProbeUncached(start) with { UnwindIssue = unwindIssue };
        }
        _cache[start] = boundary;
        return boundary;
    }

    #region NoReturn learning

    private HashSet<ulong> LearnNoReturnTargets()
    {
        var counts = new Dictionary<ulong, int>();
        var starts = _appContext.AllKnownFunctionStarts;
        var binary = _appContext.Binary;
        var content = binary.GetRawBinaryContent();

        for (var i = 0; i + 1 < starts.Count; i++)
        {
            var next = starts[i + 1];
            if (next <= starts[i] + 4 || next - starts[i] > MaxProbeBytes)
                continue;

            // A trailing call only nominates a candidate. Metadata/FDE boundaries alone do not prove that
            // its target cannot return, even when several independent ranges end this way.
            if (!binary.TryMapVirtualAddressToRaw(next - 4, out var raw) || raw < 0 || raw + 4 > binary.RawLength)
                continue;

            Arm64Instruction last;
            try
            {
                var enumerator = Disassembler.Disassemble(content.Slice((int)raw, 4), next - 4, DisassemblerOptions);
                if (!enumerator.MoveNext())
                    continue;
                last = enumerator.Current;
            }
            catch
            {
                continue;
            }

            if (last.Mnemonic == Arm64Mnemonic.BL)
                counts[last.BranchTarget] = counts.GetValueOrDefault(last.BranchTarget) + 1;
        }

        var unwind = ElfUnwindIndex.GetOrCreate(_appContext);
        var instructionCache = new Dictionary<ulong, Arm64Instruction?>();
        var endCache = new Dictionary<ulong, ulong?>();
        var frameCache = new Dictionary<ulong, ElfUnwindIndex.Frame?>();
        var exports = binary.GetExportedFunctions().GroupBy(kv => kv.Value)
            .ToDictionary(g => g.Key, g => g.Select(kv => kv.Key).ToArray());
        bool TerminalContract(ulong address)
        {
            static bool Known(string? name) => name is "abort" or "exit" or "_Exit" or "quick_exit"
                or "__stack_chk_fail" or "__cxa_throw" or "__cxa_rethrow" or "_Unwind_Resume"
                or "__assert_fail" or "__assert2" or "__fortify_fatal" or "_ZSt9terminatev";
            return exports.TryGetValue(address, out var names) && names.Any(Known)
                || Known(Arm64ImportResolver.GetImportName(_appContext, address))
                || Arm64UnwindResumeProof.IsResume(_appContext, address);
        }
        Arm64Instruction? Read(ulong address)
        {
            if (instructionCache.TryGetValue(address, out var cached)) return cached;
            Arm64Instruction? value = null;
            if (binary.TryMapVirtualAddressToRaw(address, out var raw) && raw >= 0 && raw + 4 <= binary.RawLength)
            {
                try
                {
                    var enumerator = Disassembler.Disassemble(binary.GetRawBinaryContent().Slice((int)raw, 4), address, DisassemblerOptions);
                    if (enumerator.MoveNext()) value = enumerator.Current;
                }
                catch { /* Unknown decoding is not terminal evidence. */ }
            }
            instructionCache[address] = value;
            return value;
        }
        ulong? End(ulong entry)
        {
            if (endCache.TryGetValue(entry, out var cached)) return cached;
            // Do not call Probe/NextKnownStartAfter here: their reachability depends on the set being built.
            var next = _appContext.GetAddressOfNextFunctionStart(entry);
            var frame = unwind.Select(entry, next, out var issue);
            frameCache[entry] = issue == null ? frame : null;
            // An ambiguous/interior FDE cannot authorize borrowing another function's instructions.
            ulong? end = issue != null || frame is { ExceptionDataIssue: not null } or { ActionDataIssue: not null }
                ? null : frame?.End ?? (next > entry ? next : null);
            if (end - entry > MaxProbeBytes) end = null;
            endCache[entry] = end;
            return end;
        }
        IReadOnlyList<ElfUnwindIndex.CallSite>? Regions(ulong entry)
        {
            if (End(entry) == null || !frameCache.TryGetValue(entry, out var frame) || frame == null) return null;
            if (frame.CallSites.Any(s => s.LandingPad != 0))
            {
                if (frame.Personality is not { Issue: null } personality || binary is not LibCpp2IL.Elf.ElfFile elf) return null;
                var name = binary.TryGetExportedFunctionName(personality.Address, out var exported) ? exported
                    : Arm64ImportResolver.GetImportName(_appContext, personality.Address)
                        ?? elf.GetImportNameForGotEntry(personality.IndirectSlot);
                if (name != "__gxx_personality_v0") return null;
            }
            return frame.CallSites;
        }
        var proof = new Arm64NoReturnProof(Read, End, TerminalContract, exceptionRegions: Regions);
        var candidates = counts.Where(kv => kv.Value >= NoReturnMinimumSites).Select(kv => kv.Key).Order().ToArray();
        var result = candidates.Where(proof.Proves).ToHashSet();
        var wrapperProof = new Arm64NoReturnProof(Read, End, TerminalContract, 512, Regions);
        var wrappers = wrapperProof.ProveSmallWrappers(unwind.Frames).ToArray();
        result.UnionWith(wrappers);
        result.UnionWith(proof.ProvenEntries);
        result.UnionWith(wrapperProof.ProvenEntries);
        Logger.VerboseNewline($"Proved {result.Count} noreturn targets from {candidates.Length} trailing-call candidates and {wrappers.Length} complete short FDE wrappers; normal and exception exits checked", "Arm64Probe");
        return result;
    }

    #endregion

    #region Probing

    private Boundary ProbeUncached(ulong start)
    {
        var binary = _appContext.Binary;

        if (!binary.TryMapVirtualAddressToRaw(start, out var rawStartLong) || rawStartLong < 0 || rawStartLong >= binary.RawLength)
            return new(start, start, 0, 0, BoundaryCutReason.Unmappable);

        var rawStart = (int)rawStartLong;
        var nextKnown = NextKnownStartAfter(start);

        var limit = (int)Math.Min(MaxProbeBytes, binary.RawLength - rawStart);
        var haveNext = false;
        if (nextKnown != 0 && binary.TryMapVirtualAddressToRaw(nextKnown, out var rawNext) && rawNext > rawStart)
        {
            limit = (int)Math.Min(limit, rawNext - rawStart);
            haveNext = true;
        }

        if (limit < 4)
            return new(start, start, nextKnown, 0, BoundaryCutReason.Unmappable);

        if (LegacyMode && haveNext)
            return new(start, nextKnown, nextKnown, 0, BoundaryCutReason.NextKnownFunction);

        List<Arm64Instruction> instructions;
        try
        {
            instructions = Disassembler.Disassemble(binary.GetRawBinaryContent().Slice(rawStart, limit), start, DisassemblerOptions).ToList();
        }
        catch (Exception e)
        {
            Logger.VerboseNewline($"Boundary probe at 0x{start:X} failed to disassemble: {e.Message}", "Arm64Probe");
            return new(start, haveNext ? nextKnown : start + (ulong)limit, nextKnown, 0, BoundaryCutReason.NextKnownFunction);
        }

        if (instructions.Count == 0)
            return new(start, haveNext ? nextKnown : start + (ulong)limit, nextKnown, 0, BoundaryCutReason.NextKnownFunction);

        var rangeEnd = start + (ulong)limit;

        // Stage 2: reachability
        var (maxReachable, unresolvedIndirect) = WalkReachable(instructions, start, rangeEnd);

        if (!unresolvedIndirect)
        {
            var end = instructions[maxReachable].Address + 4;
            return new(start, end, nextKnown, 0, haveNext && end == nextKnown ? BoundaryCutReason.NextKnownFunction : BoundaryCutReason.Reachability);
        }

        // Stage 3: prologue fallback
        var cut = FindInteriorFunctionStart(instructions, haveNext);

        if (cut.Index > 0)
        {
            var interior = instructions[cut.Index].Address;

            if (cut.Reason is BoundaryCutReason.InteriorStrongPrologue or BoundaryCutReason.InteriorWeakPrologue)
            {
                RememberDiscoveredStart(interior);
                return new(start, interior, nextKnown, interior, cut.Reason);
            }

            return new(start, interior, nextKnown, 0, cut.Reason);
        }

        if (haveNext)
            return new(start, nextKnown, nextKnown, 0, BoundaryCutReason.IndirectJumpUnresolved);

        return new(start, LastTerminatorEnd(instructions, rangeEnd), nextKnown, 0, BoundaryCutReason.ProbeLimit);
    }

    /// <summary>
    /// Walks the control flow from the first instruction. Returns the index of the highest reachable instruction and
    /// whether an indirect jump had to be given up on (in which case the answer is a lower bound).
    /// </summary>
    private (int MaxReachable, bool UnresolvedIndirect) WalkReachable(List<Arm64Instruction> instructions, ulong start, ulong rangeEnd)
    {
        var count = instructions.Count;
        var visited = new bool[count];
        var stack = new Stack<int>();
        stack.Push(0);

        var maxReachable = 0;
        var unresolvedIndirect = false;

        int IndexOf(ulong address)
        {
            if (address < start || address >= rangeEnd)
                return -1;
            var index = (int)((address - start) / 4);
            return index < count && instructions[index].Address == address ? index : -1;
        }

        void Push(int index)
        {
            if (index >= 0 && index < count && !visited[index])
                stack.Push(index);
        }

        while (true)
        {
            if (stack.Count == 0)
            {
                // Direct control flow is exhausted. Code after the highest reachable instruction may still be ours:
                // exception landing pads are only entered by the unwinder, so no branch leads to them. Adopt the
                // next orphan block if it behaves like part of this function, and keep walking from there.
                if (unresolvedIndirect)
                    break;

                var orphan = maxReachable + 1;
                if (orphan >= count || !ShouldAdoptOrphanBlock(instructions, orphan, visited, start, rangeEnd))
                    break;

                stack.Push(orphan);
            }

            var i = stack.Pop();
            if (visited[i])
                continue;

            visited[i] = true;
            if (i > maxReachable)
                maxReachable = i;

            var insn = instructions[i];

            switch (insn.Mnemonic)
            {
                case Arm64Mnemonic.RET:
                case Arm64Mnemonic.RETAA:
                case Arm64Mnemonic.RETAB:
                case Arm64Mnemonic.BRK:
                case Arm64Mnemonic.HLT:
                case Arm64Mnemonic.UDF:
                    continue;

                case Arm64Mnemonic.B when IsUnconditional(insn):
                {
                    var target = insn.BranchTarget;
                    var targetIndex = IndexOf(target);

                    if (targetIndex >= 0)
                    {
                        // A forward jump onto a fresh prologue right after a terminator is a tail call into an
                        // adjacent function, not a block of this one.
                        if (targetIndex > i && IsStrongPrologue(instructions[targetIndex])
                            && (IsTerminator(instructions[targetIndex - 1]) || IsNoReturnCall(instructions[targetIndex - 1])))
                            continue;

                        Push(targetIndex);
                    }
                    else if (TryResolveBranchIsland(insn.Address, target, out _))
                    {
                        Push(i + 1); // the island branches back to the next instruction
                    }
                    // else: tail call out of the function

                    continue;
                }

                case Arm64Mnemonic.B:
                case Arm64Mnemonic.BC:
                    Push(IndexOf(insn.Mnemonic == Arm64Mnemonic.B ? insn.BranchTarget : insn.Op0PcRelImm));
                    Push(i + 1);
                    continue;

                case Arm64Mnemonic.CBZ:
                case Arm64Mnemonic.CBNZ:
                    Push(IndexOf((ulong)((long)insn.Address + insn.Op1Imm)));
                    Push(i + 1);
                    continue;

                case Arm64Mnemonic.TBZ:
                case Arm64Mnemonic.TBNZ:
                    Push(IndexOf((ulong)((long)insn.Address + insn.Op2Imm)));
                    Push(i + 1);
                    continue;

                case Arm64Mnemonic.BR:
                case Arm64Mnemonic.BRAA:
                case Arm64Mnemonic.BRAAZ:
                case Arm64Mnemonic.BRAB:
                case Arm64Mnemonic.BRABZ:
                    if (TryResolveJumpTable(instructions, i, start, rangeEnd, out var table))
                    {
                        foreach (var target in table.Targets)
                            Push(IndexOf(target));
                    }
                    else if (LooksLikeJumpTable(instructions, i))
                    {
                        unresolvedIndirect = true;
                    }
                    // else: an indirect tail call (virtual dispatch through a register), which leaves the function

                    continue;

                case Arm64Mnemonic.BL:
                    if (!_noReturnTargets.Contains(insn.BranchTarget))
                        Push(i + 1);
                    continue;

                default:
                    Push(i + 1);
                    continue;
            }
        }

        return (maxReachable, unresolvedIndirect);
    }

    /// <summary>
    /// Decides whether the unvisited block at <paramref name="index"/> (which nothing reachable branches to) is
    /// still part of the function being walked. Exception landing pads look like this: they use the function's
    /// frame, call into the runtime and jump back into the body. A new function instead starts with a prologue,
    /// and padding or a patch island does none of those things.
    /// </summary>
    private bool ShouldAdoptOrphanBlock(List<Arm64Instruction> instructions, int index, bool[] visited, ulong start, ulong rangeEnd)
    {
        var count = instructions.Count;
        var first = instructions[index];

        if (first.Mnemonic is Arm64Mnemonic.INVALID or Arm64Mnemonic.UNIMPLEMENTED or Arm64Mnemonic.UDF)
            return false;

        if (IsStrongPrologue(first) || IsFrameAllocation(first))
            return false;

        var hasCall = false;
        var usesFrame = false;
        var branchesIntoFunction = false;
        var seen = new HashSet<int>();
        var i = index;

        while (i >= 0 && i < count && !visited[i] && seen.Add(i) && seen.Count <= 96)
        {
            var insn = instructions[i];

            if (i != index && (IsStrongPrologue(insn) || IsFrameAllocation(insn)))
                return false;

            if (insn.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
                hasCall = true;

            if (UsesStackPointer(insn))
                usesFrame = true;

            var branchTarget = DirectBranchTarget(insn);
            if (branchTarget != 0 && branchTarget >= start && branchTarget < rangeEnd)
            {
                var targetIndex = (int)((branchTarget - start) / 4);
                if (targetIndex < count && visited[targetIndex])
                    branchesIntoFunction = true;
            }

            if (insn.Mnemonic == Arm64Mnemonic.B && IsUnconditional(insn))
            {
                // Follow a jump to another orphan block (landing pads start with a one-instruction trampoline)
                if (branchTarget >= start && branchTarget < rangeEnd)
                {
                    var targetIndex = (int)((branchTarget - start) / 4);
                    if (targetIndex < count && !visited[targetIndex])
                    {
                        i = targetIndex;
                        continue;
                    }
                }

                break;
            }

            if (IsTerminator(insn) || IsNoReturnCall(insn))
                break;

            i++;
        }

        return branchesIntoFunction || hasCall || usesFrame;
    }

    private static ulong DirectBranchTarget(Arm64Instruction insn) => insn.Mnemonic switch
    {
        Arm64Mnemonic.B => insn.BranchTarget,
        Arm64Mnemonic.BC => insn.Op0PcRelImm,
        Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ => (ulong)((long)insn.Address + insn.Op1Imm),
        Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ => (ulong)((long)insn.Address + insn.Op2Imm),
        _ => 0
    };

    private static bool UsesStackPointer(Arm64Instruction insn)
    {
        if (insn.MemBase != Arm64Register.INVALID && IsStackPointer(insn.MemBase))
            return true;

        // add/sub/mov with sp as the source (address of a frame slot, or mov xN, sp)
        return insn.Mnemonic is Arm64Mnemonic.ADD or Arm64Mnemonic.SUB or Arm64Mnemonic.MOV
            && insn.Op1Kind == Arm64OperandKind.Register && IsStackPointer(insn.Op1Reg)
            && insn.Op0Kind == Arm64OperandKind.Register && !IsStackPointer(insn.Op0Reg);
    }

    /// <summary>True if the register the indirect branch uses was formed by a shifted register add, i.e. this is a jump table rather than a tail call through a loaded pointer.</summary>
    public static bool LooksLikeJumpTableRegister(List<Arm64Instruction> instructions, int branchIndex) => LooksLikeJumpTable(instructions, branchIndex);

    private static bool LooksLikeJumpTable(List<Arm64Instruction> instructions, int branchIndex)
    {
        var reg = RegisterNumber(instructions[branchIndex].Op0Reg);
        if (reg < 0)
            return false;

        for (var i = branchIndex - 1; i >= 0 && i >= branchIndex - 6; i--)
        {
            var insn = instructions[i];
            if (insn.Op0Kind == Arm64OperandKind.Register && RegisterNumber(insn.Op0Reg) == reg)
                return insn.Mnemonic == Arm64Mnemonic.ADD && insn.Op2Kind == Arm64OperandKind.Register;

            if (IsTerminator(insn) || IsBranch(insn))
                return false;
        }

        return false;
    }

    private bool IsNoReturnCall(Arm64Instruction insn) => insn.Mnemonic == Arm64Mnemonic.BL && _noReturnTargets.Contains(insn.BranchTarget);

    // The cap after a start is derived only from what is fixed for that start: the next metadata-named function, and
    // the interior starts found by probing the metadata function that contains it (and, in turn, those interiors).
    // Consulting every interior any other probe happened to find first made a boundary depend on the order the
    // methods were analysed in - with parallel analysis, on thread scheduling.
    private ulong NextKnownStartAfter(ulong start)
    {
        var metadataNext = _appContext.GetAddressOfNextFunctionStart(start);

        var discoveredNext = 0UL;
        var owner = ContainingKnownStart(start);
        if (owner != 0 && owner != start)
        {
            var boundary = Probe(owner);
            for (var guard = 0; boundary.InteriorFunctionStart != 0 && guard < 64; guard++)
            {
                if (boundary.InteriorFunctionStart > start)
                {
                    discoveredNext = boundary.InteriorFunctionStart;
                    break;
                }

                if (boundary.InteriorFunctionStart == start)
                    break;

                boundary = Probe(boundary.InteriorFunctionStart);
            }
        }

        if (metadataNext == 0)
            return discoveredNext;
        if (discoveredNext == 0)
            return metadataNext;
        return Math.Min(metadataNext, discoveredNext);
    }

    /// <summary>The greatest metadata-named function start at or before <paramref name="address"/>, 0 when there is none.</summary>
    private ulong ContainingKnownStart(ulong address)
    {
        var starts = _appContext.AllKnownFunctionStarts;
        var low = 0;
        var high = starts.Count - 1;
        var found = 0UL;
        while (low <= high)
        {
            var mid = (low + high) / 2;
            if (starts[mid] <= address)
            {
                found = starts[mid];
                low = mid + 1;
            }
            else
                high = mid - 1;
        }
        return found;
    }

    private void RememberDiscoveredStart(ulong address)
    {
        if (!_discoveredStarts.TryAdd(address, 0))
            return;

        lock (_discoveredLock)
        {
            var updated = new ulong[_discoveredSorted.Length + 1];
            Array.Copy(_discoveredSorted, updated, _discoveredSorted.Length);
            updated[^1] = address;
            Array.Sort(updated);
            _discoveredSorted = updated;
        }
    }

    private static ulong LastTerminatorEnd(List<Arm64Instruction> instructions, ulong fallback)
    {
        for (var i = instructions.Count - 1; i >= 0; i--)
        {
            if (IsTerminator(instructions[i]))
                return instructions[i].Address + 4;
        }

        return fallback;
    }

    #endregion

    #region Prologue fallback

    private readonly record struct Cut(int Index, BoundaryCutReason Reason);

    /// <summary>
    /// Scans the instructions (which all belong to the candidate range) for the first one that starts a different
    /// function. Returns index 0 if there is none.
    /// </summary>
    private Cut FindInteriorFunctionStart(List<Arm64Instruction> instructions, bool haveNext)
    {
        // Every address targeted by a conditional branch from earlier in the range. A prologue-looking instruction
        // that is jumped to from before it is part of this function (shrink-wrapped prologues sit behind an
        // early-out check, so this is common), not the start of a new one.
        var conditionalTargets = new HashSet<ulong>();
        var unconditionalTargets = new HashSet<ulong>();

        var sawTerminator = false;

        for (var i = 0; i < instructions.Count; i++)
        {
            var insn = instructions[i];

            if (insn.Mnemonic is Arm64Mnemonic.INVALID or Arm64Mnemonic.UNIMPLEMENTED)
            {
                // Undecodable bytes after the function has already returned are padding or data - cut there.
                if (sawTerminator && i > 0 && (!haveNext || IsRunOfUndecodable(instructions, i)))
                    return new(i, BoundaryCutReason.UndecodableAfterTerminator);
                continue;
            }

            if (i > 0)
            {
                var previous = instructions[i - 1];
                var previousEnds = IsTerminator(previous) || IsNoReturnCall(previous) || previous.Mnemonic == Arm64Mnemonic.NOP;
                var targetedConditionally = conditionalTargets.Contains(insn.Address);
                var targetedUnconditionally = unconditionalTargets.Contains(insn.Address);

                if (!targetedConditionally && previousEnds)
                {
                    if (IsStrongPrologue(insn))
                        return new(i, BoundaryCutReason.InteriorStrongPrologue);

                    if (!targetedUnconditionally && IsWeakPrologue(instructions, i))
                        return new(i, BoundaryCutReason.InteriorWeakPrologue);
                }
            }

            RecordBranchTarget(insn, conditionalTargets, unconditionalTargets);

            if (IsTerminator(insn))
                sawTerminator = true;
        }

        return new(0, BoundaryCutReason.NextKnownFunction);
    }

    private static bool IsRunOfUndecodable(List<Arm64Instruction> instructions, int index)
    {
        // Two or more undecodable words in a row is padding/data rather than a single exotic instruction.
        var run = 0;
        for (var i = index; i < instructions.Count && instructions[i].Mnemonic is Arm64Mnemonic.INVALID or Arm64Mnemonic.UNIMPLEMENTED; i++)
            run++;
        return run >= 2;
    }

    private static void RecordBranchTarget(Arm64Instruction insn, HashSet<ulong> conditional, HashSet<ulong> unconditional)
    {
        switch (insn.Mnemonic)
        {
            case Arm64Mnemonic.B when IsUnconditional(insn):
                unconditional.Add(insn.BranchTarget);
                break;
            case Arm64Mnemonic.B:
            case Arm64Mnemonic.BC:
                conditional.Add(insn.Mnemonic == Arm64Mnemonic.B ? insn.BranchTarget : insn.Op0PcRelImm);
                break;
            case Arm64Mnemonic.CBZ:
            case Arm64Mnemonic.CBNZ:
                conditional.Add((ulong)((long)insn.Address + insn.Op1Imm));
                break;
            case Arm64Mnemonic.TBZ:
            case Arm64Mnemonic.TBNZ:
                conditional.Add((ulong)((long)insn.Address + insn.Op2Imm));
                break;
        }
    }

    #endregion

    #region Layout artefacts

    /// <summary>
    /// Recognises an erratum 843419 style patch island: <paramref name="target"/> holds one to a few plain
    /// instructions followed by an unconditional branch back to the instruction after <paramref name="site"/>.
    /// The displaced instructions are returned so the caller can treat them as if they sat at the site.
    /// </summary>
    public bool TryResolveBranchIsland(ulong site, ulong target, out Arm64Instruction[] displaced)
    {
        displaced = [];

        if (target == site + 4)
            return false;

        var cached = _islandCache.GetOrAdd(target, t => DecodeIsland(t, site + 4));

        if (cached == null)
            return false;

        displaced = cached;
        return true;
    }

    private Arm64Instruction[]? DecodeIsland(ulong target, ulong returnAddress)
    {
        var binary = _appContext.Binary;
        var length = (MaxIslandInstructions + 1) * 4;

        if (!binary.TryMapVirtualAddressToRaw(target, out var raw) || raw < 0 || raw + length > binary.RawLength)
            return null;

        List<Arm64Instruction> island;
        try
        {
            island = Disassembler.Disassemble(binary.GetRawBinaryContent().Slice((int)raw, length), target, DisassemblerOptions).ToList();
        }
        catch
        {
            return null;
        }

        for (var i = 0; i < island.Count; i++)
        {
            var insn = island[i];

            if (insn.Mnemonic == Arm64Mnemonic.B && IsUnconditional(insn))
                return i > 0 && insn.BranchTarget == returnAddress ? island.Take(i).ToArray() : null;

            // Only straight-line instructions may be displaced into an island
            if (IsTerminator(insn) || insn.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ
                    or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ or Arm64Mnemonic.BC or Arm64Mnemonic.INVALID or Arm64Mnemonic.UNIMPLEMENTED
                || insn.Mnemonic == Arm64Mnemonic.B)
                return null;
        }

        return null;
    }

    /// <summary>
    /// Resolves the compact jump table feeding the indirect branch at <paramref name="branchIndex"/>:
    /// <code>
    /// cmp  wIdx, #N          ; b.hi default           (optional, gives the entry count)
    /// adrp xTab, page        ; add xTab, xTab, #off   (or adr xTab, table)
    /// adr  xBase, base
    /// ldrb wEnt, [xTab, xIdx]                          (ldrh/ldr/ldrsw with a shifted index for wider entries)
    /// add  xBase, xBase, xEnt, lsl #2                  (no shift when the entries are already byte offsets)
    /// br   xBase
    /// </code>
    /// Targets are validated against [<paramref name="rangeStart"/>, <paramref name="rangeEnd"/>).
    /// </summary>
    // The absolute address a register holds at instructions[before]: its last definition earlier in the function,
    // through adrp/adr, add-immediate and register moves (the way a hoisted table or case base is materialised)
    private static ulong? ResolveAddressRegister(List<Arm64Instruction> instructions, int before, int register, int depth)
    {
        if (depth > 4)
            return null;

        for (var i = before - 1; i >= 0; i--)
        {
            var insn = instructions[i];
            if (insn.Op0Kind != Arm64OperandKind.Register || RegisterNumber(insn.Op0Reg) != register)
                continue;

            return insn.Mnemonic switch
            {
                Arm64Mnemonic.ADR => (ulong)((long)insn.Address + insn.Op1Imm),
                Arm64Mnemonic.ADRP => (ulong)((long)(insn.Address & ~0xFFFUL) + insn.Op1Imm),
                Arm64Mnemonic.ADD when insn.Op1Kind == Arm64OperandKind.Register && insn.Op2Kind == Arm64OperandKind.Immediate
                    => ResolveAddressRegister(instructions, i, RegisterNumber(insn.Op1Reg), depth + 1) is { } inner ? inner + (ulong)insn.Op2Imm : null,
                Arm64Mnemonic.MOV when insn.Op1Kind == Arm64OperandKind.Register
                    => ResolveAddressRegister(instructions, i, RegisterNumber(insn.Op1Reg), depth + 1),
                _ => null
            };
        }

        return null;
    }

    public bool TryResolveJumpTable(List<Arm64Instruction> instructions, int branchIndex, ulong rangeStart, ulong rangeEnd, out JumpTable table)
    {
        table = default;

        var br = instructions[branchIndex];
        if (br.Op0Kind != Arm64OperandKind.Register)
            return false;

        var addressReg = RegisterNumber(br.Op0Reg);
        if (addressReg < 0)
            return false;

        // Walk backwards to find the add that formed the address
        var addIndex = -1;
        for (var i = branchIndex - 1; i >= 0 && i >= branchIndex - 8; i--)
        {
            var insn = instructions[i];
            if (insn.Mnemonic == Arm64Mnemonic.ADD && insn.Op0Kind == Arm64OperandKind.Register && RegisterNumber(insn.Op0Reg) == addressReg && insn.Op2Kind == Arm64OperandKind.Register)
            {
                addIndex = i;
                break;
            }

            if (IsTerminator(insn) || IsBranch(insn) || WritesRegister(insn, addressReg))
                return false;
        }

        if (addIndex < 0)
            return false;

        var add = instructions[addIndex];
        var baseReg = RegisterNumber(add.Op1Reg);
        var entryReg = RegisterNumber(add.Op2Reg);
        var entryShift = add.Op3Kind == Arm64OperandKind.Immediate ? (int)add.Op3Imm : 0;

        if (baseReg < 0 || entryReg < 0)
            return false;

        ulong? baseAddress = null;
        ulong? tableAddress = null;
        var tablePage = new Dictionary<int, ulong>();
        var entrySize = 0;
        var entrySigned = false;
        var indexReg = -1;
        var indexShift = 0;
        var tableLoadIndex = -1;
        var tableBaseReg = -1;

        for (var i = addIndex - 1; i >= 0 && i >= addIndex - 12; i--)
        {
            var insn = instructions[i];

            if (IsTerminator(insn) || IsBranch(insn))
                break;

            if (insn.Op0Kind != Arm64OperandKind.Register)
                continue;

            var dest = RegisterNumber(insn.Op0Reg);

            if (dest == baseReg && baseAddress == null)
            {
                if (insn.Mnemonic == Arm64Mnemonic.ADR)
                    baseAddress = (ulong)((long)insn.Address + insn.Op1Imm);
                else if (ResolveAddressRegister(instructions, i + 1, baseReg, 0) is { } materialised)
                    baseAddress = materialised;
                else
                    return false;
            }
            else if (dest == entryReg && entrySize == 0)
            {
                if (insn.Mnemonic is not (Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH or Arm64Mnemonic.LDR or Arm64Mnemonic.LDRSW or Arm64Mnemonic.LDRSB or Arm64Mnemonic.LDRSH)
                    || insn.MemAddendReg == Arm64Register.INVALID || insn.MemIndexMode != Arm64MemoryIndexMode.Offset)
                    return false;

                (entrySize, entrySigned) = insn.Mnemonic switch
                {
                    Arm64Mnemonic.LDRB => (1, false),
                    Arm64Mnemonic.LDRSB => (1, true),
                    Arm64Mnemonic.LDRH => (2, false),
                    Arm64Mnemonic.LDRSH => (2, true),
                    Arm64Mnemonic.LDRSW => (4, true),
                    _ => (4, false)
                };

                var memBase = RegisterNumber(insn.MemBase);
                indexReg = RegisterNumber(insn.MemAddendReg);
                indexShift = insn.MemExtendOrShiftAmount;

                if (memBase < 0 || indexReg < 0)
                    return false;
                tableLoadIndex = i;
                tableBaseReg = memBase;

                // The table register must be materialised before this load
                for (var j = i - 1; j >= 0 && j >= i - 12; j--)
                {
                    var prior = instructions[j];
                    if (prior.Op0Kind != Arm64OperandKind.Register || RegisterNumber(prior.Op0Reg) != memBase)
                    {
                        if (IsTerminator(prior) || IsBranch(prior))
                            break;
                        continue;
                    }

                    if (prior.Mnemonic == Arm64Mnemonic.ADR)
                    {
                        tableAddress = (ulong)((long)prior.Address + prior.Op1Imm);
                        break;
                    }

                    if (prior.Mnemonic == Arm64Mnemonic.ADD && prior.Op2Kind == Arm64OperandKind.Immediate && RegisterNumber(prior.Op1Reg) == memBase)
                    {
                        var offset = (ulong)prior.Op2Imm;
                        for (var k = j - 1; k >= 0 && k >= j - 12; k--)
                        {
                            var page = instructions[k];
                            if (page.Mnemonic == Arm64Mnemonic.ADRP && RegisterNumber(page.Op0Reg) == memBase)
                            {
                                tableAddress = (ulong)((long)(page.Address & ~0xFFFUL) + page.Op1Imm) + offset;
                                break;
                            }

                            if (IsTerminator(page) || IsBranch(page) || WritesRegister(page, memBase))
                                break;
                        }

                        break;
                    }

                    if (prior.Mnemonic == Arm64Mnemonic.ADRP)
                    {
                        tableAddress = (ulong)((long)(prior.Address & ~0xFFFUL) + prior.Op1Imm);
                        break;
                    }

                    break;
                }
            }

            if (baseAddress != null && entrySize != 0)
                break;
        }

        // the base or the table register may have been materialised long before (hoisted out of a loop)
        if (baseAddress == null)
            baseAddress = ResolveAddressRegister(instructions, addIndex, baseReg, 0);
        if (tableAddress == null && entrySize != 0 && tableLoadIndex >= 0 && tableBaseReg >= 0)
            tableAddress = ResolveAddressRegister(instructions, tableLoadIndex, tableBaseReg, 0);

        if (baseAddress == null || tableAddress == null || entrySize == 0)
            return false;

        // Entry count from the bounds check, if there is one
        var entryCount = -1;
        var compareIndex = -1;
        var guardIndex = -1;
        var boundReg = indexReg;
        for (var i = addIndex - 1; i >= 0 && i >= addIndex - 24; i--)
        {
            var insn = instructions[i];

            // the bounds check is usually on the register the index was copied from (cmp w26, #6 ... mov w8, w26)
            if (insn.Mnemonic is Arm64Mnemonic.MOV or Arm64Mnemonic.SXTW && insn.Op0Kind == Arm64OperandKind.Register && insn.Op1Kind == Arm64OperandKind.Register
                && RegisterNumber(insn.Op0Reg) == boundReg && RegisterNumber(insn.Op1Reg) != 31)
            {
                boundReg = RegisterNumber(insn.Op1Reg);
                continue;
            }

            if (insn.Mnemonic is Arm64Mnemonic.CMP or Arm64Mnemonic.SUBS && insn.Op0Kind == Arm64OperandKind.Register && RegisterNumber(insn.Mnemonic == Arm64Mnemonic.CMP ? insn.Op0Reg : insn.Op1Reg) == boundReg)
            {
                var immediate = insn.Mnemonic == Arm64Mnemonic.CMP ? (insn.Op1Kind == Arm64OperandKind.Immediate ? insn.Op1Imm : -1) : (insn.Op2Kind == Arm64OperandKind.Immediate ? insn.Op2Imm : -1);
                if (immediate < 0)
                    break;

                // The branch after the compare tells us whether the immediate is inclusive. The scheduler may slide a
                // few flag-neutral instructions (stores, moves, address computations) between the two.
                for (var j = i + 1; j < addIndex && j <= i + 8; j++)
                {
                    var branch = instructions[j];
                    if (branch.Mnemonic is Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.SUBS or Arm64Mnemonic.ADDS or Arm64Mnemonic.TST or Arm64Mnemonic.ANDS or Arm64Mnemonic.CCMP or Arm64Mnemonic.FCMP)
                        break; // the flags are gone
                    if (branch.Mnemonic == Arm64Mnemonic.B && !IsUnconditional(branch))
                    {
                        compareIndex = i;
                        guardIndex = j;
                        entryCount = branch.MnemonicConditionCode switch
                        {
                            Arm64ConditionCode.HI or Arm64ConditionCode.GT => (int)immediate + 1,
                            Arm64ConditionCode.CS or Arm64ConditionCode.GE => (int)immediate,
                            Arm64ConditionCode.LS or Arm64ConditionCode.LE => (int)immediate + 1,
                            Arm64ConditionCode.CC or Arm64ConditionCode.LT => (int)immediate,
                            _ => -1
                        };
                        break;
                    }
                }

                break;
            }
        }

        var binary = _appContext.Binary;
        var maxEntries = entryCount > 0 ? Math.Min(entryCount, MaxJumpTableEntries) : MaxJumpTableEntries;
        var scale = 1 << entryShift;

        if (!binary.TryMapVirtualAddressToRaw(tableAddress.Value, out var rawTable) || rawTable < 0)
            return false;

        var content = binary.GetRawBinaryContent();
        var targets = new List<ulong>();

        for (var n = 0; n < maxEntries; n++)
        {
            var offset = rawTable + (long)n * entrySize;
            if (offset + entrySize > content.Length)
                break;

            long entry = entrySize switch
            {
                1 => entrySigned ? (sbyte)content[(int)offset] : content[(int)offset],
                2 => entrySigned ? BitConverter.ToInt16(content.Slice((int)offset, 2)) : BitConverter.ToUInt16(content.Slice((int)offset, 2)),
                _ => entrySigned ? BitConverter.ToInt32(content.Slice((int)offset, 4)) : BitConverter.ToUInt32(content.Slice((int)offset, 4))
            };

            var target = (ulong)((long)baseAddress.Value + entry * scale);

            // Without a bounds check the table length is unknown: stop at the first entry that leaves the range
            if (target < rangeStart || target >= rangeEnd || (target & 3) != 0)
            {
                if (entryCount > 0)
                    return false;
                break;
            }

            targets.Add(target);
        }

        if (targets.Count == 0)
            return false;

        Logger.VerboseNewline($"jump table at 0x{instructions[addIndex].Address:X}: {targets.Count} entries (bound {entryCount}, entry size {entrySize}, table 0x{tableAddress.Value:X})", "JumpTable");
        _ = indexShift;
        table = new JumpTable(instructions[addIndex].Op2Reg, targets, tableAddress.Value, entrySize)
        {
            IndexRegister = IndexRegisterOf(instructions, addIndex, indexReg),
            AddAddress = instructions[addIndex].Address,
            EntryLoadAddress = tableLoadIndex >= 0 ? instructions[tableLoadIndex].Address : 0,
            HasExactBounds = entryCount > 0 && targets.Count == entryCount
                && Arm64JumpTableBounds.IsProven(instructions, branchIndex, compareIndex, guardIndex,
                    tableLoadIndex, addIndex, entryCount, tableAddress.Value, baseAddress.Value)
                && targets.All(target => target <= instructions[compareIndex].Address || target > br.Address)
        };
        return true;
    }

    private static Arm64Register IndexRegisterOf(List<Arm64Instruction> instructions, int addIndex, int indexReg)
    {
        for (var i = addIndex - 1; i >= 0 && i >= addIndex - 12; i--)
        {
            var insn = instructions[i];
            if (insn.MemAddendReg != Arm64Register.INVALID && RegisterNumber(insn.MemAddendReg) == indexReg)
                return insn.MemAddendReg;
        }

        return Arm64Register.INVALID;
    }

    #endregion

    #region Instruction classification

    public static bool IsUnconditional(Arm64Instruction insn) => insn.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL;

    public static bool IsTerminator(Arm64Instruction insn) =>
        insn.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.RETAA or Arm64Mnemonic.RETAB
            or Arm64Mnemonic.BR or Arm64Mnemonic.BRAA or Arm64Mnemonic.BRAAZ or Arm64Mnemonic.BRAB or Arm64Mnemonic.BRABZ
            or Arm64Mnemonic.BRK or Arm64Mnemonic.UDF or Arm64Mnemonic.HLT
        || insn.Mnemonic == Arm64Mnemonic.B && IsUnconditional(insn);

    private static bool IsBranch(Arm64Instruction insn) =>
        insn.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.BC or Arm64Mnemonic.BL or Arm64Mnemonic.BLR or Arm64Mnemonic.BR
            or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ;

    private static bool WritesRegister(Arm64Instruction insn, int register) =>
        insn.Op0Kind == Arm64OperandKind.Register && RegisterNumber(insn.Op0Reg) == register
        && insn.Mnemonic is not (Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.STP or Arm64Mnemonic.STUR
            or Arm64Mnemonic.STURB or Arm64Mnemonic.STURH or Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST);

    /// <summary>General purpose register number (0-30, 31 for sp/zr) regardless of width, or -1 for anything else.</summary>
    public static int RegisterNumber(Arm64Register reg) => reg switch
    {
        >= Arm64Register.W0 and <= Arm64Register.W31 => reg - Arm64Register.W0,
        >= Arm64Register.X0 and <= Arm64Register.X31 => reg - Arm64Register.X0,
        _ => -1
    };

    private static bool IsStackPointer(Arm64Register reg) => reg is Arm64Register.X31 or Arm64Register.W31;

    private static bool IsCalleeSaved(Arm64Register reg) =>
        reg >= Arm64Register.X19 && reg <= Arm64Register.X30
        || reg >= Arm64Register.D8 && reg <= Arm64Register.D15;

    /// <summary>
    /// A pre-indexed spill of callee-saved registers onto the stack. Compilers emit this only when entering a
    /// function (or, with shrink wrapping, at the head of the block that first needs the frame), so combined with a
    /// preceding terminator it is the most reliable start signature.
    /// </summary>
    public static bool IsStrongPrologue(Arm64Instruction insn)
    {
        if (insn.MemIndexMode != Arm64MemoryIndexMode.PreIndex || !IsStackPointer(insn.MemBase) || insn.MemOffset >= 0)
            return false;

        return insn.Mnemonic switch
        {
            Arm64Mnemonic.STP => IsCalleeSaved(insn.Op0Reg) && IsCalleeSaved(insn.Op1Reg),
            Arm64Mnemonic.STR => IsCalleeSaved(insn.Op0Reg),
            _ => false
        };
    }

    /// <summary>
    /// Signatures that also appear at function entry but are less distinctive on their own, so callers only accept
    /// them directly after a terminator: a stack frame allocation followed by a store to the new frame, a
    /// pointer-auth sign, or a BTI landing pad followed by a real prologue.
    /// </summary>
    public static bool IsWeakPrologue(List<Arm64Instruction> instructions, int index)
    {
        var insn = instructions[index];

        switch (insn.Mnemonic)
        {
            case Arm64Mnemonic.PACIASP:
            case Arm64Mnemonic.PACIBSP:
                return true;
            case Arm64Mnemonic.BTI:
            case Arm64Mnemonic.BTI_C:
            case Arm64Mnemonic.BTI_JC:
                return index + 1 < instructions.Count && (IsStrongPrologue(instructions[index + 1]) || IsFrameAllocation(instructions[index + 1]));
            case Arm64Mnemonic.SUB when IsFrameAllocation(insn):
                // sub sp, sp, #N then something stored into the new frame
                for (var i = index + 1; i < instructions.Count && i <= index + 4; i++)
                {
                    var following = instructions[i];
                    if (following.Mnemonic is Arm64Mnemonic.STP or Arm64Mnemonic.STR or Arm64Mnemonic.STUR && IsStackPointer(following.MemBase))
                        return true;
                    if (IsTerminator(following))
                        return false;
                }

                return false;
            default:
                return false;
        }
    }

    private static bool IsFrameAllocation(Arm64Instruction insn) =>
        insn.Mnemonic == Arm64Mnemonic.SUB && IsStackPointer(insn.Op0Reg) && IsStackPointer(insn.Op1Reg) && insn.Op2Kind == Arm64OperandKind.Immediate && insn.Op2Imm > 0;

    #endregion
}
