using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;
using LibCpp2IL.Elf;

namespace Cpp2IL.Core.Utils;

/// <summary>Recover a missing metadata entry only by proving a complete native body matches a known method.</summary>
internal sealed class Arm64ManagedCloneCatalog
{
    private sealed record Result(MethodAnalysisContext? Method);
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, Arm64ManagedCloneCatalog> Catalogs = new();
    private readonly ApplicationAnalysisContext _app;
    private readonly Lazy<Dictionary<ulong, List<ulong>>> _prefixes;
    private readonly ConcurrentDictionary<ulong, Lazy<Result>> _matches = new();
    private readonly ConcurrentDictionary<ulong, string[]> _fingerprints = new();
    private const int MaxBodySize = 1024;

    private Arm64ManagedCloneCatalog(ApplicationAnalysisContext app)
    {
        _app = app;
        _prefixes = new(BuildPrefixes);
    }

    internal static MethodAnalysisContext? Find(ApplicationAnalysisContext app, ulong address) =>
        app.Binary is not ElfFile || app.Binary.PointerSizeBytes != 8 || app.InstructionSet is not NewArmV8InstructionSet ? null
            : Catalogs.GetValue(app, a => new(a))._matches.GetOrAdd(address,
                p => new Lazy<Result>(() => new(Catalogs.GetValue(app, a => new(a)).Match(p)))).Value.Method;

    private Dictionary<ulong, List<ulong>> BuildPrefixes()
    {
        var index = new Dictionary<ulong, List<ulong>>();
        foreach (var (address, methods) in _app.MethodsByAddress)
        {
            // Keep ineligible identities in the index too: an identical virtual or
            // generic body makes the managed identity ambiguous, not safe to ignore.
            if (methods.Count == 0) continue;
            try
            {
                var prefix = Prefix(address);
                if (!index.TryGetValue(prefix, out var list)) index[prefix] = list = [];
                list.Add(address);
            }
            catch (Exception) { /* unmappable native entry */ }
        }
        return index;
    }

    private ulong Prefix(ulong address)
    {
        var offset = checked((int)_app.Binary.MapVirtualAddressToRaw(address));
        return BitConverter.ToUInt64(_app.Binary.GetRawBinaryContent().Slice(offset, 8));
    }

    private MethodAnalysisContext? Match(ulong address)
    {
        if (_app.MethodsByAddress.ContainsKey(address)) return null;
        try
        {
            var own = Fingerprint(address);
            if (own.Length == 0 || !_prefixes.Value.TryGetValue(Prefix(address), out var candidates)) return null;
            MethodAnalysisContext? match = null;
            foreach (var candidate in candidates)
            {
                if (!own.SequenceEqual(Fingerprint(candidate))) continue;
                var methods = _app.MethodsByAddress[candidate];
                // Shared generic bodies require independent instantiation/ABI evidence.
                if (methods.Count != 1 || methods[0].Definition == null || methods[0].IsVirtual || methods[0].IsAbstract
                    || methods[0].GenericParameters.Count != 0 || methods[0].DeclaringType!.HasAnyGenericParameters()
                    || methods[0] is ConcreteGenericMethodAnalysisContext) return null;
                if (match != null) return null; // native equivalence alone cannot choose between managed identities
                match = methods[0];
            }
            return match;
        }
        catch (Exception) { return null; }
    }

    private string[] Fingerprint(ulong address) => _fingerprints.GetOrAdd(address, at =>
    {
        var range = Arm64FunctionBoundaryProber.GetOrCreate(_app).Probe(at);
        // Never borrow adjacent code, truncate exception pads, or infer a boundary from similarity.
        if (range.Reason != Arm64FunctionBoundaryProber.BoundaryCutReason.UnwindCoverage
            || range.Unwind is not { Lsda: 0 } || range.UnwindIssue != null
            || range.Length is < 32 or > MaxBodySize) return [];
        var raw = checked((int)_app.Binary.MapVirtualAddressToRaw(at));
        var bytes = _app.Binary.GetRawBinaryContent().Slice(raw, range.Length).ToArray();
        var body = Disassembler.Disassemble(bytes, at, new(true, true, false)).ToArray();
        return Normalize(body, bytes, MetadataInitializer, ReadConstantPointer, IsMetadataSlot) ?? [];
    });

    private bool MetadataInitializer(ulong address)
    {
        var keys = _app.GetOrCreateKeyFunctionAddresses();
        var canonical = keys.CanonicalAddress(address);
        return canonical != 0 && new[] { keys.il2cpp_codegen_initialize_method,
            keys.il2cpp_codegen_initialize_runtime_metadata, keys.il2cpp_codegen_initialize_runtime_metadata_inline }
            .Any(a => a != 0 && keys.CanonicalAddress(a) == canonical);
    }

    private ulong? ReadConstantPointer(ulong address) => _app.Binary is ElfFile elf && elf.IsRelocationReadOnlyRange(address, 8)
        ? _app.Binary.ReadPointerAtVirtualAddress(address) : null;

    private bool IsMetadataSlot(ulong address) => _app.LibCpp2IlContext.GetAnyGlobalByAddress(address) != null;

    internal static string[]? Normalize(IReadOnlyList<Arm64Instruction> body, byte[] bytes,
        Func<ulong, bool> metadataInitializer, Func<ulong, ulong?> readConstantPointer, Func<ulong, bool> isMetadataSlot)
    {
        if (body.Count == 0 || body.Count * 4 != bytes.Length
            || body.Any(i => i.Mnemonic is Arm64Mnemonic.INVALID or Arm64Mnemonic.UNIMPLEMENTED)) return null;
        var start = body[0].Address; var end = start + (ulong)bytes.Length;
        var entries = body.Select(BranchTarget).Where(a => a.HasValue).Select(a => a!.Value).ToHashSet();
        var normalized = new string[body.Count];
        for (var n = 0; n < body.Count; n++)
        {
            if (body[n].Address != start + (ulong)n * 4) return null;
            var i = body[n]; var raw = BitConverter.ToUInt32(bytes, n * 4);
            string Target(ulong target) => target >= start && target < end ? "local:" + (target - start) : "external:" + target;
            normalized[n] = i.Mnemonic switch
            {
                Arm64Mnemonic.B or Arm64Mnemonic.BL => $"branch:{raw & ((raw & 0xFF000010u) == 0x54000000u ? 0xFF00001Fu : 0xFC000000u)}:{Target(i.BranchTarget)}",
                Arm64Mnemonic.BC => $"branch:{raw & 0xFF00001Fu}:{Target(i.Op0PcRelImm)}",
                Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ => $"compare-branch:{raw & 0xFF00001Fu}:{Target(unchecked((ulong)((long)i.Address + i.Op1Imm)))}",
                Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ => $"bit-branch:{raw & 0xFFF8001Fu}:{Target(unchecked((ulong)((long)i.Address + i.Op2Imm)))}",
                Arm64Mnemonic.ADR or Arm64Mnemonic.ADRP => $"address:{i.Mnemonic}:{i.Op0Reg}:{PageAddress(i)}",
                _ => $"raw:{raw:X8}"
            };
            // PC-relative literal loads cannot be compared using their raw words:
            // the same displacement at another PC can read different data.
            if ((raw & 0x3B000000u) == 0x18000000u) return null;
            // ADRP/ADD and ADRP/LDR from a read-only GOT entry may materialize
            // the same metadata slot. Both instructions and their register use are covered.
            if (i.Mnemonic == Arm64Mnemonic.ADRP && n + 1 < body.Count && AddressPair(n) is { } pointer)
            {
                normalized[n] = "metadata-address:" + i.Op0Reg + ":" + pointer;
                normalized[n + 1] = "metadata-address-continuation";
                n++;
            }
        }

        // Normalize only a proved, bounded lazy metadata-initialization guard.
        // All other loads/stores, offsets, immediates and side effects remain exact.
        for (var load = 1; load + 4 < Math.Min(body.Count, 32); load++)
        {
            var read = body[load]; var branch = body[load + 1];
            if (read.Mnemonic != Arm64Mnemonic.LDRB || read.MemIndexMode != Arm64MemoryIndexMode.Offset
                || read.MemAddendReg != Arm64Register.INVALID || read.MemBase is < Arm64Register.X19 or > Arm64Register.X28
                || branch.Mnemonic != Arm64Mnemonic.TBNZ || branch.Op0Reg != read.Op0Reg || branch.Op1Imm != 0) continue;
            var target = unchecked((ulong)((long)branch.Address + branch.Op2Imm));
            if (target <= branch.Address || target >= end || (target - start) % 4 != 0) continue;
            var join = (int)((target - start) / 4);
            if (join - load > 24 || join < load + 5) continue;
            var store = body[join - 1]; var one = body[join - 2];
            if (store.Mnemonic != Arm64Mnemonic.STRB || store.MemBase != read.MemBase || store.MemOffset != read.MemOffset
                || store.MemIndexMode != Arm64MemoryIndexMode.Offset || store.MemAddendReg != Arm64Register.INVALID
                || one.Mnemonic != Arm64Mnemonic.MOV || one.Op0Reg != store.Op0Reg
                || one.Op1Kind != Arm64OperandKind.Immediate || one.Op1Imm != 1) continue;
            var page = load - 1;
            while (page >= 0 && !Arm64CallPreanalysis.IsBoundary(body[page])
                && !(Arm64CallPreanalysis.WritesFirst(body[page]) && Arm64CallPreanalysis.XAlias(body[page].Op0Reg) == read.MemBase)) page--;
            if (page < 0 || body[page].Mnemonic != Arm64Mnemonic.ADRP) continue;
            if (entries.Any(a => a > body[page].Address && a < target)) continue;
            var valid = true; var calls = 0;
            for (var n = load + 2; n < join - 2;)
            {
                if (n + 2 >= join - 2 || body[n].Op0Reg != Arm64Register.X0 || AddressPair(n) == null
                    || body[n + 2].Mnemonic != Arm64Mnemonic.BL || !metadataInitializer(body[n + 2].BranchTarget)) { valid = false; break; }
                n += 3; calls++;
            }
            if (!valid || calls == 0 || !OverwrittenWithoutUse(join, read.MemBase)
                || !GuardValueIsDead(join, read.Op0Reg)) continue;
            // The guard's address must have no unrelated uses between page and load.
            if (body.Skip(page + 1).Take(load - page - 1).Any(i => Mentions(i, read.MemBase))) continue;
            normalized[page] = "metadata-guard-page:" + read.MemBase;
            normalized[load] = "metadata-guard-load:" + read.Op0Reg + ":" + read.MemBase;
            normalized[join - 1] = "metadata-guard-store:" + store.Op0Reg + ":" + read.MemBase;
        }
        return normalized;

        ulong? AddressPair(int n)
        {
            if (n + 1 >= body.Count) return null;
            var page = body[n]; var use = body[n + 1];
            if (entries.Contains(use.Address) || page.Mnemonic != Arm64Mnemonic.ADRP || page.Op0Reg is < Arm64Register.X0 or > Arm64Register.X30
                || use.Op0Reg != page.Op0Reg) return null;
            ulong? address = null;
            if (use.Mnemonic == Arm64Mnemonic.ADD && use.Op1Reg == page.Op0Reg
                && use.Op2Kind == Arm64OperandKind.Immediate && use.Op3Kind == Arm64OperandKind.None
                && (BitConverter.ToUInt32(bytes, (n + 1) * 4) & (1u << 22)) == 0)
                address = unchecked(PageAddress(page) + (ulong)use.Op2Imm);
            else if (use.Mnemonic == Arm64Mnemonic.LDR && use.MemBase == page.Op0Reg
                && use.MemIndexMode == Arm64MemoryIndexMode.Offset && use.MemAddendReg == Arm64Register.INVALID)
                address = readConstantPointer(unchecked(PageAddress(page) + (ulong)use.MemOffset));
            return address is { } value && isMetadataSlot(value) ? value : null;
        }
        bool OverwrittenWithoutUse(int n, Arm64Register register)
        {
            for (; n < body.Count; n++)
            {
                var i = body[n];
                if (Arm64CallPreanalysis.IsBoundary(i)) return false;
                bool Same(Arm64Register r) => Arm64CallPreanalysis.XAlias(r) == register;
                if (Same(i.MemBase) || Same(i.MemAddendReg) || Same(i.Op1Reg) || Same(i.Op2Reg) || Same(i.Op3Reg)) return false;
                if (Arm64CallPreanalysis.WritesFirst(i) && Arm64CallPreanalysis.XAlias(i.Op0Reg) == register) return true;
                if (Same(i.Op0Reg)) return false;
            }
            return false;
        }
        bool GuardValueIsDead(int first, Arm64Register value)
        {
            // The private flag's value must not escape on either side of a branch.
            // Restrict to caller-saved scratch registers; X0/X1 may be return values,
            // and a live X8 can be an indirect result pointer at a call.
            var register = Arm64CallPreanalysis.XAlias(value);
            if (register is < Arm64Register.X8 or > Arm64Register.X17) return false;
            var seen = new HashSet<int>();
            var pending = new Stack<int>(); pending.Push(first);
            while (pending.Count != 0)
            {
                var n = pending.Pop();
                if (n < 0 || n >= body.Count) return false;
                if (!seen.Add(n)) continue;
                var i = body[n];
                bool Same(Arm64Register r) => Arm64CallPreanalysis.XAlias(r) == register;
                if (Same(i.MemBase) || Same(i.MemAddendReg) || Same(i.Op1Reg) || Same(i.Op2Reg) || Same(i.Op3Reg)) return false;
                if (Same(i.Op0Reg))
                {
                    // Explicit overwrite whitelist; a store/compare/partial update is not a kill.
                    if (i.Mnemonic is Arm64Mnemonic.LDR or Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH
                        or Arm64Mnemonic.LDUR or Arm64Mnemonic.MOV or Arm64Mnemonic.ADR or Arm64Mnemonic.ADRP
                        or Arm64Mnemonic.ADD or Arm64Mnemonic.SUB or Arm64Mnemonic.AND or Arm64Mnemonic.ORR or Arm64Mnemonic.EOR) continue;
                    return false;
                }
                if (i.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.RETAA or Arm64Mnemonic.RETAB) continue;
                if (i.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR or Arm64Mnemonic.BR) return false;
                if (BranchTarget(i) is { } target)
                {
                    if (target < start || target >= end || (target - start) % 4 != 0) return false;
                    pending.Push((int)((target - start) / 4));
                    if ((BitConverter.ToUInt32(bytes, n * 4) & 0xFC000000u) == 0x14000000u) continue;
                }
                pending.Push(n + 1);
            }
            return true;
        }
    }

    private static bool Mentions(Arm64Instruction i, Arm64Register r) =>
        Arm64CallPreanalysis.XAlias(i.MemBase) == r || Arm64CallPreanalysis.XAlias(i.MemAddendReg) == r
        || Arm64CallPreanalysis.XAlias(i.Op0Reg) == r || Arm64CallPreanalysis.XAlias(i.Op1Reg) == r
        || Arm64CallPreanalysis.XAlias(i.Op2Reg) == r || Arm64CallPreanalysis.XAlias(i.Op3Reg) == r;

    private static ulong PageAddress(Arm64Instruction i) => unchecked((ulong)((long)(i.Mnemonic == Arm64Mnemonic.ADRP
        ? i.Address & ~4095UL : i.Address) + i.Op1Imm));

    private static ulong? BranchTarget(Arm64Instruction i) => i.Mnemonic switch
    {
        Arm64Mnemonic.B or Arm64Mnemonic.BL => i.BranchTarget,
        Arm64Mnemonic.BC => i.Op0PcRelImm,
        Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ => unchecked((ulong)((long)i.Address + i.Op1Imm)),
        Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ => unchecked((ulong)((long)i.Address + i.Op2Imm)),
        _ => null,
    };
}
