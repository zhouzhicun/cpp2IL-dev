using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.InstructionSets;

/// <summary>Read-only native evidence collected before lifting, SSA, argument trimming and type propagation.</summary>
internal sealed class Arm64CallPreanalysis
{
    internal sealed record Target(ulong? Address, string? ImportName);
    internal sealed record CallSite(Target Target, IReadOnlyList<MethodAnalysisContext> Methods)
    {
        public bool IsMetadataTarget { get; init; }
        public bool ResultIsArrayClassArgument { get; init; }
        public NativeHelperSummary? HelperSummary { get; init; }
        public Arm64ManagedThunkResolver.Proof? ManagedThunk { get; init; }
        public NativeCallPrototype? Prototype => HelperSummary?.Prototype ?? NativeCallPrototype.Find(Target.ImportName);
    }

    private static readonly ConditionalWeakTable<List<Arm64Instruction>, Arm64CallPreanalysis> Cache = new();
    public readonly Dictionary<ulong, CallSite> Calls = new();

    public static Arm64CallPreanalysis For(ApplicationAnalysisContext app, List<Arm64Instruction> body, MethodAnalysisContext? method = null) => Cache.GetValue(body, instructions =>
    {
        var result = new Arm64CallPreanalysis();
        var targets = FindTargets(instructions, a => Arm64ImportResolver.GetImportName(app, a), app.Binary.GetImportNameForGotEntry);
        foreach (var (site, target) in targets)
        {
            IReadOnlyList<MethodAnalysisContext> methods = target.Address is { } address && app.MethodsByAddress.TryGetValue(address, out var candidates)
                ? candidates.ToArray() : Array.Empty<MethodAnalysisContext>();
            var thunk = methods.Count == 0 && target.ImportName == null && target.Address is { } thunkAddress
                ? Arm64ManagedThunkResolver.Find(app, thunkAddress) : null;
            if (thunk != null) methods = [thunk.Method];
            if (methods.Count == 0 && target.ImportName == null && target.Address is { } cloneAddress
                && Arm64ManagedCloneCatalog.Find(app, cloneAddress) is { } cloneMethod)
                methods = [cloneMethod];
            result.Calls[site] = new CallSite(target, methods)
            {
                ManagedThunk = thunk,
                HelperSummary = methods.Count == 0 && target.Address is { } native && NativeCallPrototype.Find(target.ImportName) == null
                    ? Arm64NativeHelperSummary.Find(app, native) : null,
                ResultIsArrayClassArgument = methods.Count == 0 && NativeArrayAllocation.IsAllocator(app, target.Address, target.ImportName)
            };
        }
        if (method != null)
            foreach (var (site, callee) in Arm64MetadataCallPreanalysis.Find(method, instructions))
                result.Calls[site] = new CallSite(new Target(callee.UnderlyingPointer == 0 ? null : callee.UnderlyingPointer, null), [callee]) { IsMetadataTarget = true };
        return result;
    });

    // Facts never cross a block entry, a discontinuous chunk, or a call. This intentionally defers cases requiring SSA.
    internal static Dictionary<ulong, Target> FindTargets(List<Arm64Instruction> body, Func<ulong, string?> importAt, Func<ulong, string?> importSlot)
    {
        var entries = new HashSet<ulong>();
        foreach (var insn in body)
        {
            if (insn.Mnemonic == Arm64Mnemonic.B) entries.Add(insn.BranchTarget);
            if (insn.Mnemonic == Arm64Mnemonic.BC) entries.Add(insn.Op0PcRelImm);
            if (insn.Mnemonic is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ) entries.Add(unchecked((ulong)((long)insn.Address + insn.Op1Imm)));
            if (insn.Mnemonic is Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ) entries.Add(unchecked((ulong)((long)insn.Address + insn.Op2Imm)));
        }
        var known = new Dictionary<Arm64Register, Target>();
        var calls = new Dictionary<ulong, Target>();
        ulong? previous = null;
        foreach (var insn in body)
        {
            if (entries.Contains(insn.Address) || previous.HasValue && previous.Value + 4 != insn.Address) known.Clear();
            previous = insn.Address;
            if (insn.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.B)
                calls[insn.Address] = new Target(insn.BranchTarget, importAt(insn.BranchTarget));
            else if (insn.Mnemonic is Arm64Mnemonic.BLR or Arm64Mnemonic.BR && known.TryGetValue(insn.Op0Reg, out var indirect))
                calls[insn.Address] = indirect.Address is { } destination ? new Target(destination, importAt(destination)) : indirect;

            if (IsBoundary(insn)) { known.Clear(); continue; }
            Target? produced = null;
            if (insn.Mnemonic == Arm64Mnemonic.ADRP)
                produced = new Target(unchecked((ulong)((long)(insn.Address & ~0xFFFUL) + insn.Op1Imm)), null);
            else if (insn.Mnemonic == Arm64Mnemonic.ADR)
                produced = new Target(unchecked((ulong)((long)insn.Address + insn.Op1Imm)), null);
            else if (insn.Mnemonic == Arm64Mnemonic.ADD && insn.Op2Kind == Arm64OperandKind.Immediate && insn.Op3Kind == Arm64OperandKind.None
                     && known.TryGetValue(insn.Op1Reg, out var basis) && basis.Address is { } baseAddress)
            {
                var address = unchecked(baseAddress + (ulong)insn.Op2Imm);
                produced = new Target(address, importAt(address));
            }
            else if (insn.Mnemonic == Arm64Mnemonic.MOV && insn.Op1Kind == Arm64OperandKind.Register && known.TryGetValue(insn.Op1Reg, out var copied)) produced = copied;
            else if (insn.Mnemonic == Arm64Mnemonic.LDR && insn.MemIndexMode == Arm64MemoryIndexMode.Offset
                     && insn.MemAddendReg == Arm64Register.INVALID && known.TryGetValue(insn.MemBase, out var page) && page.Address is { } pageAddress
                     && importSlot(unchecked(pageAddress + (ulong)insn.MemOffset)) is { } name)
                produced = new Target(null, name);

            // Kill both halves of a pair load, and the X alias of a W-register write. Unrecognised writes never retain facts.
            if (WritesFirst(insn))
            {
                known.Remove(XAlias(insn.Op0Reg));
                if (insn.Mnemonic is Arm64Mnemonic.LDP or Arm64Mnemonic.LDNP or Arm64Mnemonic.LDPSW) known.Remove(XAlias(insn.Op1Reg));
                if (produced != null && insn.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30) known[insn.Op0Reg] = produced;
            }
            if (insn.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex) known.Remove(insn.MemBase);
        }
        return calls;
    }

    internal static bool IsBoundary(Arm64Instruction i) => i.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.BC or Arm64Mnemonic.BL or Arm64Mnemonic.BLR or Arm64Mnemonic.BR
        or Arm64Mnemonic.RET or Arm64Mnemonic.RETAA or Arm64Mnemonic.RETAB or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ
        or Arm64Mnemonic.INVALID or Arm64Mnemonic.UNIMPLEMENTED;
    internal static Arm64Register XAlias(Arm64Register r) => r is >= Arm64Register.W0 and <= Arm64Register.W31 ? Arm64Register.X0 + (r - Arm64Register.W0) : r;
    internal static bool WritesFirst(Arm64Instruction i) => i.Op0Kind == Arm64OperandKind.Register && i.Mnemonic is not
        (Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.STUR or Arm64Mnemonic.STURB or Arm64Mnemonic.STURH
        or Arm64Mnemonic.STP or Arm64Mnemonic.STNP or Arm64Mnemonic.STLR or Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST);
}
