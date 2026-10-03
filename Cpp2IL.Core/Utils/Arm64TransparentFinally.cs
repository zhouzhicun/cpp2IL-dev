using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;
using LibCpp2IL.Elf;

namespace Cpp2IL.Core.Utils;

internal sealed record TransparentFinallyProof(IReadOnlyList<ulong> LandingPads, IReadOnlyList<ulong> EmptyCalls);

/// <summary>
/// Proves that native wrapper bookkeeping and empty cleanup preserve the original exception.
/// This is an exception CFG proof, never a rule that drops every handler containing an empty call.
/// </summary>
internal static class Arm64TransparentFinally
{
    internal static TransparentFinallyProof? Find(MethodAnalysisContext method)
    {
        if (method.NativeUnwindIssue != null || method.NativeUnwindInfo is not { } frame
            || frame.End <= frame.Start || frame.End - frame.Start > 16384
            || method.RawBytes.Length != (int)(frame.End - frame.Start) || method.AppContext.Binary is not ElfFile elf
            || elf.is32Bit || !elf.IsLittleEndian || method.AppContext.InstructionSet is not InstructionSets.NewArmV8InstructionSet) return null;
        var app = method.AppContext;
        var tracing = Environment.GetEnvironmentVariable("CPP2IL_TRACE_TRANSPARENT_EH") == "1";
        void Trace(string message) { if (tracing) Logging.Logger.InfoNewline($"0x{method.UnderlyingPointer:X}: {message}", "TransparentEH"); }
        var regions = frame.CallSites.Where(s => s.LandingPad != 0 && s.End > s.Start).ToArray();
        if (regions.Length == 0 || frame.Personality is not { Issue: null } personality) return null;
        string? Name(ulong at) => elf.TryGetExportedFunctionName(at, out var name) ? name : Arm64ImportResolver.GetImportName(app, at);
        if ((Name(personality.Address) ?? elf.GetImportNameForGotEntry(personality.IndirectSlot)) != "__gxx_personality_v0") return null;
        List<Arm64Instruction> code;
        try { code = Disassembler.Disassemble(method.RawBytes.ToArray(), frame.Start, new(true, true, false)).ToList(); }
        catch { return null; }
        var firstPad = regions.Min(s => s.LandingPad);
        if (!code.Any(i => i.Address >= firstPad && i.Mnemonic == Arm64Mnemonic.BL && Name(i.BranchTarget) == "_Unwind_Resume")) return null;
        var protectedUses = regions.Where(r => r.End <= firstPad)
            .SelectMany(r => code.Where(i => i.Address >= r.Start && i.Address < r.End).Select(i => i.Address)).ToArray();
        var readOnly = new Dictionary<Arm64Register, ulong?>();
        ulong? Pointer(ulong at) => elf.IsRelocationReadOnlyRange(at, 8)
            && elf.TryMapVirtualAddressToRaw(at, out var raw) && raw >= 0 && raw <= elf.RawLength - 8
            ? BitConverter.ToUInt64(elf.GetRawBinaryContent().Slice((int)raw, 8)) : null;
        ulong? Initial(Arm64Register register)
        {
            if (!readOnly.TryGetValue(register, out var value))
            {
                value = ConstantCapture(code, protectedUses, register, Pointer);
                readOnly.Add(register, value);
                Trace($"capture {register}: {(value.HasValue ? $"0x{value:X}" : "unproved")}");
            }
            return value;
        }
        bool Empty(ulong at)
        {
            var b = Arm64FunctionBoundaryProber.GetOrCreate(app).Probe(at);
            return b.UnwindIssue == null && b.Unwind is { ExceptionDataIssue: null, ActionDataIssue: null } f
                && f.Start == at && f.End - f.Start == 4 && f.CallSites.All(s => s.LandingPad == 0)
                && elf.TryMapVirtualAddressToRaw(at, out var raw) && raw >= 0 && raw <= elf.RawLength - 4
                && BitConverter.ToUInt32(elf.GetRawBinaryContent().Slice((int)raw, 4)) == 0xd65f03c0;
        }
        uint Word(ulong at) => BitConverter.ToUInt32(method.RawBytes.AsSpan().Slice((int)(at - frame.Start), 4));
        return Describe(code, frame, Name, (at, type) => Arm64ExceptionRethrowProof.Find(app, at, type) != null,
            at => Arm64ExceptionRuntimeProof.Find(app, at)?.Operation == NativeExceptionOperation.BeginCatchAndTerminate,
            Empty, Initial, at => at != 0 && app.LibCpp2IlContext.GetAnyGlobalByAddress(at) != null, Word, tracing ? Trace : null);
    }

    private enum Kind { Unknown, Constant, NativeException, Wrapper, ManagedException, Address, Metadata }
    private readonly record struct Value(Kind Kind, ulong Number = 0);

    internal static TransparentFinallyProof? Describe(IReadOnlyList<Arm64Instruction> code, ElfUnwindIndex.Frame frame,
        Func<ulong, string?> name, Func<ulong, ulong, bool> rethrow, Func<ulong, bool> terminate,
        Func<ulong, bool> empty, Func<Arm64Register, ulong?> initial, Func<ulong, bool> metadataSlot, Func<ulong, uint> word,
        Action<string>? trace = null)
    {
        if (frame.ExceptionDataIssue != null || frame.ActionDataIssue != null || code.Count == 0
            || code[0].Address != frame.Start || (ulong)code.Count * 4 != frame.End - frame.Start
            || code.Where((i, n) => i.Address != frame.Start + (ulong)n * 4).Any()) return null;
        var regions = frame.CallSites.Where(s => s.LandingPad != 0 && s.End > s.Start).ToArray();
        if (regions.Length == 0) return null;
        var firstPad = regions.Min(s => s.LandingPad);
        var primary = regions.Where(s => s.End <= firstPad).ToArray();
        if (primary.Length == 0 || primary.Any(s => s.LandingPad < firstPad || s.Start < frame.Start)) return null;
        var bookkeeping = new HashSet<ulong>(); var throwing = new HashSet<ulong>(); var emptyCalls = new HashSet<ulong>();
        var covered = new HashSet<ulong>();
        var secondary = new List<(ulong Site, ulong Type, Dictionary<Arm64Register, Value> Registers)>();
        var primarySeen = new HashSet<(ulong Pad, ulong Type)>(); var remaining = 4096;
        var wrappers = new HashSet<ulong>();
        foreach (var region in primary)
        {
            if (!frame.ActionChains.TryGetValue(region.Action, out var actions) || actions.Count != 2
                || actions[0].TypeFilter != 1 || actions[0].TypeInfo is not > 0 || !actions[1].IsCleanup) return null;
            var type = actions[0].TypeInfo.Value;
            wrappers.Add(type);
            if (primarySeen.Add((region.LandingPad, type))
                && (!Run(region.LandingPad, true, type) || !Run(region.LandingPad, false, type))) return null;
        }
        foreach (var state in secondary.ToArray())
            foreach (var region in regions.Where(r => r.Action == 0 && r.Start == state.Site && r.End == state.Site + 4))
                if (!Run(region.LandingPad, true, state.Type, state.Registers)) return null;
        // The remaining entries may protect only trivial wrapper disposal or a rethrow
        // inside native cleanup. Never hide an unrelated catch/finally in the same FDE.
        foreach (var region in regions.Except(primary))
        {
            var protectedCode = code.Where(i => i.Address >= region.Start && i.Address < region.End).ToArray();
            if (region.Action == 0 && protectedCode.Length == 1 && bookkeeping.Contains(protectedCode[0].Address)) continue;
            if (!frame.ActionChains.TryGetValue(region.Action, out var actions) || actions.Count != 1 || !actions[0].IsCatchAll
                || !InRange(region.LandingPad) || code[Index(region.LandingPad)].Mnemonic != Arm64Mnemonic.BL
                || !terminate(code[Index(region.LandingPad)].BranchTarget)
                || protectedCode.Length == 0 || !protectedCode.Any(i => throwing.Contains(i.Address) || emptyCalls.Contains(i.Address))
                || protectedCode.Any(i => !covered.Contains(i.Address))) return null;
        }
        // At least one real no-op cleanup must have been proved, not just a terminal call.
        return emptyCalls.Count == 0 || wrappers.Count != 1 ? null
            : new(primary.Select(s => s.LandingPad).Distinct().ToArray(), emptyCalls.Order().ToArray());

        bool Run(ulong at, bool managed, ulong type, Dictionary<Arm64Register, Value>? seed = null)
        {
            var registers = seed == null ? new Dictionary<Arm64Register, Value>() : new(seed);
            var seen = new HashSet<ulong>(); bool? equal = null; var caught = false; var began = seed != null;
            registers[Arm64Register.X0] = new(Kind.NativeException);
            registers[Arm64Register.X1] = new(Kind.Constant, managed ? 1UL : 0UL);
            Value Get(Arm64Register r)
            {
                var x = Alias(r);
                if (!registers.TryGetValue(x, out var value))
                    registers[x] = value = initial(x) is { } pointer ? new(Kind.Constant, pointer) : default;
                return r is >= Arm64Register.W0 and <= Arm64Register.W30
                    ? value.Kind == Kind.Constant ? new(Kind.Constant, value.Number & uint.MaxValue) : default : value;
            }
            void Set(Arm64Register r, Value value)
            {
                registers[Alias(r)] = r is >= Arm64Register.W0 and <= Arm64Register.W30
                    ? value.Kind == Kind.Constant ? new(Kind.Constant, value.Number & uint.MaxValue) : default : value;
            }
            void Clobber()
            {
                for (var n = 0; n <= 18; n++) registers[Arm64Register.X0 + n] = default;
                equal = null;
            }
            for (var steps = 0; steps < 128 && --remaining >= 0 && InRange(at) && seen.Add(at); steps++)
            {
                var i = code[Index(at)]; var next = at + 4;
                covered.Add(at);
                trace?.Invoke($"{(managed ? "managed" : "foreign")} {(seed == null ? "primary" : "secondary")} 0x{at:X}: {i}");
                switch (i.Mnemonic)
                {
                    case Arm64Mnemonic.MOV:
                        if (Arm64FunctionBoundaryProber.RegisterNumber(i.Op0Reg) is < 0 or > 30 || i.Op2Kind != Arm64OperandKind.None) return false;
                        if (i.Op1Kind == Arm64OperandKind.Immediate) Set(i.Op0Reg, new(Kind.Constant, unchecked((ulong)i.Op1Imm)));
                        else if (i.Op1Kind == Arm64OperandKind.Register)
                        {
                            // Distinguish MOV from ZR from ADD's MOV-from-SP alias using native encoding.
                            if (i.Op1Reg == Arm64Register.X31 || i.Op1Reg == Arm64Register.W31)
                            {
                                if ((word(at) & 0x7fffffe0U) != 0x2a1f03e0U) return false;
                                Set(i.Op0Reg, new(Kind.Constant));
                            }
                            else Set(i.Op0Reg, Get(i.Op1Reg));
                        }
                        else return false;
                        break;
                    case Arm64Mnemonic.ADD:
                        if (i.Op0Reg is < Arm64Register.X0 or > Arm64Register.X30
                            || i.Op1Reg != Arm64Register.X31 || i.Op2Kind != Arm64OperandKind.Immediate) return false;
                        Set(i.Op0Reg, new(Kind.Address)); break; // inert address passed only to a proved empty leaf
                    case Arm64Mnemonic.LDR:
                        if (i.Op0Reg is < Arm64Register.X0 or > Arm64Register.X30
                            || i.MemIndexMode != Arm64MemoryIndexMode.Offset || i.MemAddendReg != Arm64Register.INVALID
                            || i.MemOffset != 0) return false;
                        var basis = Get(i.MemBase);
                        if (basis.Kind == Kind.Wrapper) Set(i.Op0Reg, new(Kind.ManagedException));
                        else if (basis.Kind == Kind.Constant && metadataSlot(basis.Number)) Set(i.Op0Reg, new(Kind.Metadata));
                        else return false;
                        break;
                    case Arm64Mnemonic.CMP:
                        if (i.Op1Kind != Arm64OperandKind.Immediate || Get(i.Op0Reg) is not { Kind: Kind.Constant } left) return false;
                        equal = left.Number == unchecked((ulong)i.Op1Imm); break;
                    case Arm64Mnemonic.B:
                        if (i.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL) next = i.BranchTarget;
                        else if (equal is { } eq && i.MnemonicConditionCode is Arm64ConditionCode.EQ or Arm64ConditionCode.NE)
                        { if (eq == (i.MnemonicConditionCode == Arm64ConditionCode.EQ)) next = i.BranchTarget; }
                        else return false;
                        break;
                    case Arm64Mnemonic.CBZ:
                    case Arm64Mnemonic.CBNZ:
                        var condition = Get(i.Op0Reg);
                        bool zero;
                        if (condition.Kind == Kind.Constant) zero = condition.Number == 0;
                        else if (condition.Kind is Kind.NativeException or Kind.ManagedException or Kind.Wrapper) zero = false;
                        else return false;
                        if (zero == (i.Mnemonic == Arm64Mnemonic.CBZ)) next = unchecked((ulong)((long)at + i.Op1Imm));
                        break;
                    case Arm64Mnemonic.BL:
                        var callee = i.BranchTarget; var argument = Get(Arm64Register.X0);
                        registers[Arm64Register.X30] = default;
                        if (name(callee) == "__cxa_begin_catch" && managed && argument.Kind == Kind.NativeException && !began)
                        { Clobber(); Set(Arm64Register.X0, new(Kind.Wrapper)); caught = began = true; }
                        else if (name(callee) == "__cxa_end_catch" && managed && caught)
                        {
                            Clobber(); caught = false; bookkeeping.Add(at);
                            secondary.Add((at, type, new(registers)));
                        }
                        else if (empty(callee)) { emptyCalls.Add(at); equal = null; }
                        else if (managed && began && !caught && argument.Kind == Kind.ManagedException && rethrow(callee, type))
                        { throwing.Add(at); return true; }
                        else if (!managed && argument.Kind == Kind.NativeException && name(callee) == "_Unwind_Resume") return true;
                        else return false;
                        break;
                    default: return false;
                }
                at = next;
            }
            return false;
        }
        bool InRange(ulong at) => at >= firstPad && at < frame.End && (at - frame.Start) % 4 == 0;
        int Index(ulong at) => checked((int)((at - frame.Start) / 4));
    }

    private static Arm64Register Alias(Arm64Register r)
        => r is >= Arm64Register.W0 and <= Arm64Register.W31 ? Arm64Register.X0 + (r - Arm64Register.W0) : r;

    internal static ulong? ConstantCapture(IReadOnlyList<Arm64Instruction> code, IReadOnlyList<ulong> uses,
        Arm64Register register, Func<ulong, ulong?> readOnlyPointer)
    {
        if (register is < Arm64Register.X19 or > Arm64Register.X28 || uses.Count == 0) return null;
        var limit = uses.Max();
        var prefix = code.Where(i => i.Address <= limit).ToArray();
        // Reject instructions with unmodelled implicit or multiple GPR outputs. The native
        // instruction decoder covers more ISA forms than this immutable-capture proof.
        if (prefix.Any(i => !KnownEffects(i))) return null;
        var definitions = prefix.Where(Writes).ToArray();
        if (definitions.Length != 2 || definitions[0].Mnemonic != Arm64Mnemonic.ADRP
            || definitions[0].Op0Reg != register || definitions[1].Mnemonic != Arm64Mnemonic.LDR
            || definitions[1].Op0Reg != register || definitions[1].MemBase != register
            || definitions[1].MemAddendReg != Arm64Register.INVALID || definitions[1].MemIndexMode != Arm64MemoryIndexMode.Offset) return null;
        // Reject paths that reach any protected region without loading the constant.
        foreach (var (capture, targets) in new[]
                 { (definitions[0].Address, new HashSet<ulong> { definitions[1].Address }), (definitions[1].Address, uses.ToHashSet()) })
        {
          var pending = new Stack<ulong>(); var seen = new HashSet<ulong>(); pending.Push(code[0].Address);
          while (pending.TryPop(out var at))
          {
            if (at == capture || !seen.Add(at)) continue;
            if (targets.Contains(at)) return null;
            var index = (at - code[0].Address) / 4;
            if (at < code[0].Address || index >= (ulong)code.Count || (at & 3) != 0) continue;
            var i = code[(int)index];
            if (i.Mnemonic is Arm64Mnemonic.BR or Arm64Mnemonic.BC || i.Mnemonic.ToString().StartsWith("BRA", StringComparison.Ordinal)) return null;
            if (i.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.RETAA or Arm64Mnemonic.RETAB) continue;
            if (i.Mnemonic == Arm64Mnemonic.B)
            {
                pending.Push(i.BranchTarget);
                if (i.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL) continue;
            }
            if (i.Mnemonic is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ) pending.Push(unchecked((ulong)((long)at + i.Op1Imm)));
            if (i.Mnemonic is Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ) pending.Push(unchecked((ulong)((long)at + i.Op2Imm)));
            pending.Push(at + 4);
          }
        }
        var slot = unchecked((ulong)((long)(definitions[0].Address & ~0xfffUL) + definitions[0].Op1Imm + definitions[1].MemOffset));
        return readOnlyPointer(slot);

        bool Writes(Arm64Instruction i)
        {
            if (i.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex && Alias(i.MemBase) == register) return true;
            if (i.Mnemonic is Arm64Mnemonic.LDP or Arm64Mnemonic.LDNP or Arm64Mnemonic.LDPSW or Arm64Mnemonic.LDXP or Arm64Mnemonic.LDAXP
                && Alias(i.Op1Reg) == register) return true;
            return i.Op0Kind == Arm64OperandKind.Register && Alias(i.Op0Reg) == register
                && i.Mnemonic is not (Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.STUR
                    or Arm64Mnemonic.STURB or Arm64Mnemonic.STURH or Arm64Mnemonic.STP or Arm64Mnemonic.STNP or Arm64Mnemonic.STLR
                    or Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ
                    or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ or Arm64Mnemonic.BLR);
        }
    }

    private static bool KnownEffects(Arm64Instruction i) => i.Mnemonic is
        Arm64Mnemonic.ADR or Arm64Mnemonic.ADRP or Arm64Mnemonic.MOV or Arm64Mnemonic.MOVK or Arm64Mnemonic.MOVZ
        or Arm64Mnemonic.LDR or Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH or Arm64Mnemonic.LDRSB or Arm64Mnemonic.LDRSH
        or Arm64Mnemonic.LDRSW or Arm64Mnemonic.LDUR or Arm64Mnemonic.LDURB or Arm64Mnemonic.LDURH
        or Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.STUR or Arm64Mnemonic.STURB
        or Arm64Mnemonic.STURH or Arm64Mnemonic.STP or Arm64Mnemonic.LDP or Arm64Mnemonic.STNP or Arm64Mnemonic.LDNP
        or Arm64Mnemonic.ADD or Arm64Mnemonic.ADDS or Arm64Mnemonic.SUB or Arm64Mnemonic.SUBS
        or Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST or Arm64Mnemonic.CINC or Arm64Mnemonic.CSET
        or Arm64Mnemonic.CSEL or Arm64Mnemonic.AND or Arm64Mnemonic.ANDS or Arm64Mnemonic.ORR or Arm64Mnemonic.EOR
        or Arm64Mnemonic.LSL or Arm64Mnemonic.LSR or Arm64Mnemonic.ASR or Arm64Mnemonic.MUL or Arm64Mnemonic.MADD
        or Arm64Mnemonic.MSUB or Arm64Mnemonic.UBFX or Arm64Mnemonic.SBFX or Arm64Mnemonic.NOP
        or Arm64Mnemonic.B or Arm64Mnemonic.BL or Arm64Mnemonic.BLR or Arm64Mnemonic.BR or Arm64Mnemonic.RET
        or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ;
}
