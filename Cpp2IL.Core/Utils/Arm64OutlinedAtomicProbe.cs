using System;
using System.Collections.Generic;
using System.Linq;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

/// <summary>Prove reference CAS wrappers by following values across an outlined acquire/release CAS and GC barrier.</summary>
internal static class Arm64OutlinedAtomicProbe
{
    private const int Unknown = -1, Location = 0, Replacement = 1, Comparand = 2, Observed = 3, Zero = 200;

    internal static NativeHelperSummary? Describe(IReadOnlyList<Arm64Instruction> body,
        Func<ulong, int, IReadOnlyList<Arm64Instruction>> read, Func<ulong, string?> name,
        Func<ulong, NativeHelperSummary?>? resolve = null, Func<ulong, uint?>? readWord = null)
    {
        var registers = Enumerable.Range(0, 31).Select(n => n < 3 ? n : 100 + n).ToArray();
        var stack = new Dictionary<long, int>();
        var evidence = new List<ulong>();
        var dependencies = new List<ulong>();
        long sp = 0;
        var exchanged = false; var fenced = false; var barrier = false; var compared = false;
        int Value(Arm64Register r) => r == Arm64Register.X31 ? Zero : X(r) is >= 0 and < 31 and var n ? registers[n] : Unknown;
        bool Set(Arm64Register r, int value)
        {
            var n = X(r);
            if (n is < 0 or > 30 || n == 18) return false;
            registers[n] = value; return true;
        }
        void Clobber()
        {
            for (var n = 0; n <= 18; n++) registers[n] = Unknown;
            registers[30] = Unknown; compared = false;
        }
        for (var pc = 0; pc < Math.Min(body.Count, 48); pc++)
        {
            var i = body[pc];
            if (i.Address != body[0].Address + (ulong)pc * 4) return null;
            evidence.Add(i.Address);
            switch (i.Mnemonic)
            {
                case Arm64Mnemonic.BTI: case Arm64Mnemonic.BTI_C: case Arm64Mnemonic.BTI_JC:
                    if (pc != 0) return null;
                    break;
                case Arm64Mnemonic.MOV:
                    if (i.Op1Kind != Arm64OperandKind.Register || i.Op2Kind != Arm64OperandKind.None
                        || !Set(i.Op0Reg, Value(i.Op1Reg)) || Value(i.Op0Reg) == Unknown) return null;
                    break;
                case Arm64Mnemonic.STR: case Arm64Mnemonic.STP: case Arm64Mnemonic.LDR: case Arm64Mnemonic.LDP:
                {
                    if (i.MemBase != Arm64Register.X31 || i.MemAddendReg != Arm64Register.INVALID
                        || i.MemExtendOrShiftAmount != 0 || i.MemExtendType != Arm64ExtendType.NONE || i.MemShiftType != Arm64ShiftType.NONE
                        || X(i.Op0Reg) < 0) return null;
                    var pair = i.Mnemonic is Arm64Mnemonic.STP or Arm64Mnemonic.LDP;
                    var store = i.Mnemonic is Arm64Mnemonic.STR or Arm64Mnemonic.STP;
                    if (pair && (X(i.Op1Reg) < 0 || !store && i.Op0Reg == i.Op1Reg)) return null;
                    if (i.MemIndexMode == Arm64MemoryIndexMode.PreIndex)
                    {
                        if (i.MemOffset >= 0 || (i.MemOffset & 15) != 0) return null;
                        sp += i.MemOffset;
                    }
                    else if (i.MemIndexMode is not (Arm64MemoryIndexMode.Offset or Arm64MemoryIndexMode.PostIndex)) return null;
                    if (sp is < -4096 or > 0) return null;
                    var address = sp + (i.MemIndexMode == Arm64MemoryIndexMode.Offset ? i.MemOffset : 0);
                    if ((address & 7) != 0 || address < sp || address + (pair ? 16 : 8) > 0) return null;
                    for (var lane = 0; lane < (pair ? 2 : 1); lane++)
                    {
                        var reg = lane == 0 ? i.Op0Reg : i.Op1Reg;
                        if (store)
                        {
                            if (Value(reg) == Unknown) return null;
                            stack[address + lane * 8] = Value(reg);
                        }
                        else if (!stack.TryGetValue(address + lane * 8, out var value) || !Set(reg, value)) return null;
                    }
                    if (i.MemIndexMode == Arm64MemoryIndexMode.PostIndex)
                    {
                        if (i.MemOffset <= 0 || (i.MemOffset & 15) != 0 || sp + i.MemOffset > 0) return null;
                        var old = sp; sp += i.MemOffset;
                        foreach (var key in stack.Keys.Where(k => k >= old && k < sp).ToArray()) stack.Remove(key);
                    }
                    break;
                }
                case Arm64Mnemonic.BL:
                    if (!exchanged)
                    {
                        // compiler-rt CAS has expected/new/location in X0/X1/X2.
                        if (registers[0] != Comparand || registers[1] != Replacement || registers[2] != Location) return null;
                        var leaf = resolve == null ? AcquireReleaseSummary(read(i.BranchTarget, 16), readWord) : resolve(i.BranchTarget);
                        if (leaf is not { Kind: NativeHelperKind.AtomicAcquireRelease,
                                AtomicEffects: { LocationArgument: 2, ReplacementArgument: 1, ComparandArgument: 0,
                                    AccessBytes: 8, Ordering: NativeAtomicOrdering.AcquireRelease, GcWriteBarrier: false } }
                            || leaf.EvidenceAddresses.Count == 0 || leaf.EvidenceAddresses[0] != i.BranchTarget) return null;
                        dependencies.Add(i.BranchTarget); evidence.AddRange(leaf.EvidenceAddresses);
                        Clobber(); registers[0] = Observed; exchanged = true;
                    }
                    else
                    {
                        if (!fenced || barrier || registers[0] != Location
                            || name(i.BranchTarget) is not ("il2cpp_codegen_write_barrier" or "thunk(il2cpp_codegen_write_barrier)")) return null;
                        evidence.Add(i.BranchTarget); dependencies.Add(i.BranchTarget); Clobber(); barrier = true;
                    }
                    break;
                case Arm64Mnemonic.DMB:
                    if (!exchanged || !Arm64ExclusiveCompareExchangeProbe.IsFullFence(i)) return null;
                    fenced = true;
                    break;
                case Arm64Mnemonic.CMP:
                    if (i.Op1Kind != Arm64OperandKind.Register || i.Op2Kind != Arm64OperandKind.None
                        || !((Value(i.Op0Reg) == Observed && Value(i.Op1Reg) == Comparand)
                            || (Value(i.Op1Reg) == Observed && Value(i.Op0Reg) == Comparand))) return null;
                    compared = true;
                    break;
                case Arm64Mnemonic.CSEL:
                    if (!compared || i.FinalOpConditionCode is not (Arm64ConditionCode.EQ or Arm64ConditionCode.NE)) return null;
                    var equal = Value(i.FinalOpConditionCode == Arm64ConditionCode.EQ ? i.Op1Reg : i.Op2Reg);
                    var unequal = Value(i.FinalOpConditionCode == Arm64ConditionCode.EQ ? i.Op2Reg : i.Op1Reg);
                    if (equal is not (Observed or Comparand) || unequal != Observed || !Set(i.Op0Reg, Observed)) return null;
                    break;
                case Arm64Mnemonic.RET:
                    if (i.Op0Reg is not (Arm64Register.INVALID or Arm64Register.X30) || !barrier || !fenced || sp != 0
                        || registers[0] != Observed || Enumerable.Range(19, 12).Any(n => registers[n] != 100 + n)) return null;
                    return new(new NativeCallPrototype("il2cpp_codegen_atomic_compare_exchange", NativeAbiType.Pointer,
                        NativeAbiType.Pointer, NativeAbiType.Pointer, NativeAbiType.Pointer), evidence, NativeHelperKind.AtomicCompareExchange)
                        { AtomicAccessBytes = 8, Dependencies = dependencies,
                            AtomicEffects = new(0, 1, 2, 8, NativeAtomicOrdering.SequentiallyConsistent, true) };
                default: return null;
            }
        }
        return null;
    }

    // Both CPU-feature paths must implement the same 64-bit acquire/release CAS.
    // No standalone managed summary: the enclosing proof still requires its full fence and GC barrier.
    internal static NativeHelperSummary? AcquireReleaseSummary(IReadOnlyList<Arm64Instruction> body, Func<ulong, uint?>? readWord = null)
        => AcquireReleaseCas(body, readWord) is { } evidence ? new NativeHelperSummary(
            new NativeCallPrototype("native_atomic_compare_exchange_acq_rel", NativeAbiType.Pointer,
                NativeAbiType.Pointer, NativeAbiType.Pointer, NativeAbiType.Pointer), evidence, NativeHelperKind.AtomicAcquireRelease)
            { AtomicAccessBytes = 8, AtomicEffects = new(2, 1, 0, 8, NativeAtomicOrdering.AcquireRelease, false) } : null;

    internal static IReadOnlyList<ulong>? AcquireReleaseCas(IReadOnlyList<Arm64Instruction> b, Func<ulong, uint?>? readWord = null)
    {
        if (b.Count == 0) return null;
        var start = b[0].Mnemonic is Arm64Mnemonic.BTI or Arm64Mnemonic.BTI_C or Arm64Mnemonic.BTI_JC ? 1 : 0;
        var count = start + 12;
        if (b.Count < count || Enumerable.Range(0, count).Any(n => b[n].Address != b[0].Address + (ulong)n * 4)) return null;
        var page = b[start]; var flag = b[start + 1]; var choose = b[start + 2]; var cas = b[start + 3];
        var save = b[start + 5]; var load = b[start + 6]; var cmp = b[start + 7]; var mismatch = b[start + 8];
        var store = b[start + 9]; var retry = b[start + 10]; var ret = b[start + 11];
        var scratch = X(page.Op0Reg); var bit = W(flag.Op0Reg); var expected = X(save.Op0Reg); var status = W(store.Op0Reg);
        if (page.Mnemonic != Arm64Mnemonic.ADRP || scratch is < 3 or > 17 || bit is < 3 or > 17
            || flag.Mnemonic != Arm64Mnemonic.LDRB || flag.MemBase != page.Op0Reg || !PlainAddress(flag)
            || choose.Mnemonic != Arm64Mnemonic.CBZ || choose.Op0Reg != flag.Op0Reg || Branch(choose) != save.Address
            || !IsCasal(cas, readWord) || !Returns(b[start + 4])
            || save.Mnemonic != Arm64Mnemonic.MOV || save.Op1Kind != Arm64OperandKind.Register || save.Op1Reg != Arm64Register.X0
            || save.Op2Kind != Arm64OperandKind.None || expected is < 3 or > 17
            || load.Mnemonic != Arm64Mnemonic.LDAXR || load.Op0Reg != Arm64Register.X0 || load.MemBase != Arm64Register.X2
            || load.MemOffset != 0 || !PlainAddress(load)
            || cmp.Mnemonic != Arm64Mnemonic.CMP || cmp.Op0Reg != Arm64Register.X0 || cmp.Op1Reg != save.Op0Reg
            || cmp.Op1Kind != Arm64OperandKind.Register || cmp.Op2Kind != Arm64OperandKind.None
            || mismatch.Mnemonic != Arm64Mnemonic.B || mismatch.MnemonicConditionCode != Arm64ConditionCode.NE || mismatch.BranchTarget != ret.Address
            || store.Mnemonic != Arm64Mnemonic.STLXR || status is < 3 or > 17 || status == expected
            || store.Op1Reg != Arm64Register.X1 || store.MemBase != Arm64Register.X2 || store.MemOffset != 0 || !PlainAddress(store)
            || retry.Mnemonic != Arm64Mnemonic.CBNZ || retry.Op0Reg != store.Op0Reg || Branch(retry) != load.Address || !Returns(ret)) return null;
        return b.Take(count).Select(i => i.Address).ToArray();
    }
    private static bool IsCasal(Arm64Instruction i, Func<ulong, uint?>? readWord)
    {
        // Disarm currently labels this LSE encoding UNIMPLEMENTED. Verify its actual bits;
        // no inference from surrounding instructions can stand in for the atomic operation.
        if (readWord?.Invoke(i.Address) is { } word)
            return (word & 0xFFE0FC00U) == 0xC8E0FC00U && ((word >> 16) & 31) == 0
                && (word & 31) == 1 && ((word >> 5) & 31) == 2;
        return i.Mnemonic == Arm64Mnemonic.CASAL && i.Op0Reg == Arm64Register.X0 && i.Op1Reg == Arm64Register.X1
            && i.MemBase == Arm64Register.X2 && i.MemOffset == 0 && PlainAddress(i);
    }
    private static int X(Arm64Register r) => r is >= Arm64Register.X0 and <= Arm64Register.X31 ? r - Arm64Register.X0 : -1;
    private static int W(Arm64Register r) => r is >= Arm64Register.W0 and <= Arm64Register.W31 ? r - Arm64Register.W0 : -1;
    private static ulong Branch(Arm64Instruction i) => unchecked((ulong)((long)i.Address + i.Op1Imm));
    private static bool Returns(Arm64Instruction i) => i.Mnemonic == Arm64Mnemonic.RET && i.Op0Reg is Arm64Register.INVALID or Arm64Register.X30;
    private static bool PlainAddress(Arm64Instruction i) => i.MemIndexMode == Arm64MemoryIndexMode.Offset
        && i.MemAddendReg == Arm64Register.INVALID && i.MemExtendOrShiftAmount == 0
        && i.MemExtendType == Arm64ExtendType.NONE && i.MemShiftType == Arm64ShiftType.NONE;
}
