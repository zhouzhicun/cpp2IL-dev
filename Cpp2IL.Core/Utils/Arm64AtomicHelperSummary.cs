using System;
using System.Collections.Generic;
using System.Linq;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

// Proves the reference CAS wrapper, including both exits of the exclusive retry loop and the GC barrier.
// Addresses and temporary registers come from the body; no managed accessor names or field offsets are used.
internal static class Arm64AtomicHelperSummary
{
    internal static NativeHelperSummary? Describe(IReadOnlyList<Arm64Instruction> b, Func<ulong, string?> name)
    {
        if (Arm64ExclusiveCompareExchangeProbe.Describe(b) is { } proof)
        {
            var valueAbi = proof.AccessBytes == 4 ? NativeAbiType.Int32 : NativeAbiType.Pointer;
            return new(new NativeCallPrototype("il2cpp_codegen_atomic_compare_exchange", valueAbi,
                NativeAbiType.Pointer, valueAbi, valueAbi), proof.EvidenceAddresses, NativeHelperKind.AtomicCompareExchange)
                { AtomicAccessBytes = proof.AccessBytes };
        }
        if (DescribeLeafReferenceExchange(b) is { } leaf) return leaf;
        if (b.Count < 17 || Enumerable.Range(0, 17).Any(i => b[i].Address != b[0].Address + (ulong)(4 * i))) return null;
        var saved = b[0].Op1Reg;
        var observed = b[1].Op0Reg;
        var status = b[4].Op0Reg;
        if (saved is < Arm64Register.X19 or > Arm64Register.X28 || observed is < Arm64Register.X3 or > Arm64Register.X17
            || status is < Arm64Register.W3 or > Arm64Register.W17 || (int)status - (int)Arm64Register.W0 == (int)observed - (int)Arm64Register.X0)
            return null;
        if (!Memory(b[0], Arm64Mnemonic.STP, Arm64Register.X30, Arm64Register.X31, -16, Arm64MemoryIndexMode.PreIndex)
            || !Memory(b[1], Arm64Mnemonic.LDAXR, observed, Arm64Register.X0)
            || !Registers(b[2], Arm64Mnemonic.CMP, observed, Arm64Register.X2)
            || b[3].Mnemonic != Arm64Mnemonic.B || b[3].MnemonicConditionCode != Arm64ConditionCode.NE || b[3].BranchTarget != b[8].Address
            || !Memory(b[4], Arm64Mnemonic.STLXR, status, Arm64Register.X0) || b[4].Op1Reg != Arm64Register.X1
            || b[5].Mnemonic != Arm64Mnemonic.CBNZ || b[5].Op0Reg != status || unchecked((ulong)((long)b[5].Address + b[5].Op1Imm)) != b[1].Address
            || !Immediate(b[6], Arm64Mnemonic.MOV, status, 1)
            || b[7].Mnemonic != Arm64Mnemonic.B || b[7].MnemonicConditionCode is not (Arm64ConditionCode.NONE or Arm64ConditionCode.AL) || b[7].BranchTarget != b[10].Address
            || b[8].Mnemonic != Arm64Mnemonic.CLREX
            || !Registers(b[9], Arm64Mnemonic.MOV, status, Arm64Register.W31)
            || !Arm64ExclusiveCompareExchangeProbe.IsFullFence(b[10])
            || !Immediate(b[11], Arm64Mnemonic.CMP, status, 0)
            || b[12].Mnemonic != Arm64Mnemonic.CSEL || b[12].Op0Reg != saved || b[12].Op1Reg != Arm64Register.X2
            || b[12].Op2Reg != observed || b[12].FinalOpConditionCode != Arm64ConditionCode.NE
            || b[13].Mnemonic != Arm64Mnemonic.BL
            || !Registers(b[14], Arm64Mnemonic.MOV, Arm64Register.X0, saved)
            || !Memory(b[15], Arm64Mnemonic.LDP, Arm64Register.X30, Arm64Register.X31, 16, Arm64MemoryIndexMode.PostIndex) || b[15].Op1Reg != saved
            || b[16].Mnemonic != Arm64Mnemonic.RET || b[16].Op0Reg is not (Arm64Register.INVALID or Arm64Register.X30)) return null;
        var barrier = name(b[13].BranchTarget);
        if (barrier is not ("il2cpp_codegen_write_barrier" or "thunk(il2cpp_codegen_write_barrier)")) return null;
        return new(new NativeCallPrototype("il2cpp_codegen_atomic_compare_exchange", NativeAbiType.Pointer,
            NativeAbiType.Pointer, NativeAbiType.Pointer, NativeAbiType.Pointer), b.Take(17).Select(i => i.Address).Append(b[13].BranchTarget).ToArray(), NativeHelperKind.AtomicCompareExchange)
            { AtomicAccessBytes = 8 };
    }

    // Unity also emits a leaf compare-exchange without a separate write-barrier call.
    // The load-exclusive/retry loop, failure exit, barrier, and returned previous value
    // must all match before assigning it the managed CompareExchange signature.
    private static NativeHelperSummary? DescribeLeafReferenceExchange(IReadOnlyList<Arm64Instruction> b)
    {
        if (b.Count < 13 || Enumerable.Range(0, 13).Any(i => b[i].Address != b[0].Address + (ulong)(4 * i))) return null;
        var observed = b[0].Op0Reg;
        var status = b[3].Op0Reg;
        if (observed is < Arm64Register.X8 or > Arm64Register.X17
            || status is < Arm64Register.W8 or > Arm64Register.W17
            || (int)status - (int)Arm64Register.W0 == (int)observed - (int)Arm64Register.X0
            || !Memory(b[0], Arm64Mnemonic.LDAXR, observed, Arm64Register.X0)
            || !Registers(b[1], Arm64Mnemonic.CMP, observed, Arm64Register.X2)
            || b[2].Mnemonic != Arm64Mnemonic.B || b[2].MnemonicConditionCode != Arm64ConditionCode.NE || b[2].BranchTarget != b[7].Address
            || !Memory(b[3], Arm64Mnemonic.STLXR, status, Arm64Register.X0) || b[3].Op1Reg != Arm64Register.X1
            || b[4].Mnemonic != Arm64Mnemonic.CBNZ || b[4].Op0Reg != status || unchecked((ulong)((long)b[4].Address + b[4].Op1Imm)) != b[0].Address
            || !Immediate(b[5], Arm64Mnemonic.MOV, status, 1)
            || b[6].Mnemonic != Arm64Mnemonic.B || b[6].MnemonicConditionCode is not (Arm64ConditionCode.NONE or Arm64ConditionCode.AL) || b[6].BranchTarget != b[9].Address
            || b[7].Mnemonic != Arm64Mnemonic.CLREX
            || !Registers(b[8], Arm64Mnemonic.MOV, status, Arm64Register.W31)
            || !Arm64ExclusiveCompareExchangeProbe.IsFullFence(b[9])
            || !Immediate(b[10], Arm64Mnemonic.CMP, status, 0)
            || b[11].Mnemonic != Arm64Mnemonic.CSEL || b[11].Op0Reg != Arm64Register.X0
            || b[11].Op1Reg != Arm64Register.X2 || b[11].Op2Reg != observed || b[11].FinalOpConditionCode != Arm64ConditionCode.NE
            || b[12].Mnemonic != Arm64Mnemonic.RET || b[12].Op0Reg is not (Arm64Register.INVALID or Arm64Register.X30)) return null;
        return new(new NativeCallPrototype("il2cpp_codegen_atomic_compare_exchange", NativeAbiType.Pointer,
            NativeAbiType.Pointer, NativeAbiType.Pointer, NativeAbiType.Pointer), b.Take(13).Select(i => i.Address).ToArray(), NativeHelperKind.AtomicCompareExchange)
            { AtomicAccessBytes = 8 };
    }

    private static bool Memory(Arm64Instruction i, Arm64Mnemonic op, Arm64Register value, Arm64Register basis,
        long offset = 0, Arm64MemoryIndexMode mode = Arm64MemoryIndexMode.Offset) => i.Mnemonic == op && i.Op0Reg == value
        && i.MemBase == basis && i.MemOffset == offset && i.MemIndexMode == mode && i.MemAddendReg == Arm64Register.INVALID;
    private static bool Registers(Arm64Instruction i, Arm64Mnemonic op, Arm64Register first, Arm64Register second)
        => i.Mnemonic == op && i.Op0Reg == first && i.Op1Kind == Arm64OperandKind.Register && i.Op1Reg == second && i.Op2Kind == Arm64OperandKind.None;
    private static bool Immediate(Arm64Instruction i, Arm64Mnemonic op, Arm64Register first, long value)
        => i.Mnemonic == op && i.Op0Reg == first && i.Op1Kind == Arm64OperandKind.Immediate && i.Op1Imm == value && i.Op2Kind == Arm64OperandKind.None;
}
