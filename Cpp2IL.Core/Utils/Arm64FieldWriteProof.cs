using System;
using System.Collections.Generic;
using System.Linq;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

/// <summary>Complete leaf-wrapper proof: resolve the instance field address, then copy uint32 bytes.</summary>
internal static class Arm64FieldWriteProof
{
    internal static NativeHelperSummary? Describe(ulong address, Func<ulong, IReadOnlyList<Arm64Instruction>> read,
        Func<ulong, NativeHelperSummary?> resolve, Func<ulong, string?> import)
    {
        var b = read(address);
        if (b.Count != 10 || b.Where((i, n) => i.Address != address + (ulong)n * 4).Any()) return null;
        var data = b[2].Op0Reg; var count = b[1].Op0Reg;
        bool Saved(Arm64Register r) => r is >= Arm64Register.X19 and <= Arm64Register.X28;
        if (!Saved(data) || !Saved(count) || data == count
            || !Memory(b[0], Arm64Mnemonic.STR, Arm64Register.X30, -32, Arm64MemoryIndexMode.PreIndex)
            || !Memory(b[1], Arm64Mnemonic.STP, count, 16, Arm64MemoryIndexMode.Offset) || b[1].Op1Reg != data
            || !Move(b[2], data, Arm64Register.X2)
            || !Move(b[3], Arm64Register.W0 + (count - Arm64Register.X0), Arm64Register.W3)
            || b[4].Mnemonic != Arm64Mnemonic.BL
            || !Move(b[5], Arm64Register.X1, data) || !Move(b[6], Arm64Register.X2, count)
            || !Memory(b[7], Arm64Mnemonic.LDP, count, 16, Arm64MemoryIndexMode.Offset) || b[7].Op1Reg != data
            || !Memory(b[8], Arm64Mnemonic.LDR, Arm64Register.X30, 32, Arm64MemoryIndexMode.PostIndex)
            || b[9].Mnemonic != Arm64Mnemonic.B || b[9].MnemonicConditionCode is not (Arm64ConditionCode.NONE or Arm64ConditionCode.AL)
            || import(b[9].BranchTarget) != "memcpy"
            || resolve(b[4].BranchTarget) is not { Kind: NativeHelperKind.InstanceFieldAddress } field) return null;
        // The machine tail-call preserves memcpy's X0 result even when the SDK declaration is void.
        // Do not silently discard a caller that observes that address.
        return new(new("il2cpp_codegen_write_instance_field_data", NativeAbiType.Pointer,
            NativeAbiType.Pointer, NativeAbiType.Pointer, NativeAbiType.Pointer, NativeAbiType.Int32),
            b.Select(i => i.Address).Concat(field.EvidenceAddresses).Distinct().ToArray(), NativeHelperKind.InstanceFieldWrite)
        { Dependencies = [b[4].BranchTarget, b[9].BranchTarget] };
    }

    private static bool Move(Arm64Instruction i, Arm64Register to, Arm64Register from) => i.Mnemonic == Arm64Mnemonic.MOV
        && i.Op0Reg == to && i.Op1Kind == Arm64OperandKind.Register && i.Op1Reg == from && i.Op2Kind == Arm64OperandKind.None;
    private static bool Memory(Arm64Instruction i, Arm64Mnemonic op, Arm64Register value, long offset, Arm64MemoryIndexMode mode)
        => i.Mnemonic == op && i.Op0Reg == value && i.MemBase == Arm64Register.X31 && i.MemOffset == offset
            && i.MemIndexMode == mode && i.MemAddendReg == Arm64Register.INVALID;
}
