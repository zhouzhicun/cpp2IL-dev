using System.Collections.Generic;
using System.Linq;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.InstructionSets;

/// <summary>Proves that a register-pair argument is a complete, unchanged 16-byte memory value.</summary>
internal static class Arm64AggregateArgument
{
    internal static Arm64Instruction? FindLoad(List<Arm64Instruction> body, int callIndex, Arm64Register first)
    {
        if (first is < Arm64Register.X0 or > Arm64Register.X6) return null;
        var entries = new HashSet<ulong>();
        foreach (var insn in body)
        {
            if (insn.Mnemonic == Arm64Mnemonic.B) entries.Add(insn.BranchTarget);
            if (insn.Mnemonic == Arm64Mnemonic.BC) entries.Add(insn.Op0PcRelImm);
            if (insn.Mnemonic is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ) entries.Add(unchecked((ulong)((long)insn.Address + insn.Op1Imm)));
            if (insn.Mnemonic is Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ) entries.Add(unchecked((ulong)((long)insn.Address + insn.Op2Imm)));
        }
        var overwritten = new HashSet<Arm64Register>();
        for (var i = callIndex - 1; i >= 0 && i >= callIndex - 24; i--)
        {
            var insn = body[i];
            if (entries.Contains(body[i + 1].Address) || insn.Address + 4 != body[i + 1].Address) return null;
            if (insn.Mnemonic == Arm64Mnemonic.LDP && insn.Op0Reg == first && insn.Op1Reg == first + 1
                && insn.MemIndexMode == Arm64MemoryIndexMode.Offset && insn.MemAddendReg == Arm64Register.INVALID
                && insn.MemBase is >= Arm64Register.X0 and <= Arm64Register.X30
                && insn.MemBase != first && insn.MemBase != first + 1 && !overwritten.Contains(insn.MemBase))
                return insn;
            // No intervening calls/stores/atomics or unknown effects; only the common straight-line setup is accepted.
            if (insn.Mnemonic is not (Arm64Mnemonic.NOP or Arm64Mnemonic.MOV or Arm64Mnemonic.MOVZ or Arm64Mnemonic.MOVK
                or Arm64Mnemonic.ADR or Arm64Mnemonic.ADRP or Arm64Mnemonic.ADD or Arm64Mnemonic.SUB or Arm64Mnemonic.LDR)) return null;
            if (insn.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex) return null;
            if (Arm64CallPreanalysis.WritesFirst(insn))
            {
                var destination = Arm64CallPreanalysis.XAlias(insn.Op0Reg);
                if (destination == first || destination == first + 1) return null;
                overwritten.Add(destination);
            }
        }
        return null;
    }
}
