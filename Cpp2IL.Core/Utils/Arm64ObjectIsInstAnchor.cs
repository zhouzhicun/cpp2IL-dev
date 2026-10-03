using System;
using System.Collections.Generic;
using System.Linq;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

/// <summary>Extract IsInst only from the metadata-named RuntimeTypeHandle.IsInstanceOfType contract.</summary>
internal static class Arm64ObjectIsInstAnchor
{
    // The caller must supply complete, bounded function bodies, not a prefix extending into a neighbour.
    internal static ulong Find(ulong entry, Func<ulong, IReadOnlyList<Arm64Instruction>> read)
    {
        var seen = new HashSet<ulong>();
        for (var depth = 0; entry != 0 && depth < 5 && seen.Add(entry); depth++)
        {
            var body = read(entry);
            if (body.Count == 0 || body[0].Address != entry
                || body.Where((i, n) => i.Address != entry + (ulong)(4 * n)).Any()) return 0;
            if (body.Count == 1 && body[0].Mnemonic == Arm64Mnemonic.B
                && body[0].MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL)
            { entry = body[0].BranchTarget; continue; }
            return Describe(body);
        }
        return 0;
    }

    internal static ulong Describe(IReadOnlyList<Arm64Instruction> body)
    {
        if (body.Count != 12) return 0;
        var saved = body[2].Op0Reg;
        if (saved < Arm64Register.X19 || saved > Arm64Register.X28
            || !Pair(body[0], Arm64Mnemonic.STP, saved, -16, Arm64MemoryIndexMode.PreIndex)
            || body[1].Mnemonic != Arm64Mnemonic.LDR || body[1].Op0Reg != Arm64Register.X0
            || body[1].MemBase != Arm64Register.X0 || body[1].MemOffset <= 0 || body[1].MemOffset % 8 != 0
            || body[1].MemAddendReg != Arm64Register.INVALID || body[1].MemIndexMode != Arm64MemoryIndexMode.Offset
            || !Move(body[2], saved, Arm64Register.X1)
            || body[3].Mnemonic != Arm64Mnemonic.MOV || body[3].Op0Reg != Arm64Register.W1
            || body[3].Op1Kind != Arm64OperandKind.Immediate || body[3].Op1Imm != 1
            || body[4].Mnemonic != Arm64Mnemonic.BL || body[4].BranchTarget == 0
            || !Move(body[5], Arm64Register.X1, Arm64Register.X0)
            || !Move(body[6], Arm64Register.X0, saved)
            || body[7].Mnemonic != Arm64Mnemonic.BL || body[7].BranchTarget == 0
            || body[7].BranchTarget == body[4].BranchTarget
            || body[8].Mnemonic != Arm64Mnemonic.CMP || body[8].Op0Reg != Arm64Register.X0
            || body[8].Op1Kind != Arm64OperandKind.Immediate || body[8].Op1Imm != 0
            || body[9].Mnemonic != Arm64Mnemonic.CSET || body[9].Op0Reg != Arm64Register.W0
            || body[9].FinalOpConditionCode != Arm64ConditionCode.NE
            || !Pair(body[10], Arm64Mnemonic.LDP, saved, 16, Arm64MemoryIndexMode.PostIndex)
            || body[10].Op0Reg != body[0].Op0Reg || body[10].Op1Reg != body[0].Op1Reg
            || body[11].Mnemonic != Arm64Mnemonic.RET
            || body[11].Op0Kind != Arm64OperandKind.None && body[11].Op0Reg != Arm64Register.X30) return 0;
        // obj is preserved across Class::FromIl2CppType; its result supplies klass.
        // The second call's full pointer result is tested for null, and returned as bool.
        return body[7].BranchTarget;
    }

    private static bool Move(Arm64Instruction i, Arm64Register to, Arm64Register from)
        => i.Mnemonic == Arm64Mnemonic.MOV && i.Op0Reg == to && i.Op1Kind == Arm64OperandKind.Register
            && i.Op1Reg == from && i.Op2Kind == Arm64OperandKind.None;

    private static bool Pair(Arm64Instruction i, Arm64Mnemonic op, Arm64Register saved, long offset, Arm64MemoryIndexMode mode)
        => i.Mnemonic == op && (i.Op0Reg == saved && i.Op1Reg == Arm64Register.X30 || i.Op0Reg == Arm64Register.X30 && i.Op1Reg == saved)
            && i.MemBase == Arm64Register.X31 && i.MemOffset == offset && i.MemIndexMode == mode && i.MemAddendReg == Arm64Register.INVALID;
}
