using System;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

/// <summary>Prove the complete guarded tail call, including the untouched class argument and return address.</summary>
internal static class Arm64GuardedClassInit
{
    internal static ulong Target(Arm64Instruction load, Arm64Instruction test, Arm64Instruction third,
        Arm64Instruction fourth, long finishedOffset, Func<ulong, bool> isClassInitializer)
    {
        if (test.Address != load.Address + 4 || third.Address != load.Address + 8 || fourth.Address != load.Address + 12
            || load.Mnemonic != Arm64Mnemonic.LDR || load.Op0Reg is < Arm64Register.W1 or > Arm64Register.W17
            || load.MemBase != Arm64Register.X0 || load.MemOffset != finishedOffset
            || load.MemIndexMode != Arm64MemoryIndexMode.Offset || load.MemAddendReg != Arm64Register.INVALID
            || test.Op0Reg != load.Op0Reg) return 0;
        Arm64Instruction tail, ret;
        if (test.Mnemonic == Arm64Mnemonic.CBZ && unchecked((ulong)((long)test.Address + test.Op1Imm)) == fourth.Address) { ret = third; tail = fourth; }
        else if (test.Mnemonic == Arm64Mnemonic.CBNZ && unchecked((ulong)((long)test.Address + test.Op1Imm)) == fourth.Address) { tail = third; ret = fourth; }
        else return 0;
        return ret.Mnemonic == Arm64Mnemonic.RET && ret.Op0Reg is Arm64Register.X30 or Arm64Register.INVALID
            && tail.Mnemonic == Arm64Mnemonic.B && tail.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL
            && tail.BranchTarget != 0 && isClassInitializer(tail.BranchTarget) ? tail.BranchTarget : 0;
    }
}
