using System;
using System.Collections.Generic;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.InstructionSets;

/// <summary>Prove that no reachable path reads the incoming X0 before overwriting it.</summary>
internal static class Arm64UnusedReceiver
{
    public static bool IsUnused(MethodAnalysisContext method, bool loadRaw = false)
    {
        if (method.AppContext.InstructionSet is not NewArmV8InstructionSet || method.IsStatic || method.UnderlyingPointer == 0) return false;
        // Calls can be visited before the callee's MethodDef. Loading bytes here
        // makes the proof independent of assembly/member analysis order.
        if (method.RawBytes.Length == 0 && loadRaw)
        {
            try { method.EnsureRawBytes(); }
            catch { return false; }
        }
        if (method.RawBytes.Length is 0 or > 16384) return false;
        // The receiver is incoming X0: use the same CFG, call summaries and
        // instruction effects as every other integer argument.
        return Arm64IncomingRegisterUse.IsUnused(method, 0);
    }

    internal static bool PrefixOverwritesX0(IEnumerable<Arm64Instruction> instructions)
    {
        foreach (var i in instructions)
        {
            // Explicitly supported, non-control-flow instructions with no implicit reads of X0.
            if (i.Mnemonic is not (Arm64Mnemonic.ADD or Arm64Mnemonic.SUB or Arm64Mnemonic.MOV or Arm64Mnemonic.MOVZ or Arm64Mnemonic.MOVN
                or Arm64Mnemonic.STP or Arm64Mnemonic.STR or Arm64Mnemonic.STUR or Arm64Mnemonic.LDR or Arm64Mnemonic.LDUR
                or Arm64Mnemonic.MOVI or Arm64Mnemonic.FMOV or Arm64Mnemonic.FMIN or Arm64Mnemonic.FMUL
                or Arm64Mnemonic.FCMP or Arm64Mnemonic.FCSEL or Arm64Mnemonic.FCVT or Arm64Mnemonic.NOP)) return false;
            if (IsX0(i.MemBase) || IsX0(i.MemAddendReg)
                || i.Op1Kind == Arm64OperandKind.Register && IsX0(i.Op1Reg)
                || i.Op2Kind == Arm64OperandKind.Register && IsX0(i.Op2Reg)
                || i.Op3Kind == Arm64OperandKind.Register && IsX0(i.Op3Reg)) return false;
            if (i.Op0Kind == Arm64OperandKind.Register && IsX0(i.Op0Reg))
                return i.Mnemonic is Arm64Mnemonic.ADD or Arm64Mnemonic.SUB or Arm64Mnemonic.MOV or Arm64Mnemonic.MOVZ or Arm64Mnemonic.MOVN
                    or Arm64Mnemonic.LDR or Arm64Mnemonic.LDUR or Arm64Mnemonic.FMOV;
        }
        return false;
    }

    internal static bool IncomingReceiverIsUnused(IReadOnlyList<Arm64Instruction> instructions, bool returnsInX0 = true,
        Func<ulong, bool>? clobbersBeforeRead = null, Func<int, IReadOnlyList<ulong>?>? jumpTargets = null)
    {
        var result = Arm64IncomingRegisterUse.Analyze(instructions, 0,
            target => clobbersBeforeRead?.Invoke(target) == true
                ? Arm64IncomingRegisterUse.Effect.UnreadKilled : Arm64IncomingRegisterUse.Effect.Unknown,
            jumpTargets == null ? null : (_, index) => jumpTargets(index));
        return result == Arm64IncomingRegisterUse.Effect.UnreadKilled
            || !returnsInX0 && result == Arm64IncomingRegisterUse.Effect.UnreadPreserved;
    }

    private static bool IsX0(Arm64Register register) => register is Arm64Register.X0 or Arm64Register.W0;
}
