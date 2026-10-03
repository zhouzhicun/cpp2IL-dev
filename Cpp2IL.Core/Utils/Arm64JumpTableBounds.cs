using System;
using System.Collections.Generic;
using System.Linq;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

/// <summary>Stricter evidence for transformations that require every indirect branch target, rather than a boundary hint.</summary>
internal static class Arm64JumpTableBounds
{
    internal static bool IsProven(IReadOnlyList<Arm64Instruction> body, int branchIndex, int compareIndex, int guardIndex,
        int loadIndex, int addIndex, int count, ulong tableAddress, ulong baseAddress)
    {
        if (compareIndex < 0 || compareIndex >= guardIndex || guardIndex >= loadIndex || loadIndex >= addIndex
            || addIndex >= branchIndex || branchIndex >= body.Count || count <= 0) return false;
        var compare = body[compareIndex];
        var guard = body[guardIndex];
        var load = body[loadIndex];
        var add = body[addIndex];
        if (compare.Mnemonic != Arm64Mnemonic.CMP || compare.Op1Kind != Arm64OperandKind.Immediate
            || compare.Op1Imm < 0 || compare.Op1Imm > int.MaxValue - 1
            || guard.Mnemonic != Arm64Mnemonic.B
            || guard.BranchTarget > compare.Address && guard.BranchTarget <= body[branchIndex].Address) return false;
        // Signed upper bounds alone do not exclude negative indices. Only the in-range fallthrough is accepted here.
        var expected = guard.MnemonicConditionCode switch
        {
            Arm64ConditionCode.HI => compare.Op1Imm + 1,
            Arm64ConditionCode.CS => compare.Op1Imm,
            _ => -1,
        };
        if (count != expected) return false;

        // No branch may enter after the comparison. Other unresolved indirect jumps could also bypass the guard.
        for (var i = 0; i < body.Count; i++)
        {
            if (i == branchIndex) continue;
            var instruction = body[i];
            if (instruction.Mnemonic == Arm64Mnemonic.BR) return false;
            var target = instruction.Mnemonic switch
            {
                Arm64Mnemonic.B or Arm64Mnemonic.BL => instruction.BranchTarget,
                Arm64Mnemonic.BC => instruction.Op0PcRelImm,
                Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ => (ulong)((long)instruction.Address + instruction.Op1Imm),
                Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ => (ulong)((long)instruction.Address + instruction.Op2Imm),
                _ => 0UL,
            };
            if (target > compare.Address && target <= body[branchIndex].Address) return false;
        }
        // A straight-line region preserves the range flags and makes the local address definitions dominating.
        // Calls, stores, writeback loads, flag writes and unknown instructions require a stronger analysis.
        for (var i = compareIndex + 1; i < branchIndex; i++)
        {
            if (i == guardIndex) continue;
            var instruction = body[i];
            if (instruction.Mnemonic is not (Arm64Mnemonic.NOP or Arm64Mnemonic.ADR or Arm64Mnemonic.ADRP
                or Arm64Mnemonic.MOV or Arm64Mnemonic.ADD or Arm64Mnemonic.LDR or Arm64Mnemonic.LDRB
                or Arm64Mnemonic.LDRH or Arm64Mnemonic.LDRSW or Arm64Mnemonic.LDRSB or Arm64Mnemonic.LDRSH
                or Arm64Mnemonic.UBFX or Arm64Mnemonic.SBFX or Arm64Mnemonic.UXTB or Arm64Mnemonic.UXTH
                or Arm64Mnemonic.SXTB or Arm64Mnemonic.SXTH)) return false;
            if (instruction.MemBase != Arm64Register.INVALID && instruction.MemIndexMode != Arm64MemoryIndexMode.Offset) return false;
        }

        var index = Arm64FunctionBoundaryProber.RegisterNumber(load.MemAddendReg);
        // A W comparison says nothing about the upper half of the corresponding X register.
        var fullWidth = !Word(compare.Op0Reg);
        for (var i = loadIndex - 1; i > compareIndex; i--)
        {
            if (i == guardIndex) continue;
            var instruction = body[i];
            if (instruction.Op0Kind != Arm64OperandKind.Register
                || Arm64FunctionBoundaryProber.RegisterNumber(instruction.Op0Reg) != index) continue;
            if (instruction.Mnemonic != Arm64Mnemonic.MOV || instruction.Op1Kind != Arm64OperandKind.Register) return false;
            fullWidth |= Word(instruction.Op0Reg);
            index = Arm64FunctionBoundaryProber.RegisterNumber(instruction.Op1Reg);
        }
        fullWidth |= UpperHalfClearedBeforeCompare(body, compareIndex, index);
        if (!fullWidth || index != Arm64FunctionBoundaryProber.RegisterNumber(compare.Op0Reg) || index is < 0 or >= 31
            || load.MemOffset != 0) return false;
        var entrySize = load.Mnemonic switch
        {
            Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRSB => 1,
            Arm64Mnemonic.LDRH or Arm64Mnemonic.LDRSH => 2,
            Arm64Mnemonic.LDRSW => 4,
            Arm64Mnemonic.LDR when Word(load.Op0Reg) => 4,
            _ => 0,
        };
        if (entrySize == 0 || (1 << load.MemExtendOrShiftAmount) != entrySize
            || load.Mnemonic is Arm64Mnemonic.LDRSB or Arm64Mnemonic.LDRSH && Word(load.Op0Reg)) return false;
        if (LocalAddress(load.MemBase, loadIndex, 0) != tableAddress || LocalAddress(add.Op1Reg, addIndex, 0) != baseAddress) return false;
        // The loaded entry must reach the address addition unchanged; so must the resulting branch address.
        if (add.Mnemonic != Arm64Mnemonic.ADD || Word(add.Op0Reg) || Word(add.Op1Reg)
            || add.Op2Kind != Arm64OperandKind.Register
            || Arm64FunctionBoundaryProber.RegisterNumber(add.Op2Reg) != Arm64FunctionBoundaryProber.RegisterNumber(load.Op0Reg)
            || add.FinalOpExtendType != Arm64ExtendType.NONE
            || add.FinalOpShiftType is not (Arm64ShiftType.NONE or Arm64ShiftType.LSL)
            || add.Op3ShiftType is not (Arm64ShiftType.NONE or Arm64ShiftType.LSL)) return false;
        for (var i = loadIndex + 1; i < addIndex; i++)
            if (Writes(body[i], load.Op0Reg)) return false;
        for (var i = addIndex + 1; i < branchIndex; i++)
            if (Writes(body[i], add.Op0Reg)) return false;
        return body[branchIndex].Mnemonic == Arm64Mnemonic.BR && body[branchIndex].Op0Reg == add.Op0Reg;

        ulong? LocalAddress(Arm64Register register, int before, int depth)
        {
            if (depth > 8 || Word(register)) return null;
            for (var i = before - 1; i > guardIndex; i--)
            {
                var instruction = body[i];
                if (!Writes(instruction, register)) continue;
                if (Word(instruction.Op0Reg)) return null;
                if (instruction.Mnemonic == Arm64Mnemonic.ADR) return (ulong)((long)instruction.Address + instruction.Op1Imm);
                if (instruction.Mnemonic == Arm64Mnemonic.ADRP) return (ulong)((long)(instruction.Address & ~0xFFFUL) + instruction.Op1Imm);
                if (instruction.Mnemonic == Arm64Mnemonic.MOV && instruction.Op1Kind == Arm64OperandKind.Register)
                    return LocalAddress(instruction.Op1Reg, i, depth + 1);
                if (instruction.Mnemonic == Arm64Mnemonic.ADD && instruction.Op2Kind == Arm64OperandKind.Immediate
                    && instruction.Op3Imm == 0 && LocalAddress(instruction.Op1Reg, i, depth + 1) is { } inner)
                    return inner + (ulong)instruction.Op2Imm;
                return null;
            }
            return null;
        }
    }

    private static bool UpperHalfClearedBeforeCompare(IReadOnlyList<Arm64Instruction> body, int compareIndex, int register)
    {
        for (var i = compareIndex - 1; i >= 0; i--)
        {
            var instruction = body[i];
            if (instruction.Mnemonic is not (Arm64Mnemonic.NOP or Arm64Mnemonic.MOV or Arm64Mnemonic.MOVZ or Arm64Mnemonic.MOVN
                or Arm64Mnemonic.ADD or Arm64Mnemonic.SUB or Arm64Mnemonic.AND or Arm64Mnemonic.ORR or Arm64Mnemonic.EOR
                or Arm64Mnemonic.LDR or Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH or Arm64Mnemonic.LDUR or Arm64Mnemonic.LDP
                or Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.STUR or Arm64Mnemonic.STP
                or Arm64Mnemonic.UBFX or Arm64Mnemonic.SBFX or Arm64Mnemonic.UXTB or Arm64Mnemonic.UXTH)) return false;
            if (Arm64FunctionBoundaryProber.RegisterNumber(instruction.MemBase) == register
                && instruction.MemIndexMode != Arm64MemoryIndexMode.Offset) return false;
            var written = instruction.Mnemonic == Arm64Mnemonic.LDP && Arm64FunctionBoundaryProber.RegisterNumber(instruction.Op1Reg) == register
                ? instruction.Op1Reg : instruction.Op0Reg;
            if (instruction.Op0Kind != Arm64OperandKind.Register || Arm64FunctionBoundaryProber.RegisterNumber(written) != register) continue;
            if (!Word(written) || instruction.Mnemonic is not (Arm64Mnemonic.MOV or Arm64Mnemonic.MOVZ or Arm64Mnemonic.MOVN
                or Arm64Mnemonic.ADD or Arm64Mnemonic.SUB or Arm64Mnemonic.AND or Arm64Mnemonic.ORR or Arm64Mnemonic.EOR
                or Arm64Mnemonic.LDR or Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH or Arm64Mnemonic.LDUR or Arm64Mnemonic.LDP
                or Arm64Mnemonic.UBFX or Arm64Mnemonic.SBFX or Arm64Mnemonic.UXTB or Arm64Mnemonic.UXTH)) return false;
            // A branch directly to CMP could bypass this W write. Entry at the write itself is safe.
            return !body.Any(candidate =>
            {
                var target = candidate.Mnemonic switch
                {
                    Arm64Mnemonic.B or Arm64Mnemonic.BL => candidate.BranchTarget,
                    Arm64Mnemonic.BC => candidate.Op0PcRelImm,
                    Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ => (ulong)((long)candidate.Address + candidate.Op1Imm),
                    Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ => (ulong)((long)candidate.Address + candidate.Op2Imm),
                    _ => 0UL,
                };
                return target > instruction.Address && target <= body[compareIndex].Address;
            });
        }
        return false;
    }

    private static bool Word(Arm64Register register) => register is >= Arm64Register.W0 and <= Arm64Register.W31;
    private static bool Writes(Arm64Instruction instruction, Arm64Register register) => instruction.Op0Kind == Arm64OperandKind.Register
        && Arm64FunctionBoundaryProber.RegisterNumber(instruction.Op0Reg) == Arm64FunctionBoundaryProber.RegisterNumber(register);
}
