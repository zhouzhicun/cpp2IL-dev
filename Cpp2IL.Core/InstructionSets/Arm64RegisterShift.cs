using System;
using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.InstructionSets;

internal static class Arm64RegisterShift
{
    public static bool TryDecode(Arm64Instruction instruction, int operandIndex, out Arm64ShiftType shift, out long amount)
    {
        var kind = operandIndex switch { 1 => instruction.Op2Kind, 2 => instruction.Op3Kind, _ => instruction.Op4Kind };
        amount = operandIndex switch { 1 => instruction.Op2Imm, 2 => instruction.Op3Imm, _ => instruction.Op4Imm };
        shift = operandIndex switch { 1 => instruction.Op2ShiftType, 2 => instruction.Op3ShiftType, _ => instruction.Op4ShiftType };
        if (shift == Arm64ShiftType.NONE)
            shift = instruction.FinalOpShiftType;
        if (shift == Arm64ShiftType.NONE && instruction.FinalOpExtendType != Arm64ExtendType.NONE)
            shift = Arm64ShiftType.LSL;
        return kind == Arm64OperandKind.Immediate && amount != 0 && shift != Arm64ShiftType.NONE;
    }

    public static IOperand Emit(IOperand value, IOperand amount, Arm64Register source, Arm64ShiftType shift,
        ApplicationAnalysisContext app, Action<OpCode, List<IOperand>> add)
    {
        var result = new Register(null, "TEMPSHIFT");
        // Left shifts already have a width-neutral ISIL representation used by address/stride recovery.
        // A numeric cast here would hide the affine address expression before its source is typed.
        if (shift == Arm64ShiftType.LSL)
        {
            add(OpCode.ShiftLeft, [result, value, amount]);
            return result;
        }
        var width = source is >= Arm64Register.W0 and <= Arm64Register.W31 ? 32 : 64;
        var signed = shift == Arm64ShiftType.ASR;
        var type = width == 32
            ? signed ? app.SystemTypes.SystemInt32Type : app.SystemTypes.SystemUInt32Type
            : signed ? app.SystemTypes.SystemInt64Type : app.SystemTypes.SystemUInt64Type;
        var input = new Register(null, "SHIFTINPUT");
        add(OpCode.Convert, [input, type, value]);
        if (shift == Arm64ShiftType.ROR)
        {
            var right = new Register(null, "SHIFTRIGHT");
            var left = new Register(null, "SHIFTLEFT");
            var complement = new Register(null, "SHIFTCOUNT");
            add(OpCode.ShiftRightUnsigned, [right, input, amount]);
            add(OpCode.Subtract, [complement, new Immediate(width), amount]);
            add(OpCode.ShiftLeft, [left, input, complement]);
            add(OpCode.Or, [result, right, left]);
            add(OpCode.Convert, [result, type, result]);
        }
        else
            add(shift == Arm64ShiftType.LSL ? OpCode.ShiftLeft : signed ? OpCode.ShiftRight : OpCode.ShiftRightUnsigned,
                [result, input, amount]);
        return result;
    }
}
