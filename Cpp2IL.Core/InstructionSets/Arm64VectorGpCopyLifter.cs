using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.InstructionSets;

// General-register DUP and INS share the imm5 element-size encoding, but INS
// preserves every other bit whereas a 64-bit DUP clears the upper half.
internal static class Arm64VectorGpCopyLifter
{
    internal static bool TryLift(uint word, ulong address, MethodAnalysisContext context,
        Func<ulong, OpCode, List<IOperand>, Instruction> add)
    {
        var duplicate = (word & 0xBFE0FC00U) == 0x0E000C00U;
        var insert = (word & 0xFFE0FC00U) == 0x4E001C00U;
        if (!duplicate && !insert) return false;
        var imm5 = (word >> 16) & 31U;
        var size = BitOperations.TrailingZeroCount(imm5);
        var quad = (word & 0x40000000U) != 0;
        if (size > 3 || duplicate && size == 3 && !quad) return false;
        var bits = 8 << size;
        var index = (int)(imm5 >> (size + 1));
        var rd = word & 31U; var rn = (word >> 5) & 31U;
        var t = context.AppContext.SystemTypes; var sequence = 0;
        Register Fresh() => new(null, "VECTOR_GP_" + sequence++);
        Instruction Emit(OpCode op, params IOperand[] operands) => add(address, op, operands.ToList());
        var scalar = Fresh();
        IOperand source = rn == 31 ? new Immediate(0) : new Register(null, "X" + rn);
        var type = bits == 8 ? t.SystemByteType : bits == 16 ? t.SystemUInt16Type : bits == 32 ? t.SystemUInt32Type : t.SystemUInt64Type;
        // DUP/INS copy representations from W/X. Metadata can also give the shared
        // producer a floating consumer (e.g. MOV W8,#float.MaxValue; STR W8; DUP),
        // so a numeric Convert of that producer would corrupt its raw bits.
        Emit(OpCode.ExtractIntegerWord, scalar, t.SystemUInt32Type, source, new Immediate(0));
        if (bits == 64)
        {
            var upper = Fresh();
            Emit(OpCode.ExtractIntegerWord, upper, t.SystemUInt32Type, source, new Immediate(4));
            Emit(OpCode.Convert, scalar, t.SystemUInt64Type, scalar, t.SystemUInt32Type);
            Emit(OpCode.Convert, upper, t.SystemUInt64Type, upper, t.SystemUInt32Type);
            Emit(OpCode.ShiftLeft, upper, upper, new Immediate(32)).IntegerShiftWidth = 64;
            Emit(OpCode.Or, scalar, scalar, upper).IntegerArithmeticWidth = 64;
        }
        else
        {
            Emit(OpCode.Convert, scalar, type, scalar, t.SystemUInt32Type);
            Emit(OpCode.Convert, scalar, t.SystemUInt64Type, scalar, type);
        }
        var result = Fresh();
        if (duplicate)
        {
            Emit(OpCode.Move, result, scalar);
            for (var shift = bits; shift < 64; shift += bits)
            {
                var part = Fresh();
                Emit(OpCode.ShiftLeft, part, scalar, new Immediate(shift)).IntegerShiftWidth = 64;
                Emit(OpCode.Or, result, result, part).IntegerArithmeticWidth = 64;
            }
            Emit(OpCode.Move, new Register(null, $"V{rd}"), result);
            Emit(OpCode.Move, new Register(null, $"V{rd}_L"), result);
            Emit(OpCode.Move, new Register(null, $"V{rd}_H"), quad ? result : new Immediate(0));
        }
        else
        {
            var high = index * bits >= 64;
            var half = new Register(null, high ? $"V{rd}_H" : $"V{rd}");
            if (bits == 64) Emit(OpCode.Move, result, scalar);
            else
            {
                var low = Fresh(); var upper = Fresh();
                Emit(OpCode.ExtractIntegerWord, low, t.SystemUInt32Type, half, new Immediate(0));
                Emit(OpCode.ExtractIntegerWord, upper, t.SystemUInt32Type, half, new Immediate(4));
                Emit(OpCode.Convert, low, t.SystemUInt64Type, low, t.SystemUInt32Type);
                Emit(OpCode.Convert, upper, t.SystemUInt64Type, upper, t.SystemUInt32Type);
                Emit(OpCode.ShiftLeft, upper, upper, new Immediate(32)).IntegerShiftWidth = 64;
                Emit(OpCode.Or, result, upper, low).IntegerArithmeticWidth = 64;
                var shift = index * bits % 64;
                var mask = ((1UL << bits) - 1) << shift;
                Emit(OpCode.And, result, result, new Immediate(unchecked((long)~mask))).IntegerArithmeticWidth = 64;
                Emit(OpCode.ShiftLeft, scalar, scalar, new Immediate(shift)).IntegerShiftWidth = 64;
                Emit(OpCode.Or, result, result, scalar).IntegerArithmeticWidth = 64;
            }
            Emit(OpCode.Move, half, result);
            Emit(OpCode.Move, new Register(null, $"V{rd}_L"), high ? new Register(null, $"V{rd}") : result);
        }
        return true;
    }
}
