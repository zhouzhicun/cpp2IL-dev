using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.InstructionSets;

/// <summary>Bit-preserving vector operations expressed through explicit native word snapshots.</summary>
internal static class Arm64VectorBitLifter
{
    internal static bool TryLift(uint word, ulong address, MethodAnalysisContext context,
        Func<ulong, OpCode, List<IOperand>, Instruction> add)
    {
        var opcode = word & 0xBFE0FC00U;
        var select = opcode is 0x2EA01C00U or 0x2EE01C00U or 0x2E601C00U;
        var compare = opcode is 0x0E20E400U or 0x2E20E400U or 0x2EA0E400U;
        var convert = (word & 0x9FFFFC00U) == 0x0EA1B800U; // FCVTZS/FCVTZU .2S/.4S
        var widen = (word & 0x9F80FC00U) == 0x0F00A400U; // SSHLL/USHLL, including *2
        var cmode = (word >> 12) & 15U;
        // ORR/BIC modified-immediate forms read the old destination. The textual
        // immediate and shift are not two vector sources. Exclude MOVI/MVNI/FMOV.
        var logicalImmediate = (word & 0x9FF80C00U) == 0x0F000400U && cmode <= 11 && (cmode & 1) != 0;
        var encodedShift = (int)((word >> 16) & 127);
        if (widen && encodedShift is < 8 or >= 64) return false;
        if (!select && !compare && !convert && !widen && !logicalImmediate) return false;
        var t = context.AppContext.SystemTypes;
        var rd = word & 31; var rn = (word >> 5) & 31; var rm = (word >> 16) & 31;
        var quad = (word & 0x40000000U) != 0;
        var unsigned = (word & 0x20000000U) != 0;
        var sequence = 0;
        Register Fresh() => new(null, "VECTOR_BITS_" + sequence++);
        Instruction Emit(OpCode op, params IOperand[] operands) => add(address, op, operands.ToList());
        Register Extract(uint register, int lane, bool upper = false)
        {
            var result = Fresh();
            Emit(OpCode.ExtractIntegerWord, result, t.SystemUInt32Type,
                new Register(null, upper || lane >= 2 ? $"V{register}_H" : $"V{register}"), new Immediate(lane % 2 * 4));
            return result;
        }
        Register Floating(Register bits)
        {
            var integer = Fresh(); var result = Fresh();
            Emit(OpCode.Convert, integer, t.SystemInt32Type, bits);
            Emit(OpCode.BitCast, result, t.SystemSingleType, integer, t.SystemInt32Type);
            return result;
        }
        var halves = new[] { Fresh(), Fresh() };
        if (logicalImmediate)
        {
            var imm8 = ((word >> 16) & 7U) << 5 | ((word >> 5) & 31U);
            var mask = cmode < 8 ? imm8 << (int)((cmode >> 1) * 8)
                : imm8 << (int)(((cmode >> 1) & 1U) * 8);
            if (cmode >= 8) mask |= mask << 16;
            if (unsigned) mask = ~mask; // op=1 is BIC; op=0 is ORR.
            var count = quad ? 4 : 2;
            var inputs = Enumerable.Range(0, count).Select(i => Extract(rd, i)).ToArray();
            var results = Enumerable.Range(0, count).Select(_ => Fresh()).ToArray();
            for (var lane = 0; lane < count; lane++)
            {
                Emit(unsigned ? OpCode.And : OpCode.Or, results[lane], inputs[lane], new Immediate(mask)).IntegerArithmeticWidth = 32;
                Emit(OpCode.Convert, results[lane], t.SystemUInt64Type, results[lane], t.SystemUInt32Type);
            }
            for (var half = 0; half < count / 2; half++)
            {
                Emit(OpCode.ShiftLeft, halves[half], results[half * 2 + 1], new Immediate(32)).IntegerShiftWidth = 64;
                Emit(OpCode.Or, halves[half], halves[half], results[half * 2]).IntegerArithmeticWidth = 64;
            }
        }
        else if (widen)
        {
            var sourceSize = encodedShift >= 32 ? 32 : encodedShift >= 16 ? 16 : 8;
            var shift = encodedShift - sourceSize;
            var sourceWords = new[] { Extract(rn, 0, quad), Extract(rn, 1, quad) };
            var sourceType = sourceSize == 8 ? unsigned ? t.SystemByteType : t.SystemSByteType
                : sourceSize == 16 ? unsigned ? t.SystemUInt16Type : t.SystemInt16Type
                : unsigned ? t.SystemUInt32Type : t.SystemInt32Type;
            var targetSize = sourceSize * 2;
            for (var half = 0; half < 2; half++)
            {
                Emit(OpCode.Move, halves[half], new Immediate(0));
                for (var part = 0; part < 64 / targetSize; part++)
                {
                    var index = half * (64 / targetSize) + part;
                    var shifted = Fresh(); var narrow = Fresh(); var expanded = Fresh();
                    Emit(OpCode.ShiftRightUnsigned, shifted, sourceWords[index * sourceSize / 32], new Immediate(index * sourceSize % 32)).IntegerShiftWidth = 32;
                    Emit(OpCode.Convert, narrow, sourceType, shifted);
                    Emit(OpCode.Convert, expanded, unsigned ? t.SystemUInt64Type : t.SystemInt64Type, narrow, sourceType);
                    if (shift != 0) Emit(OpCode.ShiftLeft, expanded, expanded, new Immediate(shift)).IntegerShiftWidth = 64;
                    if (targetSize < 64) Emit(OpCode.And, expanded, expanded, new Immediate((1L << targetSize) - 1)).IntegerArithmeticWidth = 64;
                    if (part != 0) Emit(OpCode.ShiftLeft, expanded, expanded, new Immediate(part * targetSize)).IntegerShiftWidth = 64;
                    Emit(OpCode.Or, halves[half], halves[half], expanded).IntegerArithmeticWidth = 64;
                }
            }
        }
        else
        {
            var count = quad ? 4 : 2;
            var a = Enumerable.Range(0, count).Select(i => Extract(rn, i)).ToArray();
            var b = select || compare ? Enumerable.Range(0, count).Select(i => Extract(rm, i)).ToArray() : [];
            var d = select ? Enumerable.Range(0, count).Select(i => Extract(rd, i)).ToArray() : [];
            var result = Enumerable.Range(0, count).Select(_ => Fresh()).ToArray();
            for (var lane = 0; lane < count; lane++)
            {
                if (convert)
                    Emit(OpCode.FloatToInteger, result[lane], unsigned ? t.SystemUInt32Type : t.SystemInt32Type,
                        Floating(a[lane]), t.SystemSingleType, new Immediate(0), new Immediate(0));
                else if (compare)
                {
                    Emit(opcode == 0x0E20E400U ? OpCode.CheckEqual : opcode == 0x2E20E400U ? OpCode.CheckGreaterOrEqual : OpCode.CheckGreater,
                        result[lane], Floating(a[lane]), Floating(b[lane]));
                    Emit(OpCode.Negate, result[lane], result[lane]).IntegerArithmeticWidth = 32;
                }
                else
                {
                    var mask = opcode == 0x2E601C00U ? d[lane] : b[lane];
                    var setValue = opcode == 0x2EE01C00U ? d[lane] : a[lane];
                    var clearValue = opcode == 0x2E601C00U ? b[lane] : opcode == 0x2EE01C00U ? a[lane] : d[lane];
                    var inverse = Fresh(); var set = Fresh(); var clear = Fresh();
                    Emit(OpCode.Xor, inverse, mask, new Immediate(-1)).IntegerArithmeticWidth = 32;
                    Emit(OpCode.And, set, setValue, mask).IntegerArithmeticWidth = 32;
                    Emit(OpCode.And, clear, clearValue, inverse).IntegerArithmeticWidth = 32;
                    Emit(OpCode.Or, result[lane], set, clear).IntegerArithmeticWidth = 32;
                }
                Emit(OpCode.Convert, result[lane], t.SystemUInt32Type, result[lane]);
                Emit(OpCode.Convert, result[lane], t.SystemUInt64Type, result[lane], t.SystemUInt32Type);
            }
            for (var half = 0; half < count / 2; half++)
            {
                Emit(OpCode.ShiftLeft, halves[half], result[half * 2 + 1], new Immediate(32)).IntegerShiftWidth = 64;
                Emit(OpCode.Or, halves[half], halves[half], result[half * 2]).IntegerArithmeticWidth = 64;
            }
        }
        Emit(OpCode.Move, new Register(null, $"V{rd}"), halves[0]);
        Emit(OpCode.Move, new Register(null, $"V{rd}_L"), halves[0]);
        Emit(OpCode.Move, new Register(null, $"V{rd}_H"), widen || quad ? halves[1] : new Immediate(0));
        return true;
    }
}
