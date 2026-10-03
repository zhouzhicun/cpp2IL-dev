using System;
using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.InstructionSets;

internal static class Arm64ScalarBitOperations
{
    internal static void Emit(Arm64Mnemonic operation, bool word, IOperand destination, IOperand source,
        ApplicationAnalysisContext app, Action<OpCode, List<IOperand>> add)
    {
        var ordinal = 0;
        Register Fresh() => new(null, "SCALAR_BITS_" + ordinal++);
        var value = Fresh();
        add(OpCode.Convert, [value, word ? app.SystemTypes.SystemUInt32Type : app.SystemTypes.SystemUInt64Type, source]);
        if (word) add(OpCode.Convert, [value, app.SystemTypes.SystemUInt64Type, value, app.SystemTypes.SystemUInt32Type]);
        IOperand Binary(OpCode op, IOperand a, IOperand b)
        { var result = Fresh(); add(op, [result, a, b]); return result; }
        IOperand Shift(IOperand a, int n) => Binary(OpCode.ShiftRightUnsigned, a, new Immediate(n));
        IOperand Mask(IOperand a, ulong bits) => Binary(OpCode.And, a, new Immediate(unchecked((long)bits)));
        IOperand current = value;
        if (operation == Arm64Mnemonic.CLZ)
        {
            // Fill below the highest set bit, then count the set bits using SWAR.
            for (var shift = 1; shift < (word ? 32 : 64); shift *= 2)
                current = Binary(OpCode.Or, current, Shift(current, shift));
            current = Binary(OpCode.Subtract, current, Mask(Shift(current, 1), 0x5555555555555555UL));
            current = Binary(OpCode.Add, Mask(current, 0x3333333333333333UL), Mask(Shift(current, 2), 0x3333333333333333UL));
            current = Mask(Binary(OpCode.Add, current, Shift(current, 4)), 0x0F0F0F0F0F0F0F0FUL);
            foreach (var shift in new[] { 8, 16, 32 }) current = Binary(OpCode.Add, current, Shift(current, shift));
            current = Binary(OpCode.Subtract, new Immediate(word ? 32 : 64), Mask(current, 127));
        }
        else
        {
            var total = operation == Arm64Mnemonic.REV16 ? 16 : operation == Arm64Mnemonic.REV32 ? 32 : word ? 32 : 64;
            var start = operation == Arm64Mnemonic.RBIT ? 1 : 8;
            foreach (var (shift, mask) in new (int, ulong)[] {
                (1, 0x5555555555555555UL), (2, 0x3333333333333333UL), (4, 0x0F0F0F0F0F0F0F0FUL),
                (8, 0x00FF00FF00FF00FFUL), (16, 0x0000FFFF0000FFFFUL), (32, 0x00000000FFFFFFFFUL) })
                if (shift >= start && shift < total)
                    current = Binary(OpCode.Or, Binary(OpCode.ShiftLeft, Mask(current, mask), new Immediate(shift)), Mask(Shift(current, shift), mask));
        }
        add(OpCode.Convert, [destination, word ? app.SystemTypes.SystemUInt32Type : app.SystemTypes.SystemUInt64Type, current]);
    }
}
