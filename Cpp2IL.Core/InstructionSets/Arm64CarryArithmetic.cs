using System;
using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.InstructionSets;

/// <summary>ARM AddWithCarry, also used by subtraction with inverted second operand.</summary>
internal static class Arm64CarryArithmetic
{
    internal static void Emit(IOperand destination, IOperand left, IOperand right, bool word, bool subtract,
        bool flags, ApplicationAnalysisContext app, Func<OpCode, List<IOperand>, Instruction> add)
    {
        var t = app.SystemTypes;
        var unsigned = word ? t.SystemUInt32Type : t.SystemUInt64Type;
        var signed = word ? t.SystemInt32Type : t.SystemInt64Type;
        var width = word ? 32 : 64;
        Register R(string name) => new(null, "CARRY_" + name);
        var a = R("A"); var b = R("B"); var carry = R("IN"); var first = R("FIRST"); var result = R("RESULT");
        add(OpCode.Convert, [a, unsigned, left]); add(OpCode.Convert, [b, unsigned, right]);
        add(OpCode.Convert, [carry, unsigned, new Register(null, "C")]);
        if (subtract) add(OpCode.Xor, [b, b, new Immediate(-1)]).IntegerArithmeticWidth = width;
        add(OpCode.Add, [first, a, b]).IntegerArithmeticWidth = width;
        add(OpCode.Convert, [first, unsigned, first]);
        add(OpCode.Add, [result, first, carry]).IntegerArithmeticWidth = width;
        add(OpCode.Convert, [result, unsigned, result]);
        if (flags)
        {
            var c1 = R("FIRST_OVERFLOW"); var c2 = R("SECOND_OVERFLOW");
            add(OpCode.CheckLessUnsigned, [c1, first, a]).IntegerComparisonWidth = width;
            add(OpCode.CheckLessUnsigned, [c2, result, first]).IntegerComparisonWidth = width;
            add(OpCode.Or, [new Register(null, "C"), c1, c2]);
            add(OpCode.CheckEqual, [new Register(null, "Z"), result, new Immediate(0)]).IntegerComparisonWidth = width;
            var signedResult = R("SIGNED_RESULT");
            add(OpCode.Convert, [signedResult, signed, result]);
            add(OpCode.CheckLess, [new Register(null, "N"), signedResult, new Immediate(0)]).IntegerComparisonWidth = width;
            var leftSign = R("LEFT_SIGN"); var rightSign = R("RIGHT_SIGN"); var overflow = R("OVERFLOW");
            add(OpCode.Xor, [leftSign, a, result]).IntegerArithmeticWidth = width;
            add(OpCode.Xor, [rightSign, b, result]).IntegerArithmeticWidth = width;
            add(OpCode.And, [overflow, leftSign, rightSign]).IntegerArithmeticWidth = width;
            add(OpCode.Convert, [overflow, signed, overflow]);
            add(OpCode.CheckLess, [new Register(null, "V"), overflow, new Immediate(0)]).IntegerComparisonWidth = width;
        }
        add(OpCode.Convert, [destination, unsigned, result]);
    }
}
