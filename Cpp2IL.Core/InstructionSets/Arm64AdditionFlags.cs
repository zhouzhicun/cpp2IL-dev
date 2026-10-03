using System;
using System.Collections.Generic;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.InstructionSets;

/// <summary>Finite-width addition NZCV, computed before a destination can overwrite either input.</summary>
internal static class Arm64AdditionFlags
{
    internal static void Emit(IOperand left, IOperand right, int width, Func<OpCode, List<IOperand>, Instruction> add)
    {
        var sum = new Register(null, "ADDFLAG_SUM");
        var changedLeft = new Register(null, "ADDFLAG_LEFT");
        var changedRight = new Register(null, "ADDFLAG_RIGHT");
        var overflow = new Register(null, "ADDFLAG_OVERFLOW");
        add(OpCode.Add, [sum, left, right]).IntegerArithmeticWidth = width;
        add(OpCode.CheckLess, [new Register(null, "N"), sum, new Immediate(0)]).IntegerComparisonWidth = width;
        add(OpCode.CheckEqual, [new Register(null, "Z"), sum, new Immediate(0)]).IntegerComparisonWidth = width;
        add(OpCode.CheckLessUnsigned, [new Register(null, "C"), sum, left]).IntegerComparisonWidth = width;
        // Signed overflow requires both inputs to differ in sign from the wrapped result.
        add(OpCode.Xor, [changedLeft, sum, left]).IntegerArithmeticWidth = width;
        add(OpCode.Xor, [changedRight, sum, right]).IntegerArithmeticWidth = width;
        add(OpCode.And, [overflow, changedLeft, changedRight]).IntegerArithmeticWidth = width;
        add(OpCode.CheckLess, [new Register(null, "V"), overflow, new Immediate(0)]).IntegerComparisonWidth = width;
    }
}
