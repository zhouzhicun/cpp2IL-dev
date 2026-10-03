using System;
using System.Collections.Generic;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.InstructionSets;

/// <summary>
/// FCMP/FCMPE NZCV: less=1000, equal=0110, greater=0010, unordered=0011.
/// Floating comparison does not subtract or compute integer signed overflow. In particular, infinities compare
/// directly and V reports NaN (unordered), which VS/VC and signed condition codes must preserve.
/// </summary>
internal static class Arm64FloatComparison
{
    public static void Emit(IOperand left, IOperand right, Action<OpCode, List<IOperand>> add)
    {
        var n = new Register(null, "N");
        var z = new Register(null, "Z");
        var c = new Register(null, "C");
        var v = new Register(null, "V");
        var nanLeft = new Register(null, "FPNAN_LEFT");
        var nanRight = new Register(null, "FPNAN_RIGHT");
        add(OpCode.CheckLess, [n, left, right]);
        add(OpCode.CheckEqual, [z, left, right]);
        add(OpCode.Not, [c, n]);
        add(OpCode.CheckNotEqual, [nanLeft, left, left]);
        add(OpCode.CheckNotEqual, [nanRight, right, right]);
        add(OpCode.Or, [v, nanLeft, nanRight]);
    }
}
