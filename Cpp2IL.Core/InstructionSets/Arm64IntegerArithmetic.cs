using System;
using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.InstructionSets;

internal static class Arm64IntegerArithmetic
{
    // The long family multiplies two low 32-bit words after sign/zero extension. Keeping both
    // conversions explicit also preserves truncation when a W operand aliases a wide X value.
    public static void WideningMultiply(IOperand destination, IOperand left, IOperand right, IOperand? accumulator,
        bool unsigned, bool subtract, ApplicationAnalysisContext app, Action<OpCode, List<IOperand>> add)
    {
        var word = unsigned ? app.SystemTypes.SystemUInt32Type : app.SystemTypes.SystemInt32Type;
        var wide = unsigned ? app.SystemTypes.SystemUInt64Type : app.SystemTypes.SystemInt64Type;
        var a = new Register(null, "LONGMULLEFTWORD"); var b = new Register(null, "LONGMULRIGHTWORD");
        var extendedA = new Register(null, "LONGMULLEFT"); var extendedB = new Register(null, "LONGMULRIGHT");
        add(OpCode.Convert, [a, word, left, app.SystemTypes.SystemInt64Type]);
        add(OpCode.Convert, [b, word, right, app.SystemTypes.SystemInt64Type]);
        add(OpCode.Convert, [extendedA, wide, a, word]);
        add(OpCode.Convert, [extendedB, wide, b, word]);
        if (accumulator == null && !subtract)
            add(OpCode.Multiply, [destination, extendedA, extendedB]);
        else
        {
            var product = new Register(null, "LONGMULPRODUCT");
            add(OpCode.Multiply, [product, extendedA, extendedB]);
            if (accumulator == null) add(OpCode.Negate, [destination, product]);
            else add(subtract ? OpCode.Subtract : OpCode.Add, [destination, accumulator, product]);
        }
    }

    public static void UnsignedDivide(IOperand destination, IOperand left, IOperand right, bool word,
        ApplicationAnalysisContext app, Action<OpCode, List<IOperand>> add)
    {
        var type = word ? app.SystemTypes.SystemUInt32Type : app.SystemTypes.SystemUInt64Type;
        var a = new Register(null, "UDIVLEFT"); var b = new Register(null, "UDIVRIGHT");
        add(OpCode.Convert, [a, type, left]);
        add(OpCode.Convert, [b, type, right]);
        add(OpCode.DivideUnsigned, [destination, a, b]);
    }

    // W-register multiply/add/subtract consumes only low words. Conversions occur before either arithmetic
    // operation, so an aliased X register holding a 64-bit quotient cannot make MSUB a 64-bit expression.
    public static void WordMultiplyAccumulate(IOperand destination, IOperand left, IOperand right, IOperand accumulator,
        bool subtract, ApplicationAnalysisContext app, Action<OpCode, List<IOperand>> add)
    {
        var type = app.SystemTypes.SystemInt32Type;
        var a = new Register(null, "MULLEFT"); var b = new Register(null, "MULRIGHT");
        var acc = new Register(null, "MULACC"); var product = new Register(null, "MULPRODUCT");
        add(OpCode.Convert, [a, type, left]);
        add(OpCode.Convert, [b, type, right]);
        add(OpCode.Convert, [acc, type, accumulator]);
        add(OpCode.Multiply, [product, a, b]);
        add(subtract ? OpCode.Subtract : OpCode.Add, [destination, acc, product]);
    }
}
