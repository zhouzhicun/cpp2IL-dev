using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>
/// A literal takes the width of the typed operand beside it: a double constant compared with or combined with a
/// float local is a float constant (the lifter reads every rodata constant as a double). Without this the IL
/// compares F4 with F8.
/// </summary>
public sealed class LiteralWidthInferrer : ITypeInferrer
{
    public string Name => "literal-width";

    public bool Infer(Instruction instruction, InferenceContext context)
    {
        // a constant assigned to a float local is a float constant (float f = 0 is 0f)
        if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable { Type.FullName: "System.Single" or "System.Double" } floatDestination, Immediate or DoubleLiteral or FloatLiteral] })
        {
            var single = floatDestination.Type!.FullName == "System.Single";
            IOperand? literal = (instruction.Operands[1], single) switch
            {
                // the compiler materializes float constants as their bit pattern in an integer register (mov w8, #0x3F800000; str w8)
                (Immediate whole, true) => new FloatLiteral(System.BitConverter.Int32BitsToSingle(unchecked((int)whole.Value))),
                (Immediate whole, false) => new DoubleLiteral(System.BitConverter.Int64BitsToDouble(whole.Value)),
                (DoubleLiteral wide, true) => new FloatLiteral((float)wide.Value),
                (FloatLiteral narrow, false) => new DoubleLiteral(narrow.Value),
                _ => null,
            };
            if (literal == null)
                return false;
            instruction.SetOperand(1, literal);
            return true;
        }

        if (instruction.OpCode is not (OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckGreater or OpCode.CheckGreaterOrEqual
            or OpCode.CheckLess or OpCode.CheckLessOrEqual or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.DivideUnsigned or OpCode.Modulo
            or OpCode.And or OpCode.Or or OpCode.Xor))
            return false;

        // the float width the typed operands establish: a compare or arithmetic never mixes float and integer in
        // C#, so an integer constant beside a float local is a float constant (0 tested as 0f)
        string? width = null;
        var narrowInteger = false;
        for (var i = 1; i < instruction.Operands.Count; i++)
        {
            var type = (instruction.Operands[i] as LocalVariable)?.Type;
            var name = type?.FullName;
            if (name is "System.Single" or "System.Double")
                width = name;
            else if (name is "System.Int32" or "System.UInt32" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char" || type is { IsEnumType: true })
                narrowInteger = true;
        }

        // a 32-bit integer operand beside a constant the decoder widened to 64 bits (a bitmask such as 0xFF000000):
        // the constant is the 32-bit value
        if (width == null && narrowInteger)
        {
            var truncated = false;
            for (var i = 1; i < instruction.Operands.Count; i++)
                if (instruction.Operands[i] is Immediate { Value: > int.MaxValue or < int.MinValue } wideMask)
                {
                    // the low 32 bits, as the 32-bit operation sees them (0xFFFFFFFF00FFFFFF on an X register is 0x00FFFFFF)
                    instruction.SetOperand(i, new Immediate((int)(uint)(wideMask.Value & 0xFFFFFFFFL)));
                    truncated = true;
                }
            return truncated;
        }
        if (width == null)
            return false;

        // Native integer operations consume representations, not floating numeric values. Keep their
        // integer masks intact until NativeFloatBitRecovery introduces the explicit bit reinterpretation.
        if (instruction.IntegerArithmeticWidth != 0 || instruction.IntegerComparisonWidth != 0)
            return false;

        var changed = false;
        for (var i = 1; i < instruction.Operands.Count; i++)
        {
            IOperand? narrowed = (instruction.Operands[i], width) switch
            {
                (DoubleLiteral wide, "System.Single") => new FloatLiteral((float)wide.Value),
                (FloatLiteral narrow, "System.Double") => new DoubleLiteral(narrow.Value),
                (Immediate whole, "System.Single") => new FloatLiteral(System.BitConverter.Int32BitsToSingle(unchecked((int)whole.Value))),
                (Immediate whole, "System.Double") => new DoubleLiteral(System.BitConverter.Int64BitsToDouble(whole.Value)),
                _ => null,
            };
            if (narrowed == null)
                continue;
            instruction.SetOperand(i, narrowed);
            changed = true;
        }
        return changed;
    }
}
