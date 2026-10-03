using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>
/// The result of arithmetic is typed by its operands: float arithmetic is float; integer (or enum) arithmetic is
/// int/long, never when the result is used as an address; logic on booleans is boolean; shifts, negation, division
/// and remainder of integers are integers.
/// </summary>
public sealed class ArithmeticResultInferrer : ITypeInferrer
{
    public string Name => "arithmetic-result";

    public bool Infer(Instruction instruction, InferenceContext context)
    {
        var method = context.Method;
        if (instruction.FloatingArithmeticWidth is 32 or 64 && instruction.Destination is LocalVariable floatingResult
            && LocalVariables.SetTypeIfUnknown(floatingResult, instruction.FloatingArithmeticWidth == 32
                ? method.AppContext.SystemTypes.SystemSingleType : method.AppContext.SystemTypes.SystemDoubleType)) return true;
        return instruction.OpCode switch
        {
            OpCode.Add or OpCode.Subtract or OpCode.Multiply =>
                LocalVariables.PropagateArithmetic(instruction, method) || LocalVariables.PropagateIntegerArithmetic(instruction, method, context.Addressing),
            OpCode.Divide or OpCode.DivideUnsigned or OpCode.Modulo =>
                LocalVariables.PropagateArithmetic(instruction, method) || LocalVariables.PropagateIntegerResult(instruction, method),
            OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Not =>
                LocalVariables.PropagateBooleanResult(instruction, method) || LocalVariables.PropagateIntegerResult(instruction, method),
            OpCode.Negate or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned =>
                LocalVariables.PropagateIntegerResult(instruction, method),
            _ => false,
        };
    }
}
