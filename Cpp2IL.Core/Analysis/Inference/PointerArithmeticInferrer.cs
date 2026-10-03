using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>ISIL address arithmetic uses byte offsets; its result is a native address, not the pointee or an aggregate.</summary>
internal static class PointerArithmeticInferrer
{
    internal static bool Infer(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.Operands is not [LocalVariable { Type: null } destination, var left, var right]) return false;
        if (instruction.OpCode is not (OpCode.Add or OpCode.Subtract)) return false;
        if (!(Pointer(left) && Integer(right)) && !(instruction.OpCode == OpCode.Add && Integer(left) && Pointer(right))) return false;
        destination.Type = method.AppContext.SystemTypes.SystemIntPtrType;
        return true;
    }

    private static TypeAnalysisContext? Type(IOperand operand) => operand switch
    {
        LocalVariable local => local.Type,
        FieldReference field => field.Field.FieldType,
        _ => null,
    };
    private static bool Pointer(IOperand operand) => operand is AddressOf
        || Type(operand) is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
        || Type(operand)?.FullName is "System.IntPtr" or "System.UIntPtr";
    private static bool Integer(IOperand operand) => operand is Immediate
        || Type(operand)?.FullName is "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char"
            or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64";
}
