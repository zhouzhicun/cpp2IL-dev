using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Make numeric IL stack widths explicit without obscuring address expressions during recovery.</summary>
internal static class IntegerOperandConversion
{
    public readonly record struct Plan(CilOpCode? Left, CilOpCode? Right, CilOpCode? Result);

    // A known managed Int32-stack consumer reads the low word of a 64-bit integer producer. Keep the producer
    // wide for its other uses (e.g. an LDRSW length compared with an Int64 remaining-byte count).
    public static CilOpCode? ForNarrowConsumer(IOperand operand, TypeAnalysisContext? expected)
    {
        if (expected is { IsEnumType: true }) expected = expected.EnumUnderlyingType;
        return Width(operand) == 64 && expected?.FullName is "System.Boolean" or "System.Char" or "System.Byte"
            or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32"
            ? CilOpCodes.Conv_I4 : null;
    }

    // IL has one I4 stack category for signed and unsigned values. A plain stloc/call into I8 does
    // not preserve UInt32's upper bit as a positive value: make the source's extension explicit.
    public static CilOpCode? ForWideConsumer(IOperand operand, TypeAnalysisContext? expected)
    {
        if (expected is { IsEnumType: true }) expected = expected.EnumUnderlyingType;
        return operand is not Immediate && Width(operand) == 32 && expected?.FullName is "System.Int64" or "System.UInt64"
            ? Unsigned(operand) ? CilOpCodes.Conv_U8 : CilOpCodes.Conv_I8 : null;
    }

    public static Plan For(Instruction instruction)
    {
        if (instruction.Operands is not [var destination, var left, var right]) return default;
        // Address arithmetic consumes a native integer displacement. Reading a W value
        // as X zero-extends its 32 bits; an addressless managed p + signed i instead
        // retains the signed displacement. Pointer width comes from the target binary.
        if (destination is LocalVariable { Type: { } addressType } && Inference.PointerArithmeticInferrer.Pointer(destination)
            && Inference.PointerArithmeticInferrer.TryGetPointerOperand(instruction, addressType.AppContext.Binary.PointerSizeBytes, out var pointer)
            && Inference.PointerArithmeticInferrer.Pointer(pointer))
        {
            var pointerOnLeft = ReferenceEquals(pointer, left);
            var offset = pointerOnLeft ? right : left;
            var zeroExtend = Width(offset) == 32 && offset is not Immediate
                && (instruction.IntegerArithmeticWidth == 64 || Unsigned(offset));
            var conversion = zeroExtend ? CilOpCodes.Conv_U : CilOpCodes.Conv_I;
            return pointerOnLeft ? new(null, conversion, null) : new(conversion, null, null);
        }
        var a = Width(left); var b = Width(right); var d = Width(destination);
        if (a == 0 || b == 0) return default; // floats, references, pointers and unknowns require other rules
        var shift = instruction.OpCode is OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned;
        var compare = instruction.OpCode is >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual;
        if (!shift && !compare && instruction.OpCode is not (OpCode.Add or OpCode.Subtract or OpCode.Multiply
            or OpCode.Divide or OpCode.DivideUnsigned or OpCode.Modulo or OpCode.And or OpCode.Or or OpCode.Xor)) return default;
        var width = shift ? (instruction.IntegerShiftWidth is 32 or 64 ? instruction.IntegerShiftWidth : a)
            : compare && instruction.IntegerComparisonWidth is 32 or 64 ? instruction.IntegerComparisonWidth
            : !compare && instruction.IntegerArithmeticWidth is 32 or 64 ? instruction.IntegerArithmeticWidth
            : System.Math.Max(System.Math.Max(a, b), compare ? 0 : d);
        // Reading Xn after a Wn producer zero-extends the low word, irrespective of its managed signedness.
        var nativeX = shift && instruction.IntegerShiftWidth == 64 || compare && instruction.IntegerComparisonWidth == 64
            || !shift && !compare && instruction.IntegerArithmeticWidth == 64;
        // Immediates already describe the full native constant. A negative mask is not a W-register
        // producer and must retain its high ones when widened for an X operation.
        var leftConversion = Convert(a, width, nativeX && left is not Immediate || Unsigned(left));
        var rightConversion = Convert(b, shift ? 32 : width, nativeX && right is not Immediate || Unsigned(right));
        var resultConversion = compare || d == 0 ? null : Convert(width, d,
            shift && instruction.IntegerShiftWidth == 32 || !shift && instruction.IntegerArithmeticWidth == 32);
        return new(leftConversion, rightConversion, resultConversion);
    }

    private static CilOpCode? Convert(int source, int target, bool unsigned) => source == target ? null
        : target == 32 ? CilOpCodes.Conv_I4 : unsigned ? CilOpCodes.Conv_U8 : CilOpCodes.Conv_I8;

    private static string? TypeName(IOperand operand)
    {
        var type = operand switch
        {
            LocalVariable local => local.Type,
            FieldReference field => field.Field.FieldType,
            ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => array.ElementType,
            RuntimeTypeSize size => size.Type.AppContext.SystemTypes.SystemUInt32Type,
            _ => null,
        };
        if (type is { IsEnumType: true }) type = type.EnumUnderlyingType;
        return type?.FullName;
    }

    private static bool Unsigned(IOperand operand) => TypeName(operand) is "System.UInt32" or "System.Byte" or "System.UInt16" or "System.Char";

    internal static int Width(IOperand operand) => operand switch
    {
        Immediate immediate => immediate.Value is >= int.MinValue and <= int.MaxValue ? 32 : 64,
        ArrayLength => 32,
        _ => TypeName(operand) switch
        {
            "System.Int64" or "System.UInt64" => 64,
            "System.Boolean" or "System.Int32" or "System.UInt32" or "System.Int16" or "System.UInt16" or "System.Byte" or "System.SByte" or "System.Char" => 32,
            _ => 0,
        },
    };
}
