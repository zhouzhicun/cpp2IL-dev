using System;
using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.InstructionSets;

internal static class Arm64IntegerExtension
{
    // Extension happens before the optional shift, including when that shift is zero.
    // Converting straight to the destination width would keep unrelated upper bytes.
    public static IOperand Emit(IOperand source, Arm64ExtendType extension, int width,
        ApplicationAnalysisContext app, Action<OpCode, List<IOperand>> add)
    {
        var t = app.SystemTypes;
        var narrow = extension switch
        {
            Arm64ExtendType.UXTB => t.SystemByteType, Arm64ExtendType.SXTB => t.SystemSByteType,
            Arm64ExtendType.UXTH => t.SystemUInt16Type, Arm64ExtendType.SXTH => t.SystemInt16Type,
            Arm64ExtendType.UXTW => t.SystemUInt32Type, Arm64ExtendType.SXTW => t.SystemInt32Type,
            Arm64ExtendType.UXTX => width == 32 ? t.SystemUInt32Type : t.SystemUInt64Type,
            Arm64ExtendType.SXTX => width == 32 ? t.SystemInt32Type : t.SystemInt64Type,
            _ => throw new ArgumentOutOfRangeException(nameof(extension))
        };
        var signed = extension is Arm64ExtendType.SXTB or Arm64ExtendType.SXTH or Arm64ExtendType.SXTW or Arm64ExtendType.SXTX;
        var wide = width == 32 ? signed ? t.SystemInt32Type : t.SystemUInt32Type
            : signed ? t.SystemInt64Type : t.SystemUInt64Type;
        var low = new Register(null, "EXTENDLOW");
        add(OpCode.Convert, [low, narrow, source]);
        if (ReferenceEquals(narrow, wide)) return low;
        var result = new Register(null, "EXTENDVALUE");
        add(OpCode.Convert, [result, wide, low, narrow]);
        return result;
    }

    // SXTW reads the low word even when the aliased X register last held a 64-bit value.
    // Keep both conversions: conv.i8 alone leaves an existing 64-bit source unchanged.
    public static void EmitSignedWord(IOperand destination, IOperand source, ApplicationAnalysisContext app,
        Action<OpCode, List<IOperand>> add)
    {
        var word = new Register(null, "EXTENDWORD");
        add(OpCode.Convert, [word, app.SystemTypes.SystemInt32Type, source]);
        add(OpCode.Convert, [destination, app.SystemTypes.SystemInt64Type, word]);
    }
}
