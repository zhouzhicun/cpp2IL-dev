using System;
using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.InstructionSets;

/// <summary>Scalar S/D minimum/maximum: preserve the number-preferred variant and the declared FP width.</summary>
internal static class Arm64FloatMinMaxLifter
{
    internal static bool TryLift(uint word, ulong address, MethodAnalysisContext context,
        Func<ulong, OpCode, List<IOperand>, Instruction> add)
    {
        // Exclude vector and half-precision encodings; only bit 22 selects S versus D.
        var operation = word & 0xFFA0FC00U;
        var mode = operation switch
        {
            0x1E205800U => 0, // FMIN
            0x1E204800U => 1, // FMAX
            0x1E207800U => 2, // FMINNM
            0x1E206800U => 3, // FMAXNM
            _ => -1
        };
        if (mode < 0) return false;
        var type = (word & (1U << 22)) == 0 ? context.AppContext.SystemTypes.SystemSingleType
            : context.AppContext.SystemTypes.SystemDoubleType;
        add(address, OpCode.FloatMinMax,
            [new Register(null, "V" + (word & 31)), type,
                new Register(null, "V" + ((word >> 5) & 31)),
                new Register(null, "V" + ((word >> 16) & 31)), new Immediate(mode)]);
        return true;
    }
}
