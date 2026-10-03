using System;
using System.Collections.Generic;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.InstructionSets;

/// <summary>Decode complete MOVI/MVNI bit patterns before scalar immediate fallback loses shifts and replication.</summary>
internal static class Arm64VectorImmediateLifter
{
    internal static bool TryLift(uint word, ulong address, Func<ulong, OpCode, List<IOperand>, Instruction> add)
    {
        if ((word & 0x9FF80C00U) != 0x0F000400U) return false;
        var mode = (word >> 12) & 15U;
        // Odd modes below 12 are read-modify-write ORR/BIC. Mode 15 is FMOV.
        if (mode == 15 || mode < 12 && (mode & 1) != 0) return false;
        var inverted = (word & 0x20000000U) != 0;
        var immediate = ((word >> 16) & 7U) << 5 | ((word >> 5) & 31U);
        ulong packed;
        if (mode < 8)
        {
            var lane = immediate << (int)((mode >> 1) * 8);
            packed = (ulong)lane << 32 | lane;
        }
        else if (mode < 12)
        {
            var lane = (ulong)immediate << (int)(((mode >> 1) & 1) * 8);
            packed = lane | lane << 16 | lane << 32 | lane << 48;
        }
        else if (mode < 14)
        {
            var shift = mode == 12 ? 8 : 16;
            var lane = immediate << shift | (1U << shift) - 1;
            packed = (ulong)lane << 32 | lane;
        }
        else if (!inverted) packed = (ulong)immediate * 0x0101010101010101UL;
        else
        {
            // op=1/cmode=1110 is MOVI D/.2D: each immediate bit expands to one byte.
            packed = 0;
            for (var bit = 0; bit < 8; bit++)
                if ((immediate & (1U << bit)) != 0) packed |= 0xFFUL << (bit * 8);
        }
        if (inverted && mode != 14) packed = ~packed;
        var register = "V" + (word & 31U);
        var value = new Immediate(unchecked((long)packed));
        add(address, OpCode.Move, [new Register(null, register), value]);
        add(address, OpCode.Move, [new Register(null, register + "_L"), value]);
        add(address, OpCode.Move, [new Register(null, register + "_H"),
            (word & 0x40000000U) != 0 ? value : new Immediate(0)]);
        return true;
    }
}
