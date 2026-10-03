using System;
using System.Collections.Generic;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis;

/// <summary>Resolve a complete frame-address expression before a partial base can acquire a struct field type.</summary>
internal static class FrameAddressCanonicalization
{
    public static long? Offset(Instruction instruction, IReadOnlyDictionary<string, long> state, Func<Register, long?> slotOffset,
        int entryAlignment = 1)
    {
        if (instruction is not { OpCode: OpCode.Add or OpCode.Subtract or OpCode.Or, Operands: [Register, var basis, Immediate displacement] })
            return null;
        var offset = basis switch
        {
            Register register when state.TryGetValue(register.Name, out var held) => held,
            AddressOf { Target: Register slot } => slotOffset(slot),
            _ => null,
        };
        if (offset == null) return null;
        if (instruction.OpCode == OpCode.Or)
        {
            // OR may set only bits whose absolute position is known from the frame's
            // alignment. Preserve already-set bits: (base+8)|8 is base+8, not base+16.
            if (instruction.IntegerArithmeticWidth != 64 || entryAlignment <= 1
                || (entryAlignment & (entryAlignment - 1)) != 0
                || displacement.Value < 0 || displacement.Value >= entryAlignment) return null;
            return offset.Value | displacement.Value;
        }
        try
        {
            return instruction.OpCode == OpCode.Add ? checked(offset.Value + displacement.Value) : checked(offset.Value - displacement.Value);
        }
        catch (OverflowException) { return null; }
    }
}
