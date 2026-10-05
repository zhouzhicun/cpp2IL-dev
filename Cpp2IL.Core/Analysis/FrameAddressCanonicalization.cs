using System;
using System.Collections.Generic;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis;

/// <summary>Resolve a complete frame-address expression before a partial base can acquire a struct field type.</summary>
internal static class FrameAddressCanonicalization
{
    public static long? Offset(Instruction instruction, IReadOnlyDictionary<string, long> state, Func<Register, long?> slotOffset,
        int entryAlignment = 1, int pointerSize = 8)
    {
        if (instruction is not { OpCode: OpCode.Add or OpCode.Subtract or OpCode.Or, Operands: [Register, var basis, Immediate displacement] }
            || !FullWidthArithmetic(instruction, pointerSize))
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
            if (instruction.IntegerArithmeticWidth != pointerSize * 8 || entryAlignment <= 1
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

    // Zero denotes a synthetic, untruncated pointer expression. Explicit native widths
    // must cover the entire address: W-register arithmetic cannot preserve an ARM64 SP.
    private static bool FullWidthArithmetic(Instruction instruction, int pointerSize) => pointerSize is 4 or 8
        && (instruction.IntegerArithmeticWidth == 0 || instruction.IntegerArithmeticWidth == pointerSize * 8)
        && instruction.FloatingArithmeticWidth == 0 && instruction.NativeSimdOperation == null
        && instruction.MemoryAccessSize == 0 && instruction.NativeMemoryAccess == null && instruction.NativeMemoryLane == null;

    internal static bool FullWidthMove(Instruction instruction, int pointerSize) => pointerSize is 4 or 8
        && instruction.OpCode == OpCode.Move
        && (instruction.IntegerMoveWidth == 0 || instruction.IntegerMoveWidth == pointerSize * 8)
        && instruction.FloatingMoveWidth == 0 && instruction.SimdMoveWidth == 0 && instruction.IntegerToFloatBitMoveWidth == 0
        && instruction.AggregateStoreSize == 0 && instruction.NativeSimdOperation == null && instruction.NativeMemoryLane == null
        && (instruction.MemoryAccessSize == 0 || instruction.MemoryAccessSize == pointerSize)
        && (instruction.NativeMemoryAccess == null || instruction.NativeMemoryAccess is { Signed: false, Floating: false, Ordered: false } access
            && access.ByteCount == pointerSize && access.RegisterWidth == pointerSize * 8);
}
