using System;
using System.Buffers.Binary;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// An ARM64 LDR into an S/D register can read a floating constant from .rodata.
/// Keep the native floating-load and immutable-byte evidence together before SSA
/// substitution moves the memory operand into comparisons or arithmetic.
/// </summary>
internal static class ScalarFloatConstantLoadRecovery
{
    internal static bool Run(MethodAnalysisContext method, Func<ulong, int, ulong?>? read = null)
    {
        read ??= (address, size) => Read(method, address, size);
        var changed = false;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move,
                    Operands: [LocalVariable, MemoryOperand { Base: null, Index: null, Scale: 0, Addend: > 0 } memory] }
                || instruction.NativeMemoryAccess is not { Floating: true, Ordered: false } access
                || access.ByteCount is not (4 or 8) || instruction.MemoryAccessSize != access.ByteCount
                || read((ulong)memory.Addend, access.ByteCount) is not { } bits)
                continue;

            instruction.SetOperand(1, access.ByteCount == 4
                ? new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)bits)))
                : new DoubleLiteral(BitConverter.Int64BitsToDouble(unchecked((long)bits))));
            changed = true;
        }
        return changed;
    }

    private static ulong? Read(MethodAnalysisContext method, ulong address, int size)
    {
        var binary = method.AppContext.Binary;
        if (size is not (4 or 8) || address > ulong.MaxValue - (ulong)(size - 1)
            || !binary.TryMapVirtualAddressToRaw(address, out var raw) || raw < 0
            || raw > binary.RawLength - size || raw > int.MaxValue - size) return null;
        for (var i = 0; i < size; i++)
            if (!binary.IsReadOnlyVirtualAddress(address + (ulong)i)
                || !binary.TryMapVirtualAddressToRaw(address + (ulong)i, out var at) || at != raw + i)
                return null;
        var bytes = binary.GetRawBinaryContent().Slice((int)raw, size);
        return size == 4
            ? binary.IsBigEndian ? BinaryPrimitives.ReadUInt32BigEndian(bytes) : BinaryPrimitives.ReadUInt32LittleEndian(bytes)
            : binary.IsBigEndian ? BinaryPrimitives.ReadUInt64BigEndian(bytes) : BinaryPrimitives.ReadUInt64LittleEndian(bytes);
    }
}
