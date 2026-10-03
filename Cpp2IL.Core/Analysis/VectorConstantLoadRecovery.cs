using System;
using System.Buffers.Binary;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Outlined blocks can receive a constant-pool address from their caller. Resolve it
// after SSA propagation, when the absolute address is known, preserving the lane bits.
internal static class VectorConstantLoadRecovery
{
    internal static bool Run(MethodAnalysisContext method, Func<ulong, long?>? read = null)
    {
        read ??= address => Read(method, address);
        var context = new MatchContext(method);
        var changed = false;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, MemoryAccessSize: 8,
                    NativeMemoryLane: { TransferByteCount: 16 or 32, ByteCount: 8, Ordered: false },
                    Operands: [LocalVariable, MemoryOperand { Index: null } memory] }
                || instruction.NativeMemoryAccess is { Ordered: true }
                || Address(memory, instruction) is not { } address
                || read(address) is not { } bits) continue;
            instruction.SetOperand(1, new Immediate(bits));
            changed = true;
        }
        return changed;

        ulong? Address(MemoryOperand memory, Instruction at)
        {
            var basis = memory.Base == null ? 0L : Constant(memory.Base, at, 0);
            if (basis == null) return null;
            try { var value = checked(basis.Value + memory.Addend); return value > 0 ? (ulong)value : null; }
            catch (OverflowException) { return null; }
        }
        long? Constant(IOperand value, Instruction at, int depth)
        {
            if (depth > 8) return null;
            if (value is Immediate immediate) return immediate.Value;
            if (value is not LocalVariable local || context.MultiplyDefined.Contains(local)
                || !ArrayElementAddressRecovery.Stable(local, context)
                || !context.Definitions.TryGetValue(local, out var definition) || !context.Dominates(definition, at)) return null;
            return definition is { OpCode: OpCode.Move, IntegerMoveWidth: 0 or 64, MemoryAccessSize: 0, Operands: [_, var copied] }
                ? Constant(copied, definition, depth + 1) : null;
        }
    }

    private static long? Read(MethodAnalysisContext method, ulong address)
    {
        var binary = method.AppContext.Binary;
        if (address > ulong.MaxValue - 7 || !binary.TryMapVirtualAddressToRaw(address, out var raw) || raw < 0) return null;
        var bytes = binary.GetRawBinaryContent();
        if (raw > bytes.Length - 8) return null;
        for (var i = 0; i < 8; i++)
            if (!binary.IsReadOnlyVirtualAddress(address + (ulong)i)
                || !binary.TryMapVirtualAddressToRaw(address + (ulong)i, out var next) || next != raw + i) return null;
        return binary.IsBigEndian ? BinaryPrimitives.ReadInt64BigEndian(bytes.Slice((int)raw, 8))
            : BinaryPrimitives.ReadInt64LittleEndian(bytes.Slice((int)raw, 8));
    }
}
