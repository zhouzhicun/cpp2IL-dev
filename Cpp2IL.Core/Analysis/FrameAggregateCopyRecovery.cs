using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Fold complete native lane copies of a freshly produced frame aggregate, before SSA splits the storage.</summary>
internal static class FrameAggregateCopyRecovery
{
    internal static Register? DestinationOf(Instruction instruction) => instruction.AggregateStoreSize <= 0 ? null : instruction switch
    {
        { OpCode: OpCode.Move, Operands: [Register destination, _] } => destination,
        { OpCode: OpCode.CallVoid, Operands: [MethodAnalysisContext { Name: ".ctor", IsStatic: false, DeclaringType.IsValueType: true }, AddressOf { Target: Register destination }, ..] } => destination,
        _ => null,
    };

    internal static bool Run(MethodAnalysisContext method)
    {
        var changed = false;
        while (RunOne(method)) changed = true;
        return changed;
    }

    private static bool RunOne(MethodAnalysisContext method)
    {
        var changed = false;
        var anchors = method.ControlFlowGraph!.Blocks.SelectMany(b => b.Instructions
            .Where(i => i.AggregateStoreSize is > 0 and <= 4096 && DestinationOf(i) is { } r && FrameSlots.OffsetOf(r) != null)
            .Select(i => (Block: b, Instruction: i))).ToArray();
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var first in block.Instructions.ToArray())
        {
            if (first is not { OpCode: OpCode.Move, MemoryAccessSize: > 0, Operands: [Register, Register readSlot] }
                || FrameSlots.OffsetOf(readSlot) is not { } readStart) continue;
            // Native scheduling may read the tail first. Locate the containing proved value,
            // rather than requiring the first read to coincide with its first byte.
            var available = anchors.Where(a => DestinationOf(a.Instruction) is { } destination
                && FrameSlots.OffsetOf(destination) is { } candidateStart && readStart >= candidateStart
                && readStart - candidateStart <= a.Instruction.AggregateStoreSize - first.MemoryAccessSize
                && AvailableBefore(block, block.Instructions.IndexOf(first), a.Instruction, candidateStart, a.Instruction.AggregateStoreSize, [])).ToArray();
            if (available.Length != 1) continue;
            var source = DestinationOf(available[0].Instruction)!.Value;
            var start = FrameSlots.OffsetOf(source)!.Value;
            var size = available[0].Instruction.AggregateStoreSize;
            var lanes = new Dictionary<string, (long Offset, int Width)>();
            var stores = new List<Instruction>();
            var covered = new SortedDictionary<long, int>();
            long? destinationStart = null;
            IOperand? destination = null;
            foreach (var instruction in block.Instructions.Skip(block.Instructions.IndexOf(first)).ToArray())
            {
                if (instruction.OpCode == OpCode.Nop) continue;
                // A previous iteration may have committed another complete, disjoint frame
                // destination from these same lanes. It neither overwrites the source nor
                // consumes the lane registers needed for the following field/array copy.
                if (stores.Count == 0 && instruction is { OpCode: OpCode.Move, AggregateStoreSize: > 0,
                        MemoryAccessSize: 0, NativeMemoryAccess: null, Operands: [Register copiedTo, Register copiedFrom] }
                    && copiedFrom.Number == source.Number && instruction.AggregateStoreSize == size
                    && FrameSlots.OffsetOf(copiedTo) is { } copiedOffset && !Overlap(copiedOffset, size, start, size)) continue;
                if (instruction.OpCode != OpCode.Move)
                {
                    // Address/index arithmetic may be scheduled between the loads and the first store. Keep it
                    // in place; once a store has executed, only the proven copy itself may observe the destination.
                    if (stores.Count != 0 || instruction.Destination is not Register computed || FrameSlots.OffsetOf(computed) != null
                        || !PreservesSource(instruction, start, size) || instruction.Operands.Any(o => o is MemoryOperand or AddressOf)) break;
                    lanes.Remove(computed.Name);
                    continue;
                }
                if (instruction is not { Operands: [var writtenOperand, var value] }
                    || writtenOperand is not (Register or MemoryOperand)
                    || instruction.NativeMemoryAccess is { Ordered: true } || value is AddressOf) break;
                if (value is MemoryOperand)
                {
                    // An ordinary load before the first store cannot observe a partially copied destination.
                    // Leave it exactly in place (including a possible fault), and kill any lane it overwrites.
                    // After a store, an unknown address may observe the bytes already written, so stop there.
                    if (stores.Count != 0 || writtenOperand is not Register loaded || FrameSlots.OffsetOf(loaded) != null
                        || instruction.MemoryAccessSize <= 0
                        || instruction.NativeMemoryAccess is { } access && access.ByteCount != instruction.MemoryAccessSize) break;
                    lanes.Remove(loaded.Name);
                    continue;
                }
                var written = writtenOperand is Register register ? register : (Register?)null;
                if (destination is MemoryOperand memoryDestination && written is { } updated
                    && (Equals(memoryDestination.Base, updated) || Equals(memoryDestination.Index, updated))) break;
                var writeOffset = written is { } frameWrite ? FrameSlots.OffsetOf(frameWrite) : null;
                var width = instruction.MemoryAccessSize;
                // An unrelated frame access with an unknown extent could overlap the copy even if its first
                // byte lies outside it. Without a width, neither source stability nor destination isolation is proved.
                if (width <= 0 && (writeOffset != null || value is Register frame && FrameSlots.OffsetOf(frame) != null)) break;
                if (writeOffset is { } write && Overlap(write, width > 0 ? width : 1, start, size)) break;
                if (value is Register read && FrameSlots.OffsetOf(read) is { } readOffset)
                {
                    if (destination is MemoryOperand && stores.Count != 0) break; // an unknown pointer could alias this read
                    if (destinationStart is { } dest && Overlap(readOffset, width > 0 ? width : 1, dest, size)) break;
                    if (readOffset >= start && readOffset < start + size)
                    {
                        if (written is not { } loaded || writeOffset != null || width <= 0 || readOffset + width > start + size
                            || instruction.NativeMemoryAccess is { } native && native.ByteCount != width) break;
                        lanes[loaded.Name] = (readOffset - start, width);
                        continue;
                    }
                }
                if (value is Register lane && lanes.TryGetValue(lane.Name, out var piece))
                {
                    if (written is { } copied && writeOffset == null && width == 0) { lanes[copied.Name] = piece; continue; }
                    if (width != piece.Width
                        || instruction.NativeMemoryAccess is { } native && native.ByteCount != width) break;
                    if (writeOffset is { } offset)
                    {
                        var candidate = offset - piece.Offset;
                        if (destination is MemoryOperand || Overlap(candidate, size, start, size) || destinationStart is { } existing && existing != candidate) break;
                        destinationStart = candidate;
                        if (piece.Offset == 0) destination = writtenOperand;
                    }
                    else if (writtenOperand is MemoryOperand { Base: Register, Index: null or Register } memory)
                    {
                        var candidate = new MemoryOperand(memory.Base, memory.Index, memory.Addend - piece.Offset, memory.Scale);
                        // The pointer may alias the source. Require every byte to have been captured before any
                        // store, so even overlapping native stores have the semantics of a value snapshot.
                        if (destinationStart != null || destination != null && !Equals(destination, candidate)
                            || stores.Count == 0 && !Covers(lanes.Values.Distinct().OrderBy(p => p.Offset), size)) break;
                        destination = candidate;
                    }
                    else break;
                    if (covered.Any(p => Overlap(p.Key, p.Value, piece.Offset, piece.Width))) break;
                    covered[piece.Offset] = piece.Width;
                    stores.Add(instruction);
                    long end = 0;
                    foreach (var (part, count) in covered) { if (part != end) break; end += count; }
                    if (end != size || destination == null) continue;

                    // Nothing reads the destination or changes the source between these writes. Moving the complete
                    // assignment to the last store preserves the loaded value and avoids inventing intermediate owners.
                    foreach (var store in stores.Take(stores.Count - 1)) { store.OpCode = OpCode.Nop; store.SetOperands(); }
                    instruction.SetOperands(destination, source);
                    instruction.MemoryAccessSize = 0;
                    instruction.NativeMemoryAccess = null;
                    instruction.AggregateStoreSize = size;
                    changed = true;
                    break;
                }
                if (writeOffset is { } other && destinationStart is { } target && Overlap(other, width > 0 ? width : 1, target, size)) break;
                if (written is not { } killed) break; // an unrelated indirect store may alias either region
                lanes.Remove(killed.Name);
            }
        }
        return changed;
    }

    private static bool Covers(IEnumerable<(long Offset, int Width)> pieces, long size)
    {
        long end = 0;
        foreach (var (offset, width) in pieces)
        {
            if (offset > end) return false;
            end = System.Math.Max(end, offset + width);
        }
        return end == size;
    }

    private static bool AvailableBefore(Block block, int before, Instruction anchor, long start, long size, HashSet<Block> visiting)
    {
        if (visiting.Count >= 64 || !visiting.Add(block)) return false;
        for (var i = before - 1; i >= 0; i--)
        {
            var instruction = block.Instructions[i];
            if (ReferenceEquals(instruction, anchor)) { visiting.Remove(block); return true; }
            if (!PreservesSource(instruction, start, size)) { visiting.Remove(block); return false; }
        }
        var available = block.Predecessors.Count != 0 && block.Predecessors.All(p => AvailableBefore(p, p.Instructions.Count, anchor, start, size, visiting));
        visiting.Remove(block);
        return available;
    }

    private static bool PreservesSource(Instruction instruction, long start, long size)
    {
        if (instruction.OpCode is not (OpCode.Move or OpCode.Nop or OpCode.Jump or OpCode.ConditionalJump
            or OpCode.Convert or OpCode.Add or OpCode.Subtract or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Not
            or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.Multiply
            or OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckGreater
            or OpCode.CheckLessUnsigned or OpCode.CheckGreaterUnsigned or OpCode.CheckLessOrEqual
            or OpCode.CheckGreaterOrEqual or OpCode.CheckLessOrEqualUnsigned or OpCode.CheckGreaterOrEqualUnsigned)) return false;
        if (instruction.Destination is MemoryOperand or FieldReference or ArrayAccess) return false;
        if (instruction.Destination is Register written && FrameSlots.OffsetOf(written) is { } offset)
        {
            var width = System.Math.Max(instruction.MemoryAccessSize, instruction.AggregateStoreSize);
            if (width <= 0 || Overlap(offset, width, start, size)) return false;
        }
        return true;
    }

    private static bool Overlap(long a, long aSize, long b, long bSize) => a < b + bSize && b < a + aSize;
}
