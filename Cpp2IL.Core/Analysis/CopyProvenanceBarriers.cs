using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Return-lane and address origins, and copies with unproved width, must survive copy cleanup. Otherwise
/// a later semantic pass could mistake a truncated or memory-transferred value for the original lane
/// or address. This is a may-origin analysis, not proof that its locals still contain complete values.
/// </summary>
internal static class CopyProvenanceBarriers
{
    internal static HashSet<Instruction> Collect(ISILControlFlowGraph cfg, IEnumerable<LocalVariable>? parameters = null)
    {
        var barriers = new HashSet<Instruction>();
        // A typed scalar load can feed an eight-byte aggregate phi. Keep its W-load
        // proof until the packed edge is emitted: forwarding only the field loses
        // the zero upper word and leaves an invalid scalar-to-struct assignment.
        var packedWordSources = cfg.Instructions
            .Where(i => i.OpCode is OpCode.Move or OpCode.Phi
                && i.Destination is LocalVariable { Type: { IsValueType: true } type }
                && TypeSizes.UnboxedSize(type, type.AppContext.Binary.PointerSizeBytes) == 8
                && PackedStructValueEmission.Layout(type, type.AppContext.SystemTypes.SystemUInt64Type, false) != null)
            .SelectMany(i => i.Operands.Skip(1).OfType<LocalVariable>())
            .ToHashSet();
        // FMOV S,S preserves only the low word and clears the upper lanes. Forwarding it as a
        // whole-register copy would turn a later lane extraction into a read of the old high word.
        foreach (var instruction in cfg.Instructions)
            if (instruction is { OpCode: OpCode.Move, FloatingMoveWidth: 32 }
                or { OpCode: OpCode.Move, IntegerToFloatBitMoveWidth: 32 or 64 }) barriers.Add(instruction);
            else if (instruction is { OpCode: OpCode.Move, AggregateStoreSize: > 0, Destination: LocalVariable frame }
                && FrameSlots.OffsetOf(frame) != null)
                barriers.Add(instruction); // Interior frame reads depend on this storage write even before their fields have types.
            else if (instruction is { OpCode: OpCode.Move, IntegerMoveWidth: 32, Operands: [_, LocalVariable] })
                barriers.Add(instruction); // A W-register snapshot is not an identity on a native pointer/64-bit value.
            else if (instruction is { OpCode: OpCode.Move, MemoryAccessSize: 4,
                         NativeMemoryAccess: { ByteCount: 4, RegisterWidth: 32, Signed: false, Floating: false, Ordered: false },
                         Operands: [LocalVariable word, FieldReference] } && packedWordSources.Contains(word))
                barriers.Add(instruction);
            else if (instruction is { OpCode: OpCode.Move, MemoryAccessSize: > 0, Operands: [LocalVariable, MemoryOperand] })
                // An unresolved load is an operation with width, extension and native-address evidence.
                // Substituting just its MemoryOperand into a call/arithmetic instruction erases that
                // evidence and can make a scalar field look like its enclosing aggregate. Once a
                // semantic pass resolves the source to a FieldReference/ArrayAccess, normal cleanup applies.
                barriers.Add(instruction);
            else if (instruction is { OpCode: OpCode.Move, MemoryAccessSize: 8, NativeMemoryAccess: { Floating: true, RegisterWidth: 64 } })
                barriers.Add(instruction); // A D load can hold two floats; forwarding its first field loses the second lane and the load width.
        // A large non-HFA value argument is passed indirectly. Do not erase a native truncated or
        // memory-transferred address copy before whole-value recovery checks its provenance.
        var parameterOrigins = new HashSet<LocalVariable>((parameters ?? []).Where(p => !p.IsThis && !p.IsMethodInfo
            && p.Type is { IsValueType: true } type && type is not Model.Contexts.WrappedTypeAnalysisContext
            && TypeSizes.UnboxedSize(type, type.AppContext.Binary.PointerSizeBytes) > 16 && Arm64HfaLayout.Get(type) == null));
        var origins = new HashSet<LocalVariable>();
        foreach (var instruction in cfg.Instructions)
            if (instruction is { OpCode: OpCode.Move, Destination: LocalVariable local }
                && (instruction.IntegerAggregateLowLaneType != null || instruction.IntegerAggregateReturnCall != null || instruction.Operands is [_, AddressOf]))
            {
                // A complete address expression can still be forwarded to ordinary consumers. Its
                // unproved copy readers must retain their source instead of becoming fresh AddressOfs.
                if (instruction.IntegerAggregateLowLaneType != null || instruction.IntegerAggregateReturnCall != null
                    || instruction is not { IntegerMoveWidth: 0 or 64, MemoryAccessSize: 0, NativeMemoryAccess: null }) barriers.Add(instruction);
                origins.Add(local);
            }
        if (origins.Count == 0 && parameterOrigins.Count == 0) return barriers;

        var copies = new List<Instruction>();
        var successors = new Dictionary<LocalVariable, HashSet<LocalVariable>>();
        foreach (var instruction in cfg.Instructions)
        {
            if (instruction.OpCode is not (OpCode.Move or OpCode.Phi) || instruction.Destination is not LocalVariable destination) continue;
            foreach (var source in instruction.Operands.Skip(1).OfType<LocalVariable>())
            {
                if (!successors.TryGetValue(source, out var next)) successors[source] = next = [];
                next.Add(destination);
            }
            if (instruction is { OpCode: OpCode.Move, Operands: [_, LocalVariable] }) copies.Add(instruction);
        }
        var remaining = new Queue<LocalVariable>(origins);
        while (remaining.Count > 0)
            if (successors.TryGetValue(remaining.Dequeue(), out var next))
                foreach (var local in next)
                    if (origins.Add(local)) remaining.Enqueue(local);
        remaining = new Queue<LocalVariable>(parameterOrigins);
        while (remaining.Count > 0)
            if (successors.TryGetValue(remaining.Dequeue(), out var next))
                foreach (var local in next)
                    if (parameterOrigins.Add(local)) remaining.Enqueue(local);

        foreach (var copy in copies)
            if (origins.Contains((LocalVariable)copy.Operands[1])
                && copy is not { IntegerMoveWidth: 64, MemoryAccessSize: 0, NativeMemoryAccess: null }
                || parameterOrigins.Contains((LocalVariable)copy.Operands[1])
                && copy is not { IntegerMoveWidth: 0 or 64, MemoryAccessSize: 0, NativeMemoryAccess: null }) barriers.Add(copy);

        // Wide lanes read from an indirect parameter can cross registers and temporary frame cells.
        // Keep their native transfers until the complete copy has been proved; otherwise a W-copy or
        // partial store could disappear and make the remaining chain look like an unchanged wide lane.
        var laneWidths = new Dictionary<LocalVariable, int>();
        foreach (var instruction in cfg.Instructions)
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable lane, MemoryOperand { Base: LocalVariable owner }], MemoryAccessSize: >= 8 }
                && parameterOrigins.Contains(owner)) laneWidths[lane] = instruction.MemoryAccessSize;
        remaining = new Queue<LocalVariable>(laneWidths.Keys);
        while (remaining.Count > 0)
        {
            var source = remaining.Dequeue();
            if (!successors.TryGetValue(source, out var next)) continue;
            foreach (var local in next)
                if (!laneWidths.TryGetValue(local, out var oldWidth) || oldWidth < laneWidths[source])
                { laneWidths[local] = laneWidths[source]; remaining.Enqueue(local); }
        }
        foreach (var copy in copies)
            if (laneWidths.TryGetValue((LocalVariable)copy.Operands[1], out var width)
                && (copy.MemoryAccessSize != 0 || copy.NativeMemoryAccess != null
                    || copy.IntegerMoveWidth != 0 && copy.IntegerMoveWidth < width * 8)) barriers.Add(copy);
        return barriers;
    }
}
