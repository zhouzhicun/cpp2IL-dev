using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Proves a complete value snapshot without rewriting any instruction. The consumer
// separately proves its destination (stack argument or array store) before committing.
internal sealed class StructValueReadDetector(MatchContext context)
{
    internal sealed record Part(Instruction Read, long Offset, int Width);
    internal sealed record Evidence(ArrayAccess Source, TypeAnalysisContext Type, long Size,
        IReadOnlyList<Part> Parts, int LastPosition);

    internal Evidence? Probe(Block block, int start)
    {
        ArrayAccess? source = null;
        TypeAnalysisContext? type = null;
        long size = 0;
        var parts = new List<Part>();
        // Stay within one block until path-equivalence and memory effects across edges
        // are proved. Address definitions themselves may come from dominating blocks.
        for (var at = start; at < block.Instructions.Count && at - start < 128; at++)
        {
            var read = block.Instructions[at];
            if (read.OpCode == OpCode.Nop) continue;
            if (parts.Count > 0 && IsRegisterComputation(read))
            {
                // A parameter may have only one explicit definition in the graph: that
                // still replaces its incoming value between two snapshot lanes.
                if (ReferenceEquals(read.Destination, source!.Array) || ReferenceEquals(read.Destination, source.Index)) return null;
                continue;
            }
            if (read is not { OpCode: OpCode.Move, MemoryAccessSize: > 0, Operands: [LocalVariable lane, MemoryOperand memory] }
                || read.NativeMemoryAccess is { Ordered: true } or { Signed: true }
                || read.NativeMemoryAccess is { } native && (native.ByteCount != read.MemoryAccessSize || native.RegisterWidth < read.MemoryAccessSize * 8)
                || !ArrayElementAddressRecovery.Stable(lane, context)
                || AggregateArrayStoreRecovery.CheckedRegion(memory, read.MemoryAccessSize, read, context) is not { } region)
                return null;
            if (source == null)
            {
                type = region.Element;
                size = NativeGenericValueSize.Get(context.Method, type, context.Method.AppContext.Binary.PointerSizeBytes);
                if (size is <= 0 or > 4096 || ScalarMemoryRecovery.IsScalar(type)) return null;
                source = region.Access;
            }
            if (!ReferenceEquals(source.Array, region.Access.Array) || !ReferenceEquals(source.Index, region.Access.Index)
                || !Inference.ReferenceTypeConstraints.Same(type!, region.Element)
                || parts.Any(p => p.Offset < region.Offset + read.MemoryAccessSize && region.Offset < p.Offset + p.Width))
                return null;
            parts.Add(new(read, region.Offset, read.MemoryAccessSize));
            long end = 0;
            foreach (var part in parts.OrderBy(p => p.Offset))
            {
                if (part.Offset != end) break;
                end += part.Width;
            }
            if (end == size) return new(source, type!, size, parts, at);
        }
        return null;
    }

    private bool IsRegisterComputation(Instruction instruction)
    {
        if (instruction.Destination is not LocalVariable result || FrameSlots.OffsetOf(result) != null
            || !ArrayElementAddressRecovery.Stable(result, context)
            || instruction.MemoryAccessSize != 0 || instruction.NativeMemoryAccess != null
            || instruction.NativeMemoryLane != null || instruction.AggregateStoreSize != 0)
            return false;
        // Deliberately exclude loads, stores, calls, division, conversions involving
        // objects, and branch terminators. These can throw or change observed memory.
        if (instruction.OpCode == OpCode.Move)
            return instruction.Operands is [_, LocalVariable or Immediate];
        if (instruction.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.ShiftLeft)
            return instruction.Operands is [_, LocalVariable or Immediate, LocalVariable or Immediate]
                && (instruction.IntegerArithmeticWidth == 64 || instruction.IntegerShiftWidth == 64);
        return false;
    }
}
