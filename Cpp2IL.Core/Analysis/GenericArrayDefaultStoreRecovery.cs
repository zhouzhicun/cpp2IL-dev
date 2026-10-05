using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Recover default(T) only from a complete zeroed native element. The registered
// body supplies its physical size; the managed operation still uses open T.
internal static class GenericArrayDefaultStoreRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.GenericParameters.Count == 0 && method.DeclaringType?.GenericParameters.Count is not > 0) return false;
        var cfg = method.ControlFlowGraph!;
        if (!cfg.Instructions.Any(Candidate)) return false;
        var context = new MatchContext(method); var changed = false;
        foreach (var block in cfg.Blocks)
        for (var start = 0; start < block.Instructions.Count; start++)
        {
            if (!Candidate(block.Instructions[start])) continue;
            var stores = new List<Instruction>(); var ranges = new SortedDictionary<long, int>();
            ArrayAccess? access = null; TypeAnalysisContext? type = null; long size = 0;
            // No calls, reads or register/address redefinitions may intervene.
            // Probe transactionally: incomplete coverage never changes the graph.
            for (var at = start; at < block.Instructions.Count && at - start < 128; at++)
            {
                var store = block.Instructions[at];
                if (store.OpCode == OpCode.Nop) continue;
                if (!Candidate(store)
                    || AggregateArrayStoreRecovery.CheckedRegion((MemoryOperand)store.Operands[0], store.MemoryAccessSize, store, context) is not { } region
                    || !region.Element.HasAnyGenericParameters()) break;
                if (access == null)
                {
                    access = region.Access; type = region.Element;
                    size = NativeGenericValueSize.Get(method, type, method.AppContext.Binary.PointerSizeBytes);
                    if (size is <= 0 or > 4096) break;
                }
                if (!ReferenceEquals(access.Array, region.Access.Array) || !ReferenceEquals(access.Index, region.Access.Index)
                    || !Inference.ReferenceTypeConstraints.Same(type!, region.Element)
                    || region.Offset < 0 || region.Offset > size - store.MemoryAccessSize
                    || ranges.Any(p => p.Key < region.Offset + store.MemoryAccessSize && region.Offset < p.Key + p.Value)) break;
                ranges.Add(region.Offset, store.MemoryAccessSize); stores.Add(store);
                long end = 0;
                foreach (var (offset, width) in ranges) { if (offset != end) break; end += width; }
                if (end != size) continue;
                var first = stores[0];
                var managed = AggregateArrayStoreRecovery.ManagedIndex(access, first, context);
                var value = new LocalVariable("defaultElement", new Register(null, "GENERIC_DEFAULT_" + method.Locals.Count), type);
                method.Locals.Add(value);
                // Explicitly initialize here: a loop must not reuse a previous iteration's value.
                context.InsertBefore(first, new(-1, OpCode.Move, value, new Immediate(0)) { Address = first.Address });
                var recovered = new Instruction(-1, OpCode.Move, managed, value)
                    { Address = first.Address, AggregateStoreSize = size };
                context.InsertBefore(first, recovered);
                method.InstructionEvidence?.RecordRecognition(nameof(GenericArrayDefaultStoreRecovery), stores, recovered, cfg);
                // Retire only the proved working projection; the evidence archive
                // retains every original store and its link to this managed operation.
                foreach (var covered in stores)
                { covered.OpCode = OpCode.Nop; covered.SetOperands(); context.Rewrote(covered); }
                changed = true; start = block.Instructions.IndexOf(store); break;
            }
        }
        return changed;
    }

    private static bool Candidate(Instruction instruction)
        => instruction is { OpCode: OpCode.Move, Operands: [MemoryOperand, Immediate { Value: 0 }],
            MemoryAccessSize: > 0, NativeMemoryLane: null, NativeSimdOperation: null,
            NativeMemoryAccess: { Ordered: false, Signed: false } native }
            && native.ByteCount == instruction.MemoryAccessSize && native.RegisterWidth >= native.ByteCount * 8;
}
