using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Graphs;

namespace Cpp2IL.Core.Analysis;

// Reassemble a complete generic value from its proved native return lanes.
// Unknown or mixed origins retain PackFloatAggregate and its explicit diagnosis.
internal static class GenericHfaSnapshotRecovery
{
    private sealed record Merge(Instruction Anchor, LocalVariable Value, IOperand[] Inputs);
    internal static bool Run(MethodAnalysisContext method, IReadOnlyDictionary<Instruction, AggregateArrayLoadRecovery.Piece> pieces)
    {
        var context = new MatchContext(method); var changed = false;
        foreach (var pack in context.Cfg.Instructions.Where(i => i.OpCode == OpCode.PackFloatAggregate).ToArray())
        {
            if (pack.Operands is not [LocalVariable result, TypeAnalysisContext type, ..]
                || NativeGenericHfaLayout.Get(method, type) is not { } layout || pack.Operands.Count != layout.Count + 2) continue;
            var plans = new List<Merge>(); var active = new HashSet<Block>(); var budget = 64;
            var value = Tuple(pack.Operands.Skip(2).ToArray(), pack);
            if (value == null) continue;
            foreach (var plan in plans)
            {
                method.Locals.Add(plan.Value);
                context.InsertBefore(plan.Anchor, new Instruction(-1, OpCode.Phi,
                    new IOperand[] { plan.Value }.Concat(plan.Inputs).ToList()) { Address = plan.Anchor.Address });
            }
            result.Type = type;
            pack.OpCode = OpCode.Move; pack.SetOperands(result, value);
            pack.AggregateStoreSize = NativeGenericValueSize.Get(method, type, 8);
            context.Rewrote(pack); changed = true;

            // Correlate ALL lanes on the same incoming edge. Independently joining
            // their types could combine pieces of different values into one T.
            // Plan first; a failed/cyclic/mixed-origin tuple never changes the graph.
            IOperand? Tuple(IOperand[] lanes, Instruction use)
            {
                if (--budget < 0) return null;
                if (lanes.All(l => l is Immediate { Value: 0 })) return new Immediate(0);
                LocalVariable? snapshot = null; var complete = true;
                for (var i = 0; i < layout.Count; i++)
                {
                    var width = layout[i].Type.FullName == "System.Single" ? 4 : 8;
                    if (Origin(lanes[i], use, width, []) is not { } part
                        || part.Offset != layout[i].Offset || part.Width != width
                        || !Inference.ReferenceTypeConstraints.Same(part.Value.Type, type)
                        || snapshot != null && !ReferenceEquals(snapshot, part.Value)) { complete = false; break; }
                    snapshot = part.Value;
                }
                if (complete && snapshot != null) return snapshot;
                var phis = new Instruction?[lanes.Length]; Block? join = null;
                for (var i = 0; i < lanes.Length; i++)
                {
                    if (lanes[i] is Immediate { Value: 0 }) continue;
                    if (lanes[i] is not LocalVariable local || !ArrayElementAddressRecovery.Stable(local, context)
                        || !context.Definitions.TryGetValue(local, out var definition) || definition.OpCode != OpCode.Phi
                        || !context.Dominates(definition, use)) return null;
                    var block = context.HomeBlock[definition];
                    if (join != null && !ReferenceEquals(join, block)
                        || definition.Operands.Count != block.Predecessors.Count + 1) return null;
                    join = block; phis[i] = definition;
                }
                if (join == null || join.Predecessors.Count == 0 || !active.Add(join)) return null;
                var incoming = new IOperand[join.Predecessors.Count];
                for (var edge = 0; edge < incoming.Length; edge++)
                {
                    var predecessor = join.Predecessors[edge];
                    var next = phis.Select(p => p?.Operands[edge + 1] ?? new Immediate(0)).ToArray();
                    // A default tuple needs no producer/dominance anchor. Nonzero
                    // snapshots must be available before the predecessor's exit.
                    if (next.All(l => l is Immediate { Value: 0 })) incoming[edge] = new Immediate(0);
                    else if (predecessor.Instructions.LastOrDefault() is not { } exit
                        || Tuple(next, exit) is not { } input) { active.Remove(join); return null; }
                    else incoming[edge] = input;
                }
                active.Remove(join);
                var merged = new LocalVariable("genericValueMerge", new Register(null, "GENERIC_VALUE_MERGE_" + method.Locals.Count + "_" + plans.Count), type);
                plans.Add(new(join.Instructions.First(i => i.OpCode == OpCode.Phi), merged, incoming));
                return merged;
            }
        }
        return changed;

        AggregateArrayLoadRecovery.Piece? Origin(IOperand operand, Instruction use, int width, HashSet<LocalVariable> seen)
        {
            if (operand is not LocalVariable local || !seen.Add(local) || seen.Count > 16
                || !ArrayElementAddressRecovery.Stable(local, context)
                || !context.Definitions.TryGetValue(local, out var definition) || !context.Dominates(definition, use)) return null;
            if (pieces.TryGetValue(definition, out var part)) return part.Width == width ? part : null;
            if (definition is not { OpCode: OpCode.Move, Operands: [_, LocalVariable copied], MemoryAccessSize: 0,
                    NativeMemoryAccess: null, NativeMemoryLane: null, NativeSimdOperation: null, IntegerToFloatBitMoveWidth: 0 }
                || definition.IntegerMoveWidth != 0 && definition.IntegerMoveWidth < width * 8
                || definition.FloatingMoveWidth != 0 && definition.FloatingMoveWidth < width * 8) return null;
            return Origin(copied, definition, width, seen);
        }
    }
}
