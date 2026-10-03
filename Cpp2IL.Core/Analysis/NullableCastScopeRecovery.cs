using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// A reference's type cannot change while its identity is stable. At a join,
// retain a tested type when every reaching path proved either that type or null.
internal static class NullableCastScopeRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var context = new MatchContext(method);
        var graph = context.Cfg;
        var storage = MutableValueStorage.Collect(graph);
        var reachable = Reachable(graph.EntryBlock, []);
        var changed = false;
        foreach (var test in graph.Instructions.ToArray())
        {
            if (test is not { OpCode: OpCode.IsInst,
                    Operands: [LocalVariable instance, TypeAnalysisContext target, LocalVariable subject] }
                || target.IsValueType || subject.Type is { IsValueType: true } or WrappedTypeAnalysisContext
                || subject.Type != null && Inference.ReferenceTypeConstraints.Same(subject.Type, target)
                || context.MultiplyDefined.Contains(subject) || context.MultiplyDefined.Contains(instance)
                || storage.Contains(subject) || storage.Contains(instance)
                || !context.HomeBlock.TryGetValue(test, out var home)
                || NullSuccessor(home, instance, nonNull: true, home.Instructions.IndexOf(test)) is not { } success) continue;
            if (context.Definitions.TryGetValue(subject, out var source))
            {
                if (!context.Dominates(source, test)) continue;
            }
            else if (!method.ParameterLocals.Contains(subject)) continue;

            var provedEdges = new HashSet<(Block From, Block To)> { (home, success) };
            foreach (var block in graph.Blocks)
                if (block.Instructions.Count != 0
                    && (source == null || context.Dominates(source, block.Instructions[^1]))
                    && NullSuccessor(block, subject, nonNull: false,
                        source != null && context.HomeBlock[source] == block ? block.Instructions.IndexOf(source) : -1, context, test) is { } nullPath)
                    provedEdges.Add((block, nullPath));
            // Traverse paths on which no proof was seen. Any reachable block
            // outside this set has a proof on every incoming path, including loops.
            var unproved = Reachable(graph.EntryBlock, provedEdges);
            // Re-entering a producer in a loop obtains a new object identity.
            // No proof from a previous iteration may survive that definition.
            if (source != null) unproved.UnionWith(Reachable(context.HomeBlock[source], provedEdges));
            foreach (var block in graph.Blocks.ToArray())
            {
                if (!reachable.Contains(block) || unproved.Contains(block)) continue;
                var uses = block.Instructions.Where(i => i.OpCode is not (OpCode.Phi or OpCode.IsInst)
                    && MatchContext.ReadLocals(i).Contains(subject)).ToArray();
                if (uses.Length == 0 || source != null && !context.Dominates(source, uses[0])) continue;
                var typed = instance;
                Instruction? added = null;
                if (!context.Dominates(test, uses[0]))
                {
                    typed = new LocalVariable("checkedReference", new Register(null, "CHECKED_REFERENCE_" + method.Locals.Count), target);
                    added = new(-1, OpCode.IsInst, typed, target, subject) { Address = uses[0].Address };
                }
                var updated = false;
                foreach (var use in uses) updated |= CastScopeTypePropagation.Retarget(use, subject, typed);
                if (!updated) continue;
                if (added != null)
                {
                    method.Locals.Add(typed);
                    block.Instructions.Insert(block.Instructions.IndexOf(uses[0]), added);
                }
                changed = true;
            }
        }
        return changed;
    }

    private static HashSet<Block> Reachable(Block entry, HashSet<(Block From, Block To)> stopped)
    {
        var seen = new HashSet<Block> { entry };
        var pending = new Queue<Block>(); pending.Enqueue(entry);
        while (pending.Count != 0)
        {
            var block = pending.Dequeue();
            foreach (var next in block.Successors)
                if (!stopped.Contains((block, next)) && seen.Add(next)) pending.Enqueue(next);
        }
        return seen;
    }

    private static Block? NullSuccessor(Block block, LocalVariable value, bool nonNull, int after = -1,
        MatchContext? context = null, Instruction? identityAt = null)
    {
        if (block.BlockType != BlockType.TwoWay || block.Instructions.Count == 0
            || block.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [Block taken, LocalVariable condition] }
            || block.Successors.Count != 2 || !block.Successors.Contains(taken)) return null;
        var inverted = false;
        for (var i = block.Instructions.Count - 2; i > after; i--)
        {
            var instruction = block.Instructions[i];
            if (!ReferenceEquals(instruction.Destination, condition)) continue;
            if (instruction is { OpCode: OpCode.Not, Operands: [_, LocalVariable inner] })
            { condition = inner; inverted = !inverted; continue; }
            if (instruction is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, IntegerComparisonWidth: 0 or 64,
                    Operands: [_, LocalVariable tested, Immediate { Value: 0 }] }
                || !ReferenceEquals(tested, value) && (context == null || identityAt == null
                    || !context.SameValue(tested, instruction, value, identityAt))) return null;
            var jumpOnNonNull = (instruction.OpCode == OpCode.CheckNotEqual) != inverted;
            return jumpOnNonNull == nonNull ? taken : block.Successors.Single(s => !ReferenceEquals(s, taken));
        }
        return null;
    }
}
