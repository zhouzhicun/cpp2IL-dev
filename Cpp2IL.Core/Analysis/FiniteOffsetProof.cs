using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis;

/// <summary>Bounded constant evidence through SSA copies/joins, including seeded loops.</summary>
internal static class FiniteOffsetProof
{
    private sealed class Node
    {
        public readonly HashSet<long> Values = [];
        public readonly List<Node> Users = [];
    }

    internal static bool TryCollect(MatchContext context, IOperand operand, Instruction use, out HashSet<long> values)
    {
        var root = new Node(); values = root.Values;
        var nodes = new Dictionary<LocalVariable, Node>();
        var pending = new Queue<LocalVariable>();
        var budget = 256;
        if (!Input(operand, use, -1, root)) return false;
        while (pending.TryDequeue(out var local))
        {
            var node = nodes[local]; var definition = context.Definitions[local];
            if (definition is { OpCode: OpCode.Move, Operands: [_, var source],
                    FloatingMoveWidth: 0, SimdMoveWidth: 0, IntegerToFloatBitMoveWidth: 0,
                    IntegerMoveWidth: 0 or 32 or 64 })
            {
                if (!Input(source, definition, -1, node)) return false;
            }
            else if (definition.OpCode == OpCode.Phi && definition.Operands.Count > 1
                && context.HomeBlock.TryGetValue(definition, out var home)
                && definition.Operands.Count == home.Predecessors.Count + 1)
            {
                for (var i = 1; i < definition.Operands.Count; i++)
                    if (!Input(definition.Operands[i], definition, i - 1, node)) return false;
            }
            else return false;
        }

        // Each node only gains independent constant leaves. A loop is not a new
        // source of values. Never use previously inferred local types as evidence.
        // The input budget already bounds the distinct leaves (and therefore the
        // emitted choices). Propagate each new (node, value) once rather than
        // repeatedly rescanning full sets or imposing a smaller arbitrary limit.
        var work = new Queue<(Node Node, long Value)>();
        foreach (var node in nodes.Values)
            foreach (var value in node.Values) work.Enqueue((node, value));
        while (work.TryDequeue(out var item))
        {
            foreach (var user in item.Node.Users)
                if (user.Values.Add(item.Value)) work.Enqueue((user, item.Value));
        }
        // Reject even a partially unseeded dependency graph. An undefined cycle
        // entering another join cannot be treated as an empty alternative.
        return values.Count > 0 && nodes.Values.All(n => n.Values.Count > 0);

        bool Input(IOperand input, Instruction at, int edge, Node user)
        {
            if (--budget < 0) return false;
            // These values survive all supported W/X copies without truncation.
            if (input is Immediate immediate)
            {
                if (immediate.Value is < 0 or > int.MaxValue) return false;
                user.Values.Add(immediate.Value); return true;
            }
            if (input is not LocalVariable source || context.MultiplyDefined.Contains(source)
                || !context.Definitions.TryGetValue(source, out var producer)) return false;
            if (edge < 0)
            {
                if (!context.Dominates(producer, at)) return false;
            }
            else
            {
                var predecessor = context.HomeBlock[at].Predecessors[edge];
                if (!context.HomeBlock.TryGetValue(producer, out var home)
                    || home != predecessor && !context.BlockDominators.Dominates(home, predecessor)) return false;
            }
            if (!nodes.TryGetValue(source, out var node))
            {
                nodes.Add(source, node = new Node()); pending.Enqueue(source);
            }
            node.Users.Add(user); return true;
        }
    }
}
