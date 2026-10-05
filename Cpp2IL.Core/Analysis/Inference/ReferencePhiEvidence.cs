using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>Phi/copy cycles contribute no evidence of their own. Propagate only independent leaves.</summary>
internal static class ReferencePhiEvidence
{
    private sealed class Node
    {
        public readonly HashSet<TypeAnalysisContext> Types = [];
        public readonly List<Node> Users = [];
        public bool Unknown;
    }

    internal static Dictionary<LocalVariable, List<TypeAnalysisContext>> Collect(
        Dictionary<LocalVariable, List<Instruction>> definitions, int pointerWidth,
        Func<Instruction, TypeAnalysisContext?> producedType)
    {
        var nodes = new Dictionary<LocalVariable, Node>();
        var pending = new Queue<LocalVariable>();
        Node Get(LocalVariable local)
        {
            if (nodes.TryGetValue(local, out var old)) return old;
            var node = new Node(); nodes.Add(local, node); pending.Enqueue(local); return node;
        }
        foreach (var (local, body) in definitions)
            if (body.Count == 1 && body[0].OpCode == OpCode.Phi) Get(local);
        while (pending.TryDequeue(out var local))
        {
            var node = nodes[local];
            var definition = definitions.TryGetValue(local, out var body) && body.Count == 1 ? body[0] : null;
            if (definition?.OpCode == OpCode.Phi)
            {
                if (definition.Operands.Count < 2) node.Unknown = true;
                foreach (var source in definition.Operands.Skip(1)) Input(source, node);
            }
            else if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }
                && (definition.IntegerMoveWidth == 0 || definition.IntegerMoveWidth == pointerWidth))
                Input(source, node);
            else if (definition is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] }) { }
            else
            {
                // A consumer guess for an unresolved memory read is not a producer.
                // Exact metadata producers supersede an older provisional local type.
                var produced = definition == null ? null : producedType(definition);
                // This collection runs before the current solve retracts obsolete
                // use bounds. A previous branch-local consumer guess is not an
                // independent leaf and must never be promoted to an exact phi fact.
                var inferredOnly = local.ReferenceTypeResolution is { } resolution
                    && !resolution.Evidence.Any(e => e.Priority >= ReferenceTypeConstraints.Producer);
                var type = produced ?? (inferredOnly ? local.ReferenceTypeSeed : local.Type);
                if (body is { Count: > 1 } || local.ReferenceTypeResolution?.PendingSource == true
                    || !ReferenceTypeConstraints.IsReference(type)) node.Unknown = true;
                else node.Types.Add(type!);
            }
        }
        // Finite sets grow monotonically through the graph, even for several mutually
        // recursive joins. No previous phi result is used as a seed or promoted to Exact.
        var work = new Queue<Node>(nodes.Values); var queued = nodes.Values.ToHashSet();
        while (work.TryDequeue(out var node))
        {
            queued.Remove(node);
            foreach (var user in node.Users)
            {
                var changed = node.Unknown && !user.Unknown;
                user.Unknown |= node.Unknown;
                foreach (var type in node.Types) changed |= user.Types.Add(type);
                if (changed && queued.Add(user)) work.Enqueue(user);
            }
        }
        return nodes.Where(p => !p.Value.Unknown && p.Value.Types.Count > 0)
            .ToDictionary(p => p.Key, p => p.Value.Types.ToList());

        void Input(IOperand source, Node user)
        {
            if (source is LocalVariable input) Get(input).Users.Add(user);
            else if (source is not Immediate { Value: 0 }) user.Unknown = true;
        }
    }
}
