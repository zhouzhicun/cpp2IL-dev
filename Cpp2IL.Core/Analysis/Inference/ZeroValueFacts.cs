using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>Prove zero bits from unique constant/copy/phi definitions, independently
/// of their consumers' reference or scalar interpretation. Boxing is not zero.</summary>
internal sealed class ZeroValueFacts(ISILControlFlowGraph graph, IEnumerable<LocalVariable> parameters)
{
    private sealed class Node
    {
        internal readonly List<Node> Inputs = [], Users = [];
        internal bool Unknown, Anchored;
    }
    private readonly Dictionary<LocalVariable, Instruction[]> _definitions = graph.Instructions
        .Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
        .ToDictionary(g => g.Key, g => g.ToArray());
    private readonly HashSet<LocalVariable> _mutable = new(MutableValueStorage.Collect(graph).Concat(parameters));
    private readonly Dictionary<LocalVariable, bool> _cache = new();

    internal bool IsZero(LocalVariable root)
    {
        if (_cache.TryGetValue(root, out var known)) return known;
        var nodes = new Dictionary<LocalVariable, Node>(); var pending = new Queue<LocalVariable>();
        Node Get(LocalVariable local)
        {
            if (nodes.TryGetValue(local, out var node)) return node;
            nodes.Add(local, node = new()); pending.Enqueue(local); return node;
        }
        Get(root);
        while (pending.TryDequeue(out var local))
        {
            var node = nodes[local];
            if (nodes.Count > 512 || _mutable.Contains(local) || FrameSlots.OffsetOf(local) != null
                || !_definitions.TryGetValue(local, out var definitions) || definitions.Length != 1)
            { node.Unknown = true; continue; }
            var definition = definitions[0];
            if (definition.OpCode != OpCode.Phi && definition is not
                { OpCode: OpCode.Move, Operands.Count: 2, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    NativeMemoryLane: null, AggregateStoreSize: 0, IntegerMoveWidth: 0 or 32 or 64,
                    FloatingMoveWidth: 0, SimdMoveWidth: 0, IntegerToFloatBitMoveWidth: 0 })
            { node.Unknown = true; continue; }
            if (definition.Operands.Count < 2) { node.Unknown = true; continue; }
            foreach (var input in definition.Operands.Skip(1))
            {
                if (input is Immediate { Value: 0 }) node.Anchored = true;
                else if (input is LocalVariable source)
                {
                    var dependency = Get(source); node.Inputs.Add(dependency); dependency.Users.Add(node);
                }
                else node.Unknown = true;
            }
        }
        // Every cyclic component must reach an actual zero producer. An empty
        // cycle or an unknown incoming edge is not evidence for a null/zero value.
        Propagate(false);
        foreach (var node in nodes.Values) if (!node.Anchored) node.Unknown = true;
        Propagate(true);
        foreach (var (local, node) in nodes) _cache[local] = !node.Unknown && node.Anchored;
        return _cache[root];

        void Propagate(bool unknown)
        {
            var work = new Queue<Node>(nodes.Values.Where(n => unknown ? n.Unknown : n.Anchored));
            while (work.TryDequeue(out var node))
                foreach (var user in node.Users)
                {
                    if (unknown ? user.Unknown : user.Anchored) continue;
                    if (unknown) user.Unknown = true; else user.Anchored = true;
                    work.Enqueue(user);
                }
        }
    }
}
