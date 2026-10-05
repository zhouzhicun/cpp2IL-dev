using System.Collections;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>
/// A use bound may narrow a definition only when the use has already been reached,
/// or must be reached from that definition. Copies across a conditional branch are
/// still value equalities, but do not make its receiver prototype a global type fact.
/// </summary>
internal sealed class ReferenceUseScope
{
    private static readonly ConditionalWeakTable<ISILControlFlowGraph, Topology> Cache = new();
    private readonly ISILControlFlowGraph _graph;
    private readonly Dictionary<LocalVariable, List<Instruction>> _definitions;
    private readonly Dictionary<Instruction, Block> _blocks;
    private readonly Dictionary<Instruction, int> _positions = new();
    private readonly Dictionary<LocalVariable, List<(Block Block, int Position)>> _uses = new();
    private readonly Dictionary<LocalVariable, bool> _validDefinitions = new();
    private Topology? _topology;

    internal ReferenceUseScope(ISILControlFlowGraph graph, Dictionary<LocalVariable, List<Instruction>> definitions)
    {
        _graph = graph;
        _definitions = definitions;
        _blocks = new();
        foreach (var block in graph.Blocks)
            for (var position = 0; position < block.Instructions.Count; position++)
            {
                var instruction = block.Instructions[position];
                _blocks[instruction] = block;
                _positions[instruction] = position;
                for (var index = 0; index < instruction.Operands.Count; index++)
                {
                    var operand = instruction.Operands[index];
                    var destinationIndex = instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
                    if (index == destinationIndex && operand is LocalVariable && ReferenceEquals(instruction.Destination, operand)) continue;
                    var useBlock = block;
                    var usePosition = position;
                    // A phi reads each input on its predecessor edge, not on all
                    // paths into the join. Preserve that distinction for SSA copies.
                    if (instruction.OpCode == OpCode.Phi && index > 0
                        && instruction.Operands.Count == block.Predecessors.Count + 1)
                    {
                        useBlock = block.Predecessors[index - 1];
                        usePosition = int.MaxValue;
                    }
                    foreach (var local in OperandLocals.Read(operand))
                    {
                        if (!_uses.TryGetValue(local, out var uses)) _uses[local] = uses = [];
                        uses.Add((useBlock, usePosition));
                    }
                }
            }
    }

    internal bool Contains(LocalVariable local, Instruction use)
    {
        if (!_blocks.TryGetValue(use, out var useBlock)) return false;
        if (!_definitions.TryGetValue(local, out var definitions))
            return Covers(useBlock, _graph.EntryBlock);
        if (!_validDefinitions.TryGetValue(local, out var valid))
        {
            valid = definitions.Count == 1 && _blocks.TryGetValue(definitions[0], out var definitionBlock)
                && (!_uses.TryGetValue(local, out var uses) || uses.All(site => ReferenceEquals(site.Block, definitionBlock)
                    ? site.Position > _positions[definitions[0]] : TopologyOf().Dominates(definitionBlock, site.Block)));
            _validDefinitions[local] = valid;
        }
        if (!valid) return false;
        return definitions.All(definition => _blocks.TryGetValue(definition, out var block) && Covers(useBlock, block));
    }

    private bool Covers(Block use, Block definition)
    {
        if (ReferenceEquals(use, definition)) return true;
        return TopologyOf().Covers(use, definition);
    }

    private Topology TopologyOf()
    {
        if (_topology == null)
        {
            _topology = Cache.GetValue(_graph, _ => new());
            _topology.Refresh(_graph);
        }
        return _topology;
    }

    // Only topology is cached between inference rounds. Instruction positions and
    // definitions are rebuilt for each solve. Exact edge identity invalidates the
    // cache after CFG edits, without relying on a possibly stale DominatorInfo.
    private sealed class Topology
    {
        private Block? _entry;
        private Block[] _blocks = [];
        private Block[][] _successors = [];
        // Retained analysis contexts can contain very large CFGs. Bound both caches
        // and use packed bits, rather than retaining quadratic sets of Block objects.
        private const int MaxCachedRegions = 64;
        private readonly Dictionary<Block, BitArray> _scopes = new();
        private readonly Dictionary<Block, BitArray> _dominated = new();
        private readonly Queue<Block> _scopeOrder = new(), _dominatedOrder = new();
        private Dictionary<Block, List<Block>> _predecessors = new();
        private Dictionary<Block, int> _indices = new();
        private HashSet<Block> _reachable = [];

        internal void Refresh(ISILControlFlowGraph graph)
        {
            if (ReferenceEquals(_entry, graph.EntryBlock) && _blocks.Length == graph.Blocks.Count
                && _blocks.Select((block, i) => ReferenceEquals(block, graph.Blocks[i])
                    && _successors[i].SequenceEqual(block.Successors)).All(equal => equal)) return;
            _entry = graph.EntryBlock;
            _blocks = graph.Blocks.ToArray();
            _successors = _blocks.Select(block => block.Successors.ToArray()).ToArray();
            _scopes.Clear();
            _dominated.Clear();
            _scopeOrder.Clear(); _dominatedOrder.Clear();
            _reachable = ReachableWithout(null);
            _indices = _reachable.Select((block, index) => (block, index)).ToDictionary(pair => pair.block, pair => pair.index);
            _predecessors = _reachable.ToDictionary(block => block, _ => new List<Block>());
            foreach (var block in _reachable)
                foreach (var successor in block.Successors) _predecessors[successor].Add(block);
        }

        internal bool Covers(Block use, Block definition) => _indices.TryGetValue(definition, out var index) && Scope(use)[index];

        private BitArray Scope(Block use)
        {
            if (_scopes.TryGetValue(use, out var cached)) return cached;
            var result = new BitArray(_indices.Count);
            Retain(_scopes, _scopeOrder, use, result);
            if (!_reachable.Contains(use)) return result;

            // Definitions dominated by this use are reached only through its region.
            result.Or(Dominated(use));

            // Least fixed point: every successor must already guarantee reaching
            // the use. An exit or a cycle that can avoid it is never admitted.
            var guaranteed = new HashSet<Block> { use };
            var remaining = _reachable.ToDictionary(block => block, block => block.Successors.Count);
            var queue = new Queue<Block>();
            queue.Enqueue(use);
            while (queue.TryDequeue(out var block))
                foreach (var predecessor in _predecessors[block])
                    if (!guaranteed.Contains(predecessor) && --remaining[predecessor] == 0)
                    {
                        guaranteed.Add(predecessor);
                        queue.Enqueue(predecessor);
                    }
            foreach (var block in guaranteed) result[_indices[block]] = true;
            return result;
        }

        internal bool Dominates(Block definition, Block use) => _indices.TryGetValue(use, out var index) && Dominated(definition)[index];

        private BitArray Dominated(Block definition)
        {
            if (_dominated.TryGetValue(definition, out var cached)) return cached;
            var avoiding = ReachableWithout(definition);
            var result = new BitArray(_indices.Count);
            foreach (var block in _reachable)
                if (!avoiding.Contains(block)) result[_indices[block]] = true;
            Retain(_dominated, _dominatedOrder, definition, result);
            return result;
        }

        private static void Retain(Dictionary<Block, BitArray> cache, Queue<Block> order, Block block, BitArray value)
        {
            if (cache.Count >= MaxCachedRegions) cache.Remove(order.Dequeue());
            cache[block] = value; order.Enqueue(block);
        }

        private HashSet<Block> ReachableWithout(Block? excluded)
        {
            var reached = new HashSet<Block>();
            var queue = new Queue<Block>();
            if (_entry != null && !ReferenceEquals(_entry, excluded)) queue.Enqueue(_entry);
            while (queue.TryDequeue(out var block))
            {
                if (!reached.Add(block)) continue;
                foreach (var successor in block.Successors)
                    if (!ReferenceEquals(successor, excluded)) queue.Enqueue(successor);
            }
            return reached;
        }
    }
}
