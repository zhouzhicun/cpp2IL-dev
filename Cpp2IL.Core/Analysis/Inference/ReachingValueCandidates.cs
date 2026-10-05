using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>One immutable CFG epoch. A candidate is a reaching definition, not a type guessed
/// from a register name. Traversal stops at the last write on each predecessor path.
/// Phi inputs must already have been lowered to edge copies.</summary>
internal sealed class ReachingValueCandidates
{
    internal sealed record Set(IReadOnlyList<Instruction> Definitions, bool HasUnknown, bool BudgetExceeded);
    private readonly ISILControlFlowGraph _graph;
    private readonly Dictionary<Instruction, (Block Block, int Position)> _positions = new();
    private readonly Dictionary<(LocalVariable, Block), List<Instruction>> _writes = new();
    private readonly Dictionary<(LocalVariable, Block), Set> _entryCache = new();
    internal Dictionary<LocalVariable, List<Instruction>> Definitions { get; } = new();
    internal Dictionary<LocalVariable, List<Instruction>> Uses { get; } = new();
    internal int TraversedBlocks { get; private set; }
    private readonly int _budget;

    internal ReachingValueCandidates(ISILControlFlowGraph graph, int budget = 4096)
    {
        _graph = graph; _budget = budget;
        foreach (var block in graph.Blocks)
            for (var position = 0; position < block.Instructions.Count; position++)
            {
                var instruction = block.Instructions[position]; _positions.Add(instruction, (block, position));
                if (instruction.Destination is LocalVariable destination)
                {
                    if (!Definitions.TryGetValue(destination, out var definitions)) Definitions[destination] = definitions = [];
                    definitions.Add(instruction);
                    if (!_writes.TryGetValue((destination, block), out var writes)) _writes[(destination, block)] = writes = [];
                    writes.Add(instruction);
                }
                foreach (var local in OperandLocals.ReadUses(instruction).Distinct())
                {
                    if (!Uses.TryGetValue(local, out var uses)) Uses[local] = uses = [];
                    uses.Add(instruction);
                }
            }
    }

    internal Set Before(LocalVariable local, Instruction use)
    {
        if (!_positions.TryGetValue(use, out var site)) return new([], true, false);
        if (_writes.TryGetValue((local, site.Block), out var writes))
        {
            var lo = 0; var hi = writes.Count;
            while (lo < hi)
            {
                var mid = (lo + hi) / 2;
                if (_positions[writes[mid]].Position < site.Position) lo = mid + 1; else hi = mid;
            }
            if (lo > 0) return new([writes[lo - 1]], false, false);
        }
        return AtEntry(local, site.Block);
    }

    private Set AtEntry(LocalVariable local, Block block)
    {
        if (_entryCache.TryGetValue((local, block), out var cached)) return cached;
        var definitions = new HashSet<Instruction>(); var visited = new HashSet<Block>();
        var work = new Queue<Block>(block.Predecessors);
        var unknown = ReferenceEquals(block, _graph.EntryBlock) || block.Predecessors.Count == 0;
        var exceeded = false;
        while (work.TryDequeue(out var predecessor))
        {
            if (!visited.Add(predecessor)) continue;
            TraversedBlocks++;
            if (visited.Count > _budget || TraversedBlocks > 100_000 || definitions.Count >= 64) { exceeded = true; break; }
            if (_writes.TryGetValue((local, predecessor), out var writes))
                definitions.Add(writes[^1]);
            else
            {
                if (ReferenceEquals(predecessor, _graph.EntryBlock) || predecessor.Predecessors.Count == 0) unknown = true;
                foreach (var prior in predecessor.Predecessors) work.Enqueue(prior);
            }
        }
        var result = new Set(definitions.ToArray(), unknown || definitions.Count == 0 || exceeded, exceeded);
        // Bound per-epoch memory; an evicted query is recomputed without changing its answer.
        if (_entryCache.Count < 1024) _entryCache[(local, block)] = result;
        return result;
    }
}
