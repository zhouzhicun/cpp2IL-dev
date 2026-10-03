using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;

namespace Cpp2IL.Core.Analysis.DataFlow;

/// <summary>Forward fixed-point analysis. State values must be immutable and transfer/merge monotone.
/// An unvisited predecessor is distinct from a visited predecessor with no known facts.</summary>
internal sealed class BlockDataFlow<T> where T : class
{
    internal readonly Dictionary<Block, T> Inputs = new();
    internal readonly Dictionary<Block, T> Outputs = new();

    internal BlockDataFlow(ISILControlFlowGraph cfg, T entry, Func<IReadOnlyList<T>, T> merge,
        Func<Block, T, T> transfer, Func<T, T, bool> same)
    {
        var queue = new Queue<Block>(); var queued = new HashSet<Block>();
        queue.Enqueue(cfg.EntryBlock); queued.Add(cfg.EntryBlock);
        while (queue.TryDequeue(out var block))
        {
            queued.Remove(block);
            var input = ReferenceEquals(block, cfg.EntryBlock) ? entry
                : merge(block.Predecessors.Where(Outputs.ContainsKey).Select(p => Outputs[p]).ToArray());
            Inputs[block] = input;
            var output = transfer(block, input);
            if (Outputs.TryGetValue(block, out var previous) && same(previous, output)) continue;
            Outputs[block] = output;
            foreach (var successor in block.Successors)
                if (queued.Add(successor)) queue.Enqueue(successor);
        }
    }
}
