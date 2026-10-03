using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;

namespace Cpp2IL.Core.Tests.Analysis;

public class DominatorWorklistTests
{
    // Independent oracle: a dominates b iff removing a makes b unreachable from entry.
    // Include irreducible loops, self edges, diamonds and a disconnected exit.
    [TestCase(17, 40)]
    [TestCase(912, 80)]
    [TestCase(381, 120)]
    [TestCase(720, 200)]
    public void WorklistMatchesReachabilityOracle(int seed, int count)
    {
        var graph = new ISILControlFlowGraph([]);
        graph.EntryBlock.Successors.Clear(); graph.ExitBlock.Predecessors.Clear();
        graph.Blocks = [graph.EntryBlock, .. Enumerable.Range(0, count).Select(i => new Block { ID = i + 2 }), graph.ExitBlock];
        void Edge(Block from, Block to)
        {
            if (from.Successors.Contains(to)) return;
            from.Successors.Add(to); to.Predecessors.Add(from);
        }
        for (var i = 0; i < count; i++) Edge(graph.Blocks[i], graph.Blocks[i + 1]);
        var random = new Random(seed);
        for (var i = 1; i <= count; i++)
            for (var j = 0; j < 2; j++) Edge(graph.Blocks[i], graph.Blocks[random.Next(1, count + 1)]);
        var dominators = new DominatorInfo(graph);
        foreach (var removed in graph.Blocks.Take(count + 1))
        {
            var reached = new HashSet<Block>(); var queue = new Queue<Block>();
            if (removed != graph.EntryBlock) queue.Enqueue(graph.EntryBlock);
            while (queue.TryDequeue(out var current))
            {
                if (!reached.Add(current)) continue;
                foreach (var next in current.Successors) if (next != removed) queue.Enqueue(next);
            }
            foreach (var target in graph.Blocks.Take(count + 1))
                Assert.That(dominators.Dominates(removed, target), Is.EqualTo(!reached.Contains(target)),
                    $"seed={seed}, a={removed.ID}, b={target.ID}");
        }
        Assert.That(dominators.Dominators[graph.ExitBlock], Is.EquivalentTo(new[] { graph.ExitBlock }));
        foreach (var target in graph.Blocks)
        {
            var strict = dominators.Dominators[target].Where(b => b != target).ToArray();
            var immediate = strict.SingleOrDefault(b => strict.All(other => dominators.Dominates(other, b)));
            Assert.That(dominators.ImmediateDominators[target], Is.SameAs(immediate));
            foreach (var candidate in graph.Blocks)
            {
                var frontier = target.Predecessors.Any(p => dominators.Dominates(candidate, p))
                    && (candidate == target || !dominators.Dominates(candidate, target));
                Assert.That(dominators.DominanceFrontier[candidate].Contains(target), Is.EqualTo(frontier));
            }
        }
    }
}
