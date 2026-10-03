using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Tests.Graphing;

public class BranchPartitionTests
{
    [Test, Combinatorial]
    public void SingleBranchPreservesInstructionSuccessors([Values] bool conditional, [Values] bool terminal)
    {
        // Include self branches, internal back edges, forward edges and a taken edge
        // identical to fallthrough. The last instruction may itself be a branch.
        foreach (var source in terminal ? new[] { 5 } : Enumerable.Range(0, 5))
        for (var target = 0; target < 6; target++)
            CheckGraph(new Dictionary<int, (int Target, bool Conditional)> { [source] = (target, conditional) });
    }

    [TestCase(0), TestCase(1), TestCase(2), TestCase(3), TestCase(4), TestCase(5), TestCase(6), TestCase(7)]
    public void RepeatedSplitsPreserveAllBranchSources(int conditionalMask)
    {
        // Three independently resolved branches may split previously resolved source
        // or target blocks. Enumerate targets without depending on block IDs/order.
        for (var first = 0; first < 6; first++)
        for (var second = 0; second < 6; second++)
        for (var third = 0; third < 6; third++)
            CheckGraph(new Dictionary<int, (int Target, bool Conditional)>
            {
                [1] = (first, (conditionalMask & 1) != 0),
                [3] = (second, (conditionalMask & 2) != 0),
                [5] = (third, (conditionalMask & 4) != 0)
            });
    }

    private static void CheckGraph(Dictionary<int, (int Target, bool Conditional)> branches)
    {
        var value = new Register(null, "X8");
        var flag = new Register(null, "FLAG");
        var body = Enumerable.Range(0, 6)
            .Select(i => new Instruction(i, OpCode.Move, value, new Immediate(i))).ToList();
        body[^1] = new Instruction(5, OpCode.Return, value);
        foreach (var (source, edge) in branches)
            body[source] = new Instruction(source, edge.Conditional ? OpCode.ConditionalJump : OpCode.Jump);
        foreach (var (source, edge) in branches)
            body[source].SetOperands(edge.Conditional ? [body[edge.Target], flag] : [body[edge.Target]]);
        var graph = new ISILControlFlowGraph(body);
        var description = string.Join(", ", branches.Select(b => $"{b.Key}->{b.Value.Target}/{b.Value.Conditional}"));
        Assert.That(graph.Blocks.SelectMany(b => b.Instructions), Is.EquivalentTo(body), description);

        foreach (var block in graph.Blocks)
        {
            Assert.That(block.Successors, Is.Unique, description);
            Assert.That(block.Predecessors, Is.Unique, description);
            var expected = new HashSet<Block>();
            if (block == graph.EntryBlock)
                expected.Add(graph.FindBlockByInstruction(body[0])!);
            else if (block != graph.ExitBlock)
            {
                Assert.That(block.Instructions, Is.Not.Empty, description);
                var last = block.Instructions[^1];
                Assert.That(block.Instructions.Take(block.Instructions.Count - 1).All(i => !branches.ContainsKey(i.Index)), Is.True, description);
                if (branches.TryGetValue(last.Index, out var edge))
                {
                    var target = graph.FindBlockByInstruction(body[edge.Target])!;
                    Assert.That(target.Instructions[0], Is.SameAs(body[edge.Target]), description);
                    Assert.That(last.Operands[0], Is.SameAs(target), description);
                    expected.Add(target);
                    if (edge.Conditional)
                        expected.Add(last.Index == 5 ? graph.ExitBlock : graph.FindBlockByInstruction(body[last.Index + 1])!);
                    Assert.That(block.BlockType, Is.EqualTo(edge.Conditional ? BlockType.TwoWay : BlockType.OneWay), description);
                }
                else
                    expected.Add(last.OpCode == OpCode.Return ? graph.ExitBlock : graph.FindBlockByInstruction(body[last.Index + 1])!);
            }
            Assert.That(block.Successors, Is.EquivalentTo(expected), description);
            Assert.That(block.Predecessors, Is.EquivalentTo(graph.Blocks.Where(b => b.Successors.Contains(block))), description);
            Assert.That(block.Dirty, Is.False, description);
        }
    }
}
