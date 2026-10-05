using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Tests.Analysis;

public class CallBlockMergeTests
{
    private static void CheckTopology(ISILControlFlowGraph graph)
    {
        Assert.That(graph.Blocks, Does.Contain(graph.EntryBlock));
        Assert.That(graph.Blocks, Does.Contain(graph.ExitBlock));
        foreach (var block in graph.Blocks)
        {
            foreach (var successor in block.Successors)
            {
                Assert.That(graph.Blocks, Does.Contain(successor));
                Assert.That(successor.Predecessors, Does.Contain(block));
            }
            foreach (var predecessor in block.Predecessors)
            {
                Assert.That(graph.Blocks, Does.Contain(predecessor));
                Assert.That(predecessor.Successors, Does.Contain(block));
            }
        }
        Assert.That(graph.Instructions.Distinct(), Is.EquivalentTo(graph.Blocks.SelectMany(b => b.Instructions).Distinct()));
    }

    [TestCase(1)] [TestCase(2)] [TestCase(3)] [TestCase(20)]
    public void CallChainsKeepEveryInstructionInOneSurvivingBlock(int count)
    {
        var code = Enumerable.Range(0, count).Select(n => new Instruction(n, OpCode.CallVoid, new Immediate(100 + n))).ToList();
        code.Add(new(count, OpCode.Return));
        var graph = new ISILControlFlowGraph(code);
        graph.MergeCallBlocks();
        CheckTopology(graph);
        Assert.That(graph.Blocks.Count(b => b.Instructions.Count != 0), Is.EqualTo(1));
        Assert.That(graph.Instructions, Is.EqualTo(code));
        graph.MergeCallBlocks();
        CheckTopology(graph);
        Assert.That(graph.Instructions, Is.EqualTo(code));
    }

    [Test]
    public void SharedSuccessorIsNotDuplicatedOrMovedIntoOneIncomingPath()
    {
        var graph = new ISILControlFlowGraph([]);
        graph.Blocks.RemoveAll(b => b != graph.EntryBlock && b != graph.ExitBlock);
        graph.EntryBlock.Successors.Clear(); graph.ExitBlock.Predecessors.Clear();
        var left = new Block { ID = 10, BlockType = BlockType.Call };
        var right = new Block { ID = 11, BlockType = BlockType.Call };
        var join = new Block { ID = 12, BlockType = BlockType.Call };
        foreach (var b in new[] { left, right, join })
        {
            b.Instructions.Add(new(b.ID, OpCode.CallVoid, new Immediate(b.ID)));
            graph.Blocks.Add(b);
        }
        void Link(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        Link(graph.EntryBlock, left); Link(graph.EntryBlock, right);
        Link(left, join); Link(right, join); Link(join, graph.ExitBlock);
        graph.MergeCallBlocks();
        CheckTopology(graph);
        Assert.That(join.Predecessors, Is.EquivalentTo(new[] { left, right }));
        Assert.That(left.Instructions, Has.Count.EqualTo(1));
        Assert.That(right.Instructions, Has.Count.EqualTo(1));
    }

    [Test]
    public void ACallLoopRetainsItsBackEdgeAndTerminatesMerging()
    {
        var graph = new ISILControlFlowGraph([]);
        graph.Blocks.RemoveAll(b => b != graph.EntryBlock && b != graph.ExitBlock);
        graph.EntryBlock.Successors.Clear(); graph.ExitBlock.Predecessors.Clear();
        var a = new Block { ID = 10, BlockType = BlockType.Call };
        var b = new Block { ID = 11, BlockType = BlockType.Call };
        a.Instructions.Add(new(0, OpCode.CallVoid, new Immediate(100)));
        b.Instructions.Add(new(1, OpCode.CallVoid, new Immediate(200)));
        graph.Blocks.AddRange([a, b]);
        graph.EntryBlock.Successors.Add(a); a.Predecessors.Add(graph.EntryBlock);
        a.Successors.Add(b); b.Predecessors.Add(a); b.Successors.Add(a); a.Predecessors.Add(b);
        graph.MergeCallBlocks();
        CheckTopology(graph);
        Assert.That(a.Instructions, Has.Count.EqualTo(2));
        Assert.That(a.Successors, Is.EqualTo(new[] { a }));
        Assert.That(a.Predecessors, Is.EquivalentTo(new[] { graph.EntryBlock, a }));
    }
}
