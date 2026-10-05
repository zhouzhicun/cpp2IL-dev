using System;
using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Tests.Analysis;

public partial class ArrayInductionAddressRecoveryTests
{
    private Flow JoinedBounds(string mutation)
    {
        var flow = ByteOffsetFlow();
        var cfg = flow.Method.ControlFlowGraph!;
        var join = flow.Guard.Successors.Single(b => b.Instructions.Any(i => i.Index == 12));
        var exit = flow.Guard.Successors.Single(b => b != join);
        foreach (var successor in flow.Guard.Successors) successor.Predecessors.Remove(flow.Guard);
        flow.Guard.Successors.Clear();
        var left = new Block { ID = cfg.Blocks.Count };
        var right = new Block { ID = cfg.Blocks.Count + 1 };
        cfg.Blocks.Add(left); cfg.Blocks.Add(right);
        void Edge(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }
        LocalVariable L(string name) { var l = new LocalVariable(name, new Register(null, name), _app.SystemTypes.SystemInt64Type); flow.Method.Locals.Add(l); return l; }
        var choose = L("choose");
        flow.Guard.Instructions = [new(-1, OpCode.CheckEqual, choose, flow.Index, new Immediate(0)),
            new(-1, OpCode.ConditionalJump, left, choose)];
        Edge(flow.Guard, left); Edge(flow.Guard, right);
        foreach (var block in new[] { left, right })
        {
            var length = L("length" + block.ID); var bad = L("bad" + block.ID);
            var array = block == right && mutation == "other_array" ? flow.Method.ParameterLocals[1] : flow.Array;
            var index = block == right && mutation == "other_index" ? flow.Method.ParameterLocals[2] : flow.Index;
            block.Instructions = [new(-1, OpCode.Move, length, new ArrayLength(array)),
                new(-1, block == right && mutation == "signed" ? OpCode.CheckGreaterOrEqual : OpCode.CheckGreaterOrEqualUnsigned, bad, index, length)
                    { IntegerComparisonWidth = block == right && mutation == "word" ? 32 : 64 },
                new(-1, OpCode.ConditionalJump, exit, bad)];
            Edge(block, join); Edge(block, exit);
        }
        if (mutation == "unchecked") right.Instructions = [new(-1, OpCode.Jump, join)];
        if (mutation == "cycle") { Edge(join, join); }
        if (mutation == "redefined")
            join.Instructions.Insert(0, new(-1, OpCode.Move, flow.Index, new Immediate(100)));
        return flow;
    }

    [TestCase("valid", true)] [TestCase("unchecked", false)]
    [TestCase("other_array", false)] [TestCase("other_index", false)]
    [TestCase("signed", false)] [TestCase("word", false)]
    [TestCase("cycle", false)] [TestCase("redefined", false)]
    public void JoinedBranchesNeedBoundsForEveryIncomingPath(string mutation, bool expected)
    {
        var flow = JoinedBounds(mutation);
        var before = flow.Method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(ArrayByteOffsetInductionRecovery.Run(flow.Method), Is.EqualTo(expected));
        if (!expected) Assert.That(flow.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
        else Assert.That(ArrayByteOffsetInductionRecovery.Run(flow.Method), Is.False);
    }

    [Test]
    public void JoinedBoundsRecoveredFieldsExecuteLikeOriginalCopy()
    {
        var flow = JoinedBounds("valid");
        Assert.That(ArrayByteOffsetInductionRecovery.Run(flow.Method), Is.True);
        Assert.That(ArrayFieldStoreRecovery.Run(flow.Method), Is.True);
        ArrayRecovery.Run(flow.Method);
        SsaForm.Remove(flow.Method); CopyCoalescer.Run(flow.Method); Simplifier.Simplify(flow.Method);
        DeadCodeEliminator.Run(flow.Method); LocalVariables.RemoveUnused(flow.Method);
        var run = new AggregateExecutionHarness(_app).Emit(flow.Method).GetMethod("Copy")!;
        var destinationType = run.GetParameters()[0].ParameterType.GetElementType()!;
        var sourceType = run.GetParameters()[1].ParameterType.GetElementType()!;
        for (var length = 0; length < 7; length++)
        for (var count = 0; count < 8; count++)
        {
            var destination = Array.CreateInstance(destinationType, length);
            var source = Array.CreateInstance(sourceType, length);
            for (var i = 0; i < length; i++)
            { var n = 0; source.SetValue(AggregateExecutionHarness.Make(sourceType, [i + 1f, i + 7f], ref n), i); }
            run.Invoke(null, [destination, source, count, Activator.CreateInstance(sourceType)]);
            for (var i = 0; i < length; i++)
                Assert.That(AggregateExecutionHarness.Flatten(destination.GetValue(i)!),
                    Is.EqualTo(i < count ? new object[] { i + 1f, i + 7f, 0f } : new object[] { 0f, 0f, 0f }));
        }
    }
}
