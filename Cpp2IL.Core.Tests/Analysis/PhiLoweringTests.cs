using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class PhiLoweringTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private LocalVariable L(string name) => new(name, new Register(null, name), _app.SystemTypes.SystemInt32Type);
    private MethodAnalysisContext Method()
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "PhiLowering", "Host" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", _app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static,
            _app.SystemTypes.SystemInt32Type);
        var input = L("input"); input.ParameterIndex = 0;
        method.ParameterLocals = [input]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([]); method.ControlFlowGraph.Blocks.RemoveAll(b => b != method.ControlFlowGraph.EntryBlock && b != method.ControlFlowGraph.ExitBlock);
        method.ControlFlowGraph.EntryBlock.Successors.Clear(); method.ControlFlowGraph.ExitBlock.Predecessors.Clear();
        return method;
    }
    private static void Edge(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }
    private static void Locals(MethodAnalysisContext method) => method.Locals = method.ControlFlowGraph!.Instructions
        .SelectMany(i => i.Operands.SelectMany(OperandLocals.Read)).Concat(method.ParameterLocals).Distinct().ToList();
    private MethodInfo Emit(MethodAnalysisContext method, bool cleanup, Action? beforeEmission = null)
    {
        Locals(method); SsaForm.Remove(method);
        if (cleanup) { CopyCoalescer.Run(method); Simplifier.Simplify(method); DeadCodeEliminator.Run(method); }
        LocalVariables.RemoveUnused(method);
        beforeEmission?.Invoke();
        return new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
    }

    [TestCase(false)] [TestCase(true)]
    public void ProvenNullBitsHaveAnIntegerViewOnOnlyTheirSelectedPhiEdge(bool cleanup)
    {
        var m=Method();var g=m.ControlFlowGraph!;
        var pre=new Block{ID=2};var left=new Block{ID=3};var right=new Block{ID=4};var join=new Block{ID=5};
        var source=L("previousReference");source.Type=_app.SystemTypes.SystemObjectType;var result=L("result");
        pre.Instructions.AddRange([new(-1,OpCode.Move,source,new Immediate(0)),new(-1,OpCode.ConditionalJump,right,m.ParameterLocals[0])]);
        left.Instructions.Add(new(-1,OpCode.Jump,join));right.Instructions.Add(new(-1,OpCode.Jump,join));
        join.Instructions.AddRange([new(-1,OpCode.Phi,result,source,new Immediate(9)),new(-1,OpCode.Return,result)]);
        Edge(g.EntryBlock,pre);Edge(pre,left);Edge(pre,right);Edge(left,join);Edge(right,join);Edge(join,g.ExitBlock);
        g.Blocks.AddRange([pre,left,right,join]);var run=Emit(m,cleanup,
            () => Assert.That(source.Type,Is.SameAs(_app.SystemTypes.SystemObjectType)));
        Assert.That(run.Invoke(null,[0]),Is.EqualTo(0));Assert.That(run.Invoke(null,[1]),Is.EqualTo(9));
    }

    [TestCase("boxed")] [TestCase("unknown")] [TestCase("mutable")] [TestCase("nonzero")]
    public void ZeroProofRejectsObjectsAndUnobservedStorageWrites(string kind)
    {
        var source=L("source");source.Type=_app.SystemTypes.SystemObjectType;
        var numeric=L("numeric");var input=L("input");
        var definition=kind=="boxed"?new Instruction(0,OpCode.Box,source,_app.SystemTypes.SystemInt32Type,numeric)
            :kind=="unknown"?new Instruction(0,OpCode.Move,source,input)
            :new Instruction(0,OpCode.Move,source,new Immediate(kind=="nonzero"?1:0));
        var body=new List<Instruction>{new(0,OpCode.Move,numeric,new Immediate(0)),definition,new(2,OpCode.Return,source)};
        if(kind=="mutable")body.Insert(2,new(-1,OpCode.CallVoid,new Immediate(1),new AddressOf(source)));
        Assert.That(new Cpp2IL.Core.Analysis.Inference.ZeroValueFacts(new(body),[]).IsZero(source),Is.False);
    }

    [TestCase(false)] [TestCase(true)]
    public void ZeroCyclesRequireARealProducerAndEveryInputToBeProven(bool unknownCycle)
    {
        var root=L("root");var seed=L("seed");var cycle=L("cycle");
        var body=new List<Instruction>{new(0,OpCode.Move,seed,new Immediate(0)),new(1,OpCode.Phi,root,seed,unknownCycle?cycle:root),new(2,OpCode.Return,root)};
        if(unknownCycle)body.Insert(1,new(-1,OpCode.Phi,cycle,cycle));
        Assert.That(new Cpp2IL.Core.Analysis.Inference.ZeroValueFacts(new(body),[]).IsZero(root),Is.EqualTo(!unknownCycle));
    }

    [TestCase(2, false)] [TestCase(2, true)] [TestCase(3, false)] [TestCase(3, true)]
    public void BackedgeAssignmentsRotateSimultaneously(int size, bool cleanup)
    {
        var m = Method(); var g = m.ControlFlowGraph!;
        var pre = new Block { ID = 2 }; var header = new Block { ID = 3 }; var body = new Block { ID = 4 }; var exit = new Block { ID = 5 };
        var values = Enumerable.Range(0, size).Select(i => L("v" + i)).ToArray(); var n = L("n"); var next = L("next"); var done = L("done");
        pre.Instructions.Add(new(-1, OpCode.Jump, header));
        for (var i = 0; i < size; i++) header.Instructions.Add(new(-1, OpCode.Phi, values[i], new Immediate(i + 1), values[(i + 1) % size]));
        header.Instructions.AddRange([new(-1, OpCode.Phi, n, new Immediate(0), next), new(-1, OpCode.CheckGreaterOrEqual, done, n, m.ParameterLocals[0]), new(-1, OpCode.ConditionalJump, exit, done)]);
        body.Instructions.AddRange([new(-1, OpCode.Add, next, n, new Immediate(1)), new(-1, OpCode.Jump, header)]);
        exit.Instructions.Add(new(-1, OpCode.Return, values[0]));
        Edge(g.EntryBlock, pre); Edge(pre, header); Edge(header, body); Edge(header, exit); Edge(body, header); Edge(exit, g.ExitBlock);
        g.Blocks.AddRange([pre, header, body, exit]); var run = Emit(m, cleanup);
        for (var rounds = 0; rounds < 60; rounds++) Assert.That(run.Invoke(null, [rounds]), Is.EqualTo(rounds % size + 1));
    }

    [TestCase(false, false)] [TestCase(false, true)] [TestCase(true, false)] [TestCase(true, true)]
    public void LoopEdgeCopyNeverOverwritesTheValueOnTheExitPath(bool takenBackedge, bool cleanup)
    {
        var m = Method(); var g = m.ControlFlowGraph!;
        var pre = new Block { ID = 2 }; var header = new Block { ID = 3 }; var exit = new Block { ID = 4 };
        var value = L("value"); var next = L("next"); var condition = L("condition");
        pre.Instructions.Add(new(-1, OpCode.Jump, header));
        header.Instructions.AddRange([new(-1, OpCode.Phi, value, new Immediate(0), next), new(-1, OpCode.Add, next, value, new Immediate(1)),
            new(-1, takenBackedge ? OpCode.CheckLess : OpCode.CheckGreaterOrEqual, condition, next, m.ParameterLocals[0]),
            new(-1, OpCode.ConditionalJump, takenBackedge ? header : exit, condition)]);
        exit.Instructions.Add(new(-1, OpCode.Return, value));
        Edge(g.EntryBlock, pre); Edge(pre, header); Edge(header, header); Edge(header, exit); Edge(exit, g.ExitBlock);
        g.Blocks.AddRange([pre, header, exit]); var run = Emit(m, cleanup);
        for (var count = 1; count < 60; count++) Assert.That(run.Invoke(null, [count]), Is.EqualTo(count - 1));
    }

    [Test]
    public void StructuralEntryCopiesHaveAnExecutableBlock()
    {
        var m = Method(); var g = m.ControlFlowGraph!; var body = new Block { ID = 2 }; var value = L("value");
        body.Instructions.AddRange([new(-1, OpCode.Phi, value, m.ParameterLocals[0]), new(-1, OpCode.Return, value)]);
        Edge(g.EntryBlock, body); Edge(body, g.ExitBlock); g.Blocks.Add(body);
        var run = Emit(m, false);
        foreach (var number in new[] { int.MinValue, -1, 0, 17, int.MaxValue }) Assert.That(run.Invoke(null, [number]), Is.EqualTo(number));
    }

    [TestCase(false, false)] [TestCase(false, true)] [TestCase(true, false)] [TestCase(true, true)]
    public void EmptyPredecessorCleanupPreservesDistinctPhiPaths(bool directEdgeFirst, bool cleanup)
    {
        var m = Method(); var g = m.ControlFlowGraph!;
        var branch = new Block { ID = 2 }; var empty = new Block { ID = 3 }; var join = new Block { ID = 4 };
        var value = L("value");
        branch.Instructions.Add(new(-1, OpCode.ConditionalJump, join, m.ParameterLocals[0]));
        Edge(g.EntryBlock, branch); Edge(branch, empty);
        if (directEdgeFirst) { Edge(branch, join); Edge(empty, join); }
        else { Edge(empty, join); Edge(branch, join); }
        join.Instructions.AddRange([new(-1, OpCode.Phi, value, new Immediate(directEdgeFirst ? 22 : 11), new Immediate(directEdgeFirst ? 11 : 22)),
            new(-1, OpCode.Return, value)]);
        Edge(join, g.ExitBlock); g.Blocks.AddRange([branch, empty, join]);
        g.RemoveEmptyBlocks();
        Assert.That(g.Blocks, Does.Contain(empty));
        Assert.That(join.Instructions[0].Operands.Count, Is.EqualTo(join.Predecessors.Count + 1));
        var run = Emit(m, cleanup);
        Assert.That(run.Invoke(null, [0]), Is.EqualTo(11));
        Assert.That(run.Invoke(null, [1]), Is.EqualTo(22));
    }

    [TestCase(0)] [TestCase(1)] [TestCase(2)]
    public void EdgeRemovalDropsExactlyItsAssociatedPhiInput(int removed)
    {
        var m = Method(); var g = m.ControlFlowGraph!;
        var inputs = Enumerable.Range(0, 3).Select(i => new Block { ID = 2 + i }).ToArray();
        var join = new Block { ID = 5 };
        foreach (var input in inputs) Edge(input, join);
        var phi = new Instruction(-1, OpCode.Phi, L("value"), new Immediate(11), new Immediate(22), new Immediate(33));
        join.Instructions.Add(phi); g.Blocks.AddRange([.. inputs, join]);
        Assert.That(g.RemoveEdge(inputs[removed], join), Is.True);
        Assert.That(join.Predecessors, Is.EqualTo(inputs.Where((_, i) => i != removed)));
        Assert.That(phi.Operands.Skip(1).Cast<Immediate>().Select(i => i.Value), Is.EqualTo(new long[] { 11, 22, 33 }.Where((_, i) => i != removed)));
        Assert.That(g.RemoveEdge(inputs[removed], join), Is.False);
    }

    [Test]
    public void EdgeRemovalRejectsMalformedPhiBeforeChangingAnyInputOrTopology()
    {
        var m = Method(); var g = m.ControlFlowGraph!; var source = new Block { ID = 2 }; var join = new Block { ID = 3 };
        Edge(source, join);
        var valid = new Instruction(-1, OpCode.Phi, L("first"), new Immediate(11));
        var invalid = new Instruction(-1, OpCode.Phi, L("second"), new Immediate(22), new Immediate(33));
        join.Instructions.AddRange([valid, invalid]);
        Assert.Throws<InvalidOperationException>(() => g.RemoveEdge(source, join));
        Assert.That(valid.Operands.Count, Is.EqualTo(2)); Assert.That(invalid.Operands.Count, Is.EqualTo(3));
        Assert.That(source.Successors.Single(), Is.SameAs(join)); Assert.That(join.Predecessors.Single(), Is.SameAs(source));
    }

    [Test]
    public void ScheduledTransfersMatchSimultaneousEvaluationForRandomDependencyGraphs()
    {
        var random = new Random(1025);
        for (var trial = 0; trial < 500; trial++)
        {
            var locals = Enumerable.Range(0, 1 + trial % 64).Select(i => L("v" + i)).ToArray();
            var state = locals.ToDictionary(l => l, _ => random.NextInt64());
            var transfers = locals.Select(l => new ParallelCopySchedule.Transfer(l, random.Next(5) == 0
                ? new Immediate(random.NextInt64()) : locals[random.Next(locals.Length)])).OrderBy(_ => random.Next()).ToArray();
            long Read(IOperand operand) => operand is Immediate immediate ? immediate.Value : state[(LocalVariable)operand];
            var expected = transfers.ToDictionary(t => t.Destination, t => Read(t.Source));
            var snapshots = 0;
            var schedule = ParallelCopySchedule.Build(transfers, v => L("saved" + snapshots++));
            foreach (var transfer in schedule) state[transfer.Destination] = Read(transfer.Source);
            foreach (var (local, value) in expected) Assert.That(state[local], Is.EqualTo(value), $"trial {trial}: {local.Name}");
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void LongAcyclicCopyChainsNeedNoSnapshots(bool reverse)
    {
        var locals = Enumerable.Range(0, 4097).Select(i => L("v" + i)).ToArray();
        var transfers = Enumerable.Range(0, locals.Length - 1).Select(i => new ParallelCopySchedule.Transfer(locals[i], locals[i + 1])).ToArray();
        var schedule = ParallelCopySchedule.Build(reverse ? transfers.Reverse().ToArray() : transfers,
            _ => throw new Exception("Acyclic copies do not need temporary storage."));
        var state = locals.Select((l, i) => (l, i)).ToDictionary(p => p.l, p => p.i);
        foreach (var copy in schedule) state[copy.Destination] = state[(LocalVariable)copy.Source];
        for (var i = 0; i < locals.Length - 1; i++) Assert.That(state[locals[i]], Is.EqualTo(i + 1));
        Assert.That(schedule.Count, Is.EqualTo(4096));
    }

    [Test]
    public void ManyDisjointCyclesEachSaveOneOldValue()
    {
        var locals = Enumerable.Range(0, 4096).Select(i => L("v" + i)).ToArray();
        var transfers = locals.Select((local, i) => new ParallelCopySchedule.Transfer(local, locals[i ^ 1])).ToArray();
        var snapshots = 0;
        var schedule = ParallelCopySchedule.Build(transfers, _ => L("saved" + snapshots++));
        var state = locals.Select((l, i) => (l, i)).ToDictionary(p => p.l, p => p.i);
        foreach (var copy in schedule) state[copy.Destination] = state[(LocalVariable)copy.Source];
        for (var i = 0; i < locals.Length; i++) Assert.That(state[locals[i]], Is.EqualTo(i ^ 1));
        Assert.That(snapshots, Is.EqualTo(2048));
        Assert.That(schedule.Count, Is.EqualTo(6144));
    }

    [Test]
    public void MalformedPhiRejectsTheWholePlanBeforeRewritingAnyValidPhi()
    {
        var m = Method(); var g = m.ControlFlowGraph!; var a = new Block { ID = 2 }; var b = new Block { ID = 3 };
        var valid = new Instruction(-1, OpCode.Phi, L("valid"), m.ParameterLocals[0]);
        var invalid = new Instruction(-1, OpCode.Phi, L("invalid"), new Immediate(1), new Immediate(2));
        a.Instructions.AddRange([valid, new(-1, OpCode.Jump, b)]); b.Instructions.AddRange([invalid, new(-1, OpCode.Return, invalid.Operands[0])]);
        Edge(g.EntryBlock, a); Edge(a, b); Edge(b, g.ExitBlock); g.Blocks.AddRange([a, b]); Locals(m);
        var before = string.Join("\n", g.Instructions); var blocks = g.Blocks.ToArray();
        Assert.Throws<InvalidOperationException>(() => SsaForm.Remove(m));
        Assert.That(string.Join("\n", g.Instructions), Is.EqualTo(before)); Assert.That(g.Blocks, Is.EqualTo(blocks));
        Assert.That(g.EntryBlock.Successors.Single(), Is.SameAs(a));
    }
}
