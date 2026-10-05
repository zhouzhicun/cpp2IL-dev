using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ScopedValueRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name) => new(name, new Register(null, name));
    private MethodAnalysisContext Method(params Instruction[] instructions)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Scoped", "Host" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", _app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static);
        method.ControlFlowGraph = new(instructions.ToList());
        method.Locals = instructions.SelectMany(OperandLocals.ReadUses).Concat(instructions.Select(i => i.Destination).OfType<LocalVariable>()).Distinct().ToList();
        return method;
    }
    private static void Edge(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }
    private static void Empty(ISILControlFlowGraph g)
    {
        g.Blocks.RemoveAll(b => b != g.EntryBlock && b != g.ExitBlock);
        g.EntryBlock.Successors.Clear(); g.ExitBlock.Predecessors.Clear();
    }

    [Test]
    public void CandidateQueryUsesLastWriteAndIncludesReadModifyWriteSource()
    {
        var x = L("X2"); var first = new Instruction(0, OpCode.Move, x, new Immediate(7));
        var rmw = new Instruction(1, OpCode.Add, x, x, new Immediate(3));
        var last = new Instruction(2, OpCode.Return, x);
        var c = new ReachingValueCandidates(new([first, rmw, last]));
        Assert.That(c.Before(x, rmw).Definitions, Is.EqualTo(new[] { first }));
        Assert.That(c.Before(x, last).Definitions, Is.EqualTo(new[] { rmw }));
        Assert.That(c.Uses[x], Is.EqualTo(new[] { rmw, last }));
    }

    [Test]
    public void BranchCandidatesRetainEveryOriginAndCacheTheEntryQuery()
    {
        var m = Method(); var g = m.ControlFlowGraph!; Empty(g); var x = L("X2");
        var a = new Block { ID = 2 }; var b = new Block { ID = 3 }; var join = new Block { ID = 4 };
        var text = new Instruction(0, OpCode.Move, x, new StringLiteral("a")); var number = new Instruction(1, OpCode.Move, x, new Immediate(1));
        a.Instructions.Add(text); b.Instructions.Add(number); var use = new Instruction(2, OpCode.Return, x); join.Instructions.Add(use);
        Edge(g.EntryBlock, a); Edge(g.EntryBlock, b); Edge(a, join); Edge(b, join); Edge(join, g.ExitBlock); g.Blocks.AddRange([a, b, join]);
        var c = new ReachingValueCandidates(g); var set = c.Before(x, use);
        Assert.That(set.Definitions, Is.EquivalentTo(new[] { text, number })); Assert.That(set.HasUnknown, Is.False);
        var traversed = c.TraversedBlocks;
        for (var i = 0; i < 1000; i++) Assert.That(c.Before(x, use), Is.SameAs(set));
        Assert.That(c.TraversedBlocks, Is.EqualTo(traversed));
        Assert.That(ScopedValueRecovery.Run(m), Is.Zero);
        Assert.That(text.Destination, Is.SameAs(number.Destination));
    }

    [Test]
    public void MissingEntryDefinitionAndTraversalBudgetBothFailClosed()
    {
        var m = Method(); var g = m.ControlFlowGraph!; Empty(g); var x = L("X2");
        var a = new Block { ID = 2 }; var join = new Block { ID = 3 };
        a.Instructions.Add(new(0, OpCode.Move, x, new Immediate(1))); var use = new Instruction(1, OpCode.Return, x); join.Instructions.Add(use);
        Edge(g.EntryBlock, a); Edge(g.EntryBlock, join); Edge(a, join); Edge(join, g.ExitBlock); g.Blocks.AddRange([a, join]);
        Assert.That(new ReachingValueCandidates(g).Before(x, use).HasUnknown, Is.True);
        Assert.That(new ReachingValueCandidates(g, 0).Before(x, use).BudgetExceeded, Is.True);
    }

    [Test]
    public void LoopQueriesTerminateAndIncludeEntryAndBackedgeDefinitions()
    {
        var m = Method(); var g = m.ControlFlowGraph!; Empty(g); var x = L("X2");
        var pre = new Block { ID = 2 }; var loop = new Block { ID = 3 };
        var initial = new Instruction(0, OpCode.Move, x, new Immediate(1)); var update = new Instruction(2, OpCode.Add, x, x, new Immediate(2));
        pre.Instructions.Add(initial); loop.Instructions.Add(update);
        Edge(g.EntryBlock, pre); Edge(pre, loop); Edge(loop, loop); Edge(loop, g.ExitBlock); g.Blocks.AddRange([pre, loop]);
        var c = new ReachingValueCandidates(g); var set = c.Before(x, update);
        Assert.That(set.HasUnknown, Is.False); Assert.That(set.Definitions, Is.EquivalentTo(new[] { initial, update }));
        Assert.That(c.TraversedBlocks, Is.EqualTo(2));
    }

    [TestCase(false)] [TestCase(true)]
    public void DisjointObjectAndIntegerLifetimesEmitExecutableCil(bool cleanup)
    {
        var x = L("X2"); x.Type = _app.SystemTypes.SystemObjectType;
        var text = L("text"); text.Type = _app.SystemTypes.SystemStringType;
        var first = new Instruction(0, OpCode.Move, x, new StringLiteral("kept"));
        var read = new Instruction(1, OpCode.Move, text, x);
        var second = new Instruction(2, OpCode.Move, x, new Immediate(17));
        var result = new Instruction(3, OpCode.Return, x);
        var m = Method(first, read, second, result);
        Assert.That(ScopedValueRecovery.Run(m), Is.EqualTo(1));
        Assert.That(read.Operands[1], Is.SameAs(first.Destination));
        Assert.That(result.Operands[0], Is.SameAs(second.Destination));
        Assert.That(first.Destination, Is.Not.SameAs(second.Destination));
        Assert.That(((LocalVariable)first.Destination!).Type!.FullName, Is.EqualTo("System.String"));
        Assert.That(((LocalVariable)second.Destination!).Type!.FullName, Is.EqualTo("System.Int32"));
        if (cleanup) { CopyCoalescer.Run(m); Simplifier.Simplify(m); DeadCodeEliminator.Run(m); }
        LocalVariables.RemoveUnused(m);
        var emitted = new AggregateExecutionHarness(_app).Emit(m).GetMethod("Run")!;
        Assert.That(emitted.Invoke(null, null), Is.EqualTo(17));
    }

    [TestCase(false)] [TestCase(true)]
    public void NewAllocationUpdatesOnlyItsOwnDefinitionAndPreservesEarlierAliases(bool array)
    {
        var firstType=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Scoped","Before",_app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var nextType=array?(TypeAnalysisContext)new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemStringType)
            :new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Scoped","After",_app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var storage=L("X2");storage.Type=_app.SystemTypes.SystemObjectType;var oldAlias=L("oldAlias");
        var first=new Instruction(0,OpCode.Newobj,storage,firstType);
        var snapshot=new Instruction(1,OpCode.Move,oldAlias,storage);
        var next=array?new Instruction(2,OpCode.NewArr,storage,nextType,new Immediate(3))
            :new Instruction(2,OpCode.Newobj,storage,new RuntimeClassTypeAnalysisContext(nextType,nextType.DeclaringAssembly));
        var useOld=new Instruction(3,OpCode.CallVoid,new Immediate(13),oldAlias);
        var useNew=new Instruction(4,OpCode.CallVoid,new Immediate(14),storage);
        var method=Method(first,snapshot,next,useOld,useNew,new(5,OpCode.Return,new Immediate(19)));
        Assert.That(ScopedValueRecovery.Run(method),Is.EqualTo(1));
        Assert.That(snapshot.Operands[1],Is.SameAs(first.Destination));
        Assert.That(useNew.Operands[1],Is.SameAs(next.Destination));
        Assert.That(first.Destination,Is.Not.SameAs(next.Destination));
        Assert.That(((LocalVariable)first.Destination!).Type,Is.SameAs(firstType));
        Assert.That(((LocalVariable)next.Destination!).Type,Is.SameAs(nextType));
    }

    [TestCase("address")] [TestCase("parameter")] [TestCase("frame")] [TestCase("truncated")]
    public void MutableOrUnprovedStorageIsNotSplit(string kind)
    {
        var x = kind == "frame" ? L("stack_-10") : L("X2");
        var source = L("source"); source.Type = _app.SystemTypes.SystemStringType;
        var first = new Instruction(0, OpCode.Move, x, kind == "truncated" ? source : new StringLiteral("a"))
            { IntegerMoveWidth = kind == "truncated" ? 32 : 0 };
        var use = new Instruction(1, OpCode.CallVoid, new Immediate(123), kind == "address" ? new AddressOf(x) : x);
        var second = new Instruction(2, OpCode.Move, x, new Immediate(7)); var m = Method(first, use, second, new(3, OpCode.Return, x));
        if (kind == "parameter") m.ParameterLocals.Add(x);
        if (kind == "truncated") m.ParameterLocals.Add(source);
        Assert.That(ScopedValueRecovery.Run(m), Is.Zero); Assert.That(first.Destination, Is.SameAs(second.Destination));
    }

    [Test]
    public void ConsumerBoundNarrowsOnlyItsOwnObjectLifetime()
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Scoped", "Concrete", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var create = owner.InjectMethodContext("Create", _app.SystemTypes.SystemObjectType, MethodAttributes.Static);
        var consume = owner.InjectMethodContext("Consume", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, owner);
        var x = L("X2"); x.Type = _app.SystemTypes.SystemObjectType;
        var first = new Instruction(0, OpCode.Call, create, x); var use = new Instruction(1, OpCode.CallVoid, consume, x);
        var second = new Instruction(2, OpCode.Move, x, new Immediate(37));
        var m = Method(first, use, second, new(3, OpCode.Return, x));
        Assert.That(ScopedValueRecovery.Run(m), Is.EqualTo(1));
        for (var i = 0; i < 4; i++) ReferenceTypeConstraints.Run(m);
        Assert.That(((LocalVariable)first.Destination!).Type, Is.SameAs(owner));
        Assert.That(((LocalVariable)second.Destination!).Type!.FullName, Is.EqualTo("System.Int32"));
    }

    [TestCase("array")] [TestCase("System.Collections.Generic.List`1")]
    [TestCase("System.Collections.Generic.IEnumerable`1")] [TestCase("System.Collections.Generic.IEnumerator`1")]
    public void ExactArrayCollectionAndEnumeratorArgumentsSurviveLifetimeSplitting(string kind)
    {
        var element = _app.SystemTypes.SystemStringType;
        TypeAnalysisContext type = kind == "array" ? new SzArrayTypeAnalysisContext(element)
            : new GenericInstanceTypeAnalysisContext(_app.SystemTypes.SystemObjectType.DeclaringAssembly.GetTypeByFullName(kind)!, [element]);
        var parameter = L("input"); parameter.Type = type; parameter.ParameterIndex = 0;
        var x = L("X2"); var copied = L("copied");
        var first = new Instruction(0, OpCode.Move, x, parameter); var read = new Instruction(1, OpCode.Move, copied, x);
        var m = Method(first, read, new(2, OpCode.Move, x, new Immediate(11)), new(3, OpCode.Return, x)); m.ParameterLocals.Add(parameter);
        Assert.That(ScopedValueRecovery.Run(m), Is.EqualTo(1));
        Assert.That(((LocalVariable)first.Destination!).Type, Is.SameAs(type));
        Assert.That(parameter.Type, Is.SameAs(type));
    }

    [Test]
    public void ReadModifyWriteRemainsLiveAcrossBlockBoundary()
    {
        var g = new ISILControlFlowGraph([]); Empty(g); var x = L("X2");
        var pre = new Block { ID = 2 }; var update = new Block { ID = 3 };
        pre.Instructions.Add(new(0, OpCode.Move, x, new Immediate(17)));
        update.Instructions.AddRange([new(1, OpCode.Add, x, x, new Immediate(2)), new(2, OpCode.Return, x)]);
        Edge(g.EntryBlock, pre); Edge(pre, update); Edge(update, g.ExitBlock); g.Blocks.AddRange([pre, update]);
        Assert.That(CopyCoalescer.ComputeBlockLiveOut(g)[pre], Does.Contain(x));
    }
}
