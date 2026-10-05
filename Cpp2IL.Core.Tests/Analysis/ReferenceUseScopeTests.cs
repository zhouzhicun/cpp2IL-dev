using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ReferenceUseScopeTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private InjectedTypeAnalysisContext Type(string name, TypeAnalysisContext? parent = null) =>
        new(_app.Assemblies.First(), "UseScope", name + Guid.NewGuid().ToString("N"),
            parent ?? _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private static Block B(params Instruction[] instructions) => new() { Instructions = instructions.ToList() };
    private static void Edge(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }
    private MethodAnalysisContext Flow(params Block[] blocks)
    {
        var method = Type("Host").InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var graph = method.ControlFlowGraph = new([]);
        graph.EntryBlock.Successors.Clear(); graph.ExitBlock.Predecessors.Clear();
        graph.Blocks = [graph.EntryBlock, .. blocks, graph.ExitBlock];
        Edge(graph.EntryBlock, blocks[0]);
        for (var i = 0; i < graph.Blocks.Count; i++) graph.Blocks[i].ID = i;
        foreach (var block in blocks)
            if (block.Successors.Count == 0) Edge(block, graph.ExitBlock);
        var instructions = graph.Instructions;
        for (var i = 0; i < instructions.Count; i++) instructions[i].Index = i;
        method.Locals = instructions.SelectMany(i => i.Operands).SelectMany(OperandLocals.Read).Distinct().ToList();
        method.AnalysisWarnings = [];
        return method;
    }
    private MethodAnalysisContext Consume(TypeAnalysisContext type) =>
        Type("Consumer").InjectMethodContext("Use", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, type);
    private void Solve(MethodAnalysisContext method)
    {
        var settled = false;
        for (var round = 0; round < 12; round++)
        {
            var changed = ReferenceTypeConstraints.Run(method);
            changed |= LocalVariables.PropagateTypes(method);
            if (!changed) { settled = true; break; }
        }
        Assert.That(settled, Is.True, "Scoped evidence and bidirectional copies must reach a fixed point.");
    }

    [TestCase(false, "receiver")] [TestCase(true, "receiver")]
    [TestCase(false, "argument")] [TestCase(true, "argument")]
    [TestCase(false, "store")] [TestCase(true, "store")]
    public void BranchUseCannotRetypeSharedEntryOrSiblingFieldBase(bool reverse, string kind)
    {
        var actual = Type("Actual"); var input = L("input", _app.SystemTypes.SystemObjectType);
        var shared = L("shared"); var receiver = L("receiver"); var sibling = L("sibling");
        var field = Type("Holder").InjectFieldContext("Value", actual, FieldAttributes.Public);
        var use = kind switch
        {
            "receiver" => new Instruction(0, OpCode.CallVoid,
                actual.InjectMethodContext("Touch", _app.SystemTypes.SystemVoidType, MethodAttributes.Public), receiver),
            "store" => new Instruction(0, OpCode.Move, new FieldReference(field, L("holder", field.DeclaringType), 16), receiver),
            _ => new Instruction(0, OpCode.CallVoid, Consume(actual), receiver),
        };
        use.Address = 0x1040;
        var entry = B(new Instruction(0, OpCode.Move, shared, input));
        var left = B(new Instruction(0, OpCode.Move, receiver, shared), use);
        var read = new Instruction(0, OpCode.Move, L("result"), new MemoryOperand(sibling, addend: 16)) { MemoryAccessSize = 8 };
        var right = B(new Instruction(0, OpCode.Move, sibling, shared), read);
        var join = B(new Instruction(0, OpCode.Move, L("joinedRead"), new MemoryOperand(shared, addend: 16)) { MemoryAccessSize = 8 }, new(0, OpCode.Return));
        Edge(entry, reverse ? right : left); Edge(entry, reverse ? left : right); Edge(left, join); Edge(right, join);
        var flow = Flow(entry, left, right, join); flow.ParameterLocals = [input];
        Solve(flow);
        Assert.That(receiver.Type, Is.SameAs(actual));
        Assert.That(shared.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(sibling.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(input.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(shared.ReferenceTypeResolution!.Evidence.Any(e => e.Rule == "call-receiver" || e.Rule == "call-argument" || e.Rule == "field-store"), Is.False);
        MetadataResolver.ResolveFieldOffsets(flow);
        Assert.That(read.Operands[1], Is.TypeOf<MemoryOperand>());
    }

    [TestCase(false)] [TestCase(true)]
    public void RelatedConsumerTypesStayOnTheirOwnBranches(bool related)
    {
        var first = Type("First"); var second = Type("Second", related ? first : null);
        var input = L("input", _app.SystemTypes.SystemObjectType); var shared = L("shared");
        var a = L("a"); var b = L("b");
        var entry = B(new Instruction(0, OpCode.Move, shared, input));
        var left = B(new Instruction(0, OpCode.Move, a, shared), new(0, OpCode.CallVoid, Consume(first), a));
        var right = B(new Instruction(0, OpCode.Move, b, shared), new(0, OpCode.CallVoid, Consume(second), b));
        Edge(entry, left); Edge(entry, right);
        var flow = Flow(entry, left, right); Solve(flow);
        Assert.That(shared.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(a.Type, Is.SameAs(first)); Assert.That(b.Type, Is.SameAs(second));
        Assert.That(a.ReferenceTypeResolution!.HasConflict, Is.False);
        Assert.That(b.ReferenceTypeResolution!.HasConflict, Is.False);
    }

    [Test]
    public void MandatoryUseAcrossSeveralBlocksStillPropagatesBackwards()
    {
        var actual = Type("Actual"); var input = L("input", _app.SystemTypes.SystemObjectType);
        var first = L("first"); var last = L("last");
        var entry = B(new Instruction(0, OpCode.Move, first, input)); var middle = B(new Instruction(0, OpCode.Move, last, first));
        var use = B(new Instruction(0, OpCode.CallVoid, Consume(actual), last), new(0, OpCode.Return));
        Edge(entry, middle); Edge(middle, use);
        var flow = Flow(entry, middle, use); Solve(flow);
        Assert.That(first.Type, Is.SameAs(actual)); Assert.That(last.Type, Is.SameAs(actual));
    }

    [TestCase("parameter")] [TestCase("field")] [TestCase("allocation")]
    public void ConcreteProducerStillPropagatesToEveryBranch(string kind)
    {
        var actual = Type("Actual"); var source = L("source", kind == "parameter" ? actual : null);
        var a = L("a"); var b = L("b"); var input = L("input", actual);
        var field = Type("Holder").InjectFieldContext("Value", actual, FieldAttributes.Public);
        var definition = kind switch
        {
            "field" => new Instruction(0, OpCode.Move, source, new FieldReference(field, L("holder", field.DeclaringType), 16)),
            "allocation" => new Instruction(0, OpCode.Newobj, source, actual),
            _ => new Instruction(0, OpCode.Move, source, input),
        };
        var entry = B(definition); var left = B(new Instruction(0, OpCode.Move, a, source), new(0, OpCode.CallVoid, Consume(actual), a));
        var right = B(new Instruction(0, OpCode.Move, b, source), new(0, OpCode.Return));
        Edge(entry, left); Edge(entry, right); var flow = Flow(entry, left, right); Solve(flow);
        Assert.That(source.Type, Is.SameAs(actual)); Assert.That(a.Type, Is.SameAs(actual)); Assert.That(b.Type, Is.SameAs(actual));
    }

    [Test]
    public void OptionalLoopUseDoesNotNarrowLoopEntry()
    {
        var actual = Type("Actual"); var input = L("input", _app.SystemTypes.SystemObjectType); var shared = L("shared"); var copy = L("copy");
        var entry = B(new Instruction(0, OpCode.Move, shared, input)); var loop = B(new Instruction(0, OpCode.Nop));
        var use = B(new Instruction(0, OpCode.Move, copy, shared), new(0, OpCode.CallVoid, Consume(actual), copy));
        Edge(entry, loop); Edge(loop, loop); Edge(loop, use);
        var flow = Flow(entry, loop, use); Solve(flow);
        Assert.That(shared.Type, Is.SameAs(_app.SystemTypes.SystemObjectType)); Assert.That(copy.Type, Is.SameAs(actual));
    }

    [Test]
    public void ChangedCfgEdgesInvalidateCachedScope()
    {
        var actual = Type("Actual"); var input = L("input", _app.SystemTypes.SystemObjectType); var shared = L("shared"); var copy = L("copy");
        var entry = B(new Instruction(0, OpCode.Move, shared, input));
        var use = B(new Instruction(0, OpCode.Move, copy, shared), new(0, OpCode.CallVoid, Consume(actual), copy));
        Edge(entry, use); var flow = Flow(entry, use); flow.ParameterLocals = [input];
        Solve(flow); Assert.That(shared.Type, Is.SameAs(actual));
        Edge(entry, flow.ControlFlowGraph!.ExitBlock);
        Solve(flow); Assert.That(shared.Type, Is.SameAs(_app.SystemTypes.SystemObjectType)); Assert.That(copy.Type, Is.SameAs(actual));
    }

    [Test]
    public void ADefinitionUnavailableOnAnotherUsePathCannotNarrowTheLocal()
    {
        var actual = Type("Actual"); var input = L("input", _app.SystemTypes.SystemObjectType); var shared = L("shared");
        var entry = B(new Instruction(0, OpCode.Nop)); var left = B(new Instruction(0, OpCode.Move, shared, input), new(0, OpCode.CallVoid, Consume(actual), shared));
        var right = B(new Instruction(0, OpCode.Move, L("read"), new MemoryOperand(shared, addend: 16)) { MemoryAccessSize = 8 });
        Edge(entry, left); Edge(entry, right); var flow = Flow(entry, left, right); Solve(flow);
        Assert.That(shared.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
    }

    [Test]
    public void IncompatibleBranchConsumerDoesNotPoisonProducerOnSiblingPath()
    {
        var actual = Type("Actual"); var wrong = Type("Wrong"); var input = L("input", actual); var shared = L("shared"); var a = L("a"); var b = L("b");
        var entry = B(new Instruction(0, OpCode.Move, shared, input));
        var left = B(new Instruction(0, OpCode.Move, a, shared), new(0, OpCode.CallVoid, Consume(wrong), a));
        var right = B(new Instruction(0, OpCode.Move, b, shared), new(0, OpCode.Return));
        Edge(entry, left); Edge(entry, right); var flow = Flow(entry, left, right); Solve(flow);
        Assert.That(a.Type, Is.SameAs(actual)); Assert.That(a.ReferenceTypeResolution!.HasConflict, Is.True);
        Assert.That(b.Type, Is.SameAs(actual)); Assert.That(b.ReferenceTypeResolution!.HasConflict, Is.False);
    }

    [Test]
    public void PhiCannotPromoteAPreviousWeakConsumerGuessAfterCfgChanges()
    {
        var actual = Type("Actual"); var input = L("input", _app.SystemTypes.SystemObjectType); var copy = L("copy"); var joined = L("joined");
        var entry = B(new Instruction(0, OpCode.Move, copy, input));
        var use = B(new Instruction(0, OpCode.CallVoid, Consume(actual), copy));
        Edge(entry, use); var flow = Flow(entry, use);
        Solve(flow); Assert.That(input.Type, Is.SameAs(actual));
        Edge(entry, flow.ControlFlowGraph!.ExitBlock);
        // Simulate a newly exposed phi while the leaf still has the old weak type.
        var phi = new Instruction(123, OpCode.Phi, joined, input, new Immediate(0));
        entry.Instructions.Add(phi);
        ReferenceTypeConstraints.Run(flow);
        Assert.That(input.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(joined.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(joined.ReferenceTypeResolution!.Evidence.Any(e => e.Rule == "phi-join" && ReferenceTypeConstraints.Same(e.Type, actual)), Is.False);
    }

    [Test]
    public void PhiReadsEachBranchCopyOnlyOnItsActualIncomingEdge()
    {
        var actual = Type("Actual"); var other = Type("Other");
        var input = L("input", _app.SystemTypes.SystemObjectType); var shared = L("shared");
        var a = L("a"); var b = L("b"); var joined = L("joined");
        var entry = B(new Instruction(0, OpCode.Move, shared, input));
        var left = B(new Instruction(0, OpCode.Move, a, shared), new(0, OpCode.CallVoid, Consume(actual), a));
        var right = B(new Instruction(0, OpCode.Move, b, shared), new(0, OpCode.CallVoid, Consume(other), b));
        var join = B(new Instruction(0, OpCode.Phi, joined, a, b), new(0, OpCode.Return));
        Edge(entry, left); Edge(entry, right); Edge(left, join); Edge(right, join);
        var flow = Flow(entry, left, right, join); Solve(flow);
        Assert.That(a.Type, Is.SameAs(actual)); Assert.That(b.Type, Is.SameAs(other));
        Assert.That(shared.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(joined.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
    }

    [Test]
    public void ManyDistinctConsumerRegionsRemainSeparateAfterCacheEviction()
    {
        var actual = Type("Actual"); var other = Type("Other");
        var input = L("input", _app.SystemTypes.SystemObjectType); var shared = L("shared");
        var entry = B(new Instruction(0, OpCode.Move, shared, input));
        var aliases = Enumerable.Range(0, 96).Select(i => L("branch" + i)).ToArray();
        var branches = aliases.Select((alias, i) => B(new Instruction(0, OpCode.Move, alias, shared),
            new(0, OpCode.CallVoid, Consume(i % 2 == 0 ? actual : other), alias))).ToArray();
        foreach (var branch in branches) Edge(entry, branch);
        var flow = Flow([entry, .. branches]); Solve(flow);
        Assert.That(shared.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        for (var i = 0; i < aliases.Length; i++)
            Assert.That(aliases[i].Type, Is.SameAs(i % 2 == 0 ? actual : other));
    }
}
