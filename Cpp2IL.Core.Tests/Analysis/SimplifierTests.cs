using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class SimplifierTests
{
    private ApplicationAnalysisContext _app = null!;

    [OneTimeSetUp]
    public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private MethodAnalysisContext CreateMethod(ISILControlFlowGraph graph, params LocalVariable[] locals)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Simplifier", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        method.ControlFlowGraph = graph;
        method.Locals = locals.ToList();
        method.ParameterLocals = [];
        return method;
    }

    [Test]
    public void ScalarWriteIsAnAliasingBarrierForEarlierLoads()
    {
        var pointer = new LocalVariable("p", new Register(null, "p"), new ByRefTypeAnalysisContext(_app.SystemTypes.SystemInt32Type));
        var saved = new LocalVariable("saved", new Register(null, "saved"), _app.SystemTypes.SystemInt32Type);
        var load = new Instruction(0, OpCode.Move, saved, new MemoryOperand(pointer));
        var store = new Instruction(1, OpCode.WriteMemory, _app.SystemTypes.SystemInt32Type, new MemoryOperand(pointer), Imm(999))
            { NativeMemoryAccess = new(4, 32, false, false, false) };
        var use = new Instruction(2, OpCode.CallVoid, Str("consume"), saved);
        var graph = new ISILControlFlowGraph([load, store, use, new(3, OpCode.Return)]);
        var method = CreateMethod(graph, pointer, saved);
        Simplifier.Simplify(method);
        Assert.That(use.Operands[1], Is.SameAs(saved), "the consumer must see the old memory snapshot");
        Assert.That(graph.Instructions.Contains(store), Is.True);
        Assert.That(graph.Instructions.Contains(load), Is.True);
    }

    [TestCase(1, false)] [TestCase(4, false)] [TestCase(4, true)] [TestCase(8, false)]
    public void UnresolvedNativeLoadRetainsItsTransferEvidenceAtTheConsumer(int width, bool floating)
    {
        var pointer = new LocalVariable("p", new Register(null, "p"), _app.SystemTypes.SystemIntPtrType);
        var saved = new LocalVariable("saved", new Register(null, "saved"));
        var load = new Instruction(0, OpCode.Move, saved, new MemoryOperand(pointer, addend: 36))
        { Address = 0x1234, MemoryAccessSize = width, NativeMemoryAccess = new(width, width < 4 ? 32 : width * 8, false, floating, false) };
        var use = new Instruction(1, OpCode.CallVoid, Str("consume"), saved);
        var graph = new ISILControlFlowGraph([load, use, new(2, OpCode.Return)]);
        Simplifier.Simplify(CreateMethod(graph, pointer, saved));
        Assert.That(use.Operands[1], Is.SameAs(saved));
        Assert.That(graph.Instructions.Contains(load), Is.True);
        Assert.That(load.Address, Is.EqualTo(0x1234));
        Assert.That(load.NativeMemoryAccess!.ByteCount, Is.EqualTo(width));
    }

    [Test]
    public void DoesNotInlineAcrossJoinWhenLocalHasMultipleDefinitions()
    {
        var x  = new LocalVariable("x", new Register(null, "x"));
        var cond = new LocalVariable("cond", new Register(null, "cond"));
        var selected = new LocalVariable("selected", new Register(null, "selected"));
        var oddText = new LocalVariable("oddText", new Register(null, "oddText"));
        var evenText = new LocalVariable("evenText", new Register(null, "evenText"));

        var instructions = new List<Instruction>
        {
            new(0, OpCode.CheckNotEqual, cond, x, Imm(1)),
            new(1, OpCode.ConditionalJump, Imm(5), cond),
            new(2, OpCode.Move, oddText, Str("Odd second")),
            new(3, OpCode.Move, selected, oddText),
            new(4, OpCode.Jump, Imm(8)),
            new(5, OpCode.Move, evenText, Str("Even second")),
            new(6, OpCode.Move, selected, evenText),
            new(7, OpCode.Jump, Imm(8)),
            new(8, OpCode.CallVoid, Str("Console.WriteLine"), selected, Imm(0)),
            new(9, OpCode.Return),
        };

        foreach (var instruction in instructions)
        {
            if (instruction.OpCode is not (OpCode.Jump or OpCode.ConditionalJump))
                continue;

            instruction.SetOperand(0, instructions[(int)((Immediate)instruction.Operands[0]).Value]);
        }

        var graph = new ISILControlFlowGraph(instructions);
        var method = CreateMethod(graph, cond, selected, oddText, evenText);

        Simplifier.Simplify(method);

        var live = graph.Blocks.SelectMany(b => b.Instructions).ToList();
        var selectedDefinitions = live.Where(i => i.OpCode == OpCode.Move && ReferenceEquals(i.Destination, selected)).ToList();
        Assert.That(selectedDefinitions.Count, Is.EqualTo(2), "both branch assignments to selected must remain");

        var writeLineCall = live.Single(i => i.OpCode == OpCode.CallVoid && i.Operands[0] is StringLiteral { Value: "Console.WriteLine" });
        Assert.That(ReferenceEquals(writeLineCall.Operands[1], selected), Is.True,
            "join-point call must keep the selected local, not a branch-specific constant");
    }

    [Test]
    public void DoesNotCorruptUnrelatedConstantMemoryAddends()
    {
        var aLocal = new LocalVariable("a", new Register(null, "a"));
        var bLocal = new LocalVariable("b", new Register(null, "b"));

        // a := [0xAAAA]; f(a); b := [0xBBBB]; g(b).  Inlining a's constant load must not touch the
        // unrelated constant address [0xBBBB] - they are distinct absolute addresses.
        var instructions = new List<Instruction>
        {
            new(0, OpCode.Move, aLocal, new MemoryOperand(null, null, 0xAAAA, 0)),
            new(1, OpCode.CallVoid, Str("f"), aLocal, Imm(0)),
            new(2, OpCode.Move, bLocal, new MemoryOperand(null, null, 0xBBBB, 0)),
            new(3, OpCode.CallVoid, Str("g"), bLocal, Imm(0)),
            new(4, OpCode.Return),
        };

        var graph = new ISILControlFlowGraph(instructions);
        var method = CreateMethod(graph, aLocal, bLocal);

        Simplifier.Simplify(method);

        var live = graph.Blocks.SelectMany(b => b.Instructions).ToList();

        var gCall = live.Single(i => i.OpCode == OpCode.CallVoid && i.Operands[0] is StringLiteral { Value: "g" });
        Assert.That(gCall.Operands[1], Is.InstanceOf<MemoryOperand>());
        Assert.That(((MemoryOperand)gCall.Operands[1]).Addend, Is.EqualTo(0xBBBBL),
            "an unrelated constant address must not be rewritten by another inline");

        // The intended inline still happens.
        var fCall = live.Single(i => i.OpCode == OpCode.CallVoid && i.Operands[0] is StringLiteral { Value: "f" });
        Assert.That(fCall.Operands[1], Is.InstanceOf<MemoryOperand>());
        Assert.That(((MemoryOperand)fCall.Operands[1]).Addend, Is.EqualTo(0xAAAAL));
    }

    [Test]
    public void PropagatesCopyThroughMemoryBase()
    {
        var x = new LocalVariable("x", new Register(null, "x"));
        var y = new LocalVariable("y", new Register(null, "y"));
        var z = new LocalVariable("z", new Register(null, "z"));

        // x := y; z := [x]; f(z).  Copy propagation must rewrite the load's base x -> y (a base must
        // stay a local), so the surviving load reads [y].
        var instructions = new List<Instruction>
        {
            new(0, OpCode.Move, x, y),
            new(1, OpCode.Move, z, new MemoryOperand(x, null, 0, 0)),
            new(2, OpCode.CallVoid, Str("f"), z, Imm(0)),
            new(3, OpCode.Return),
        };

        var graph = new ISILControlFlowGraph(instructions);
        var method = CreateMethod(graph, x, y, z);

        Simplifier.Simplify(method);

        var live = graph.Blocks.SelectMany(b => b.Instructions).ToList();
        var load = live.Single(i => i.Operands.Any(o => o is MemoryOperand));
        var memory = (MemoryOperand)load.Operands.First(o => o is MemoryOperand);
        Assert.That(ReferenceEquals(memory.Base, y), Is.True, "the copy's source must be propagated into the memory base");
        Assert.That(live.Any(i => i.OpCode == OpCode.Move && ReferenceEquals(i.Operands[0], x)), Is.False,
            "the now-dead copy is removed");
    }
    [Test]
    public void KeepsLoopLatchCopyReadInSameBlockOnNextIteration()
    {
        var counter = new LocalVariable("counter", new Register(null, "COUNTER"), _app.SystemTypes.SystemInt32Type);
        var next = new LocalVariable("next", new Register(null, "NEXT"), _app.SystemTypes.SystemInt32Type);
        var cfg = new ISILControlFlowGraph([]);
        var preheader = new Block { ID = 2, Instructions = [new(-1, OpCode.Move, counter, Imm(10))] };
        var header = new Block { ID = 3, Instructions = [] };
        var copy = new Instruction(-1, OpCode.Move, counter, next);
        var body = new Block { ID = 4, Instructions = [new(-1, OpCode.Subtract, next, counter, Imm(1)), copy, new(-1, OpCode.Jump, header)] };
        preheader.Instructions.Add(new(-1, OpCode.Jump, header));
        header.Instructions.Add(new(-1, OpCode.Jump, body));
        cfg.EntryBlock.Successors.Add(preheader); preheader.Predecessors.Add(cfg.EntryBlock);
        preheader.Successors.Add(header); header.Predecessors.Add(preheader);
        header.Successors.Add(body); body.Predecessors.Add(header);
        body.Successors.Add(header); header.Predecessors.Add(body);
        cfg.Blocks.AddRange([preheader, header, body]);
        var method = CreateMethod(cfg, counter, next);
        Simplifier.Simplify(method);
        Assert.That(copy.OpCode, Is.EqualTo(OpCode.Move), "the latch copy carries the decremented count into the next iteration");
        Assert.That(copy.Operands[0], Is.SameAs(counter));
        Assert.That(copy.Operands[1], Is.SameAs(next));
    }

    [TestCase(false)] [TestCase(true)]
    public void NativeStoreAddressKeepsTheSnapshotAcrossAnInterveningWrite(bool asIndex)
    {
        var pointer = new LocalVariable("pointer", new Register(null, "pointer"));
        var saved = new LocalVariable("saved", new Register(null, "saved"), _app.SystemTypes.SystemInt32Type);
        var next = new LocalVariable("next", new Register(null, "next"), _app.SystemTypes.SystemInt32Type);
        var load = new Instruction(0, OpCode.Move, saved, new MemoryOperand(pointer, addend: 24));
        var store = new Instruction(3, OpCode.Move, asIndex ? new MemoryOperand(pointer, saved, 32, 4) : new MemoryOperand(saved), Imm(123));
        var graph = new ISILControlFlowGraph([load, new(1, OpCode.Add, next, saved, Imm(1)),
            new(2, OpCode.Move, new MemoryOperand(pointer, addend: 24), next), store, new(4, OpCode.Return)]);
        var method = CreateMethod(graph, pointer, saved, next);
        Simplifier.Simplify(method);
        Assert.That(graph.Instructions, Does.Contain(load), "the store address still needs the old loaded value after the source changes");
        var destination = (MemoryOperand)store.Operands[0];
        Assert.That(asIndex ? destination.Index : destination.Base, Is.SameAs(saved));
    }

}
