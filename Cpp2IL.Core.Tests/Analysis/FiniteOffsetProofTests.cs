using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FiniteOffsetProofTests
{
    [Test]
    public void MoreThanThirtyTwoMetadataChoicesEmitExecutableFieldReads()
    {
        var (method, read, first, _) = StaticFieldSelectionTests.Create("valid", 0);
        var cfg = method.ControlFlowGraph!; var end = cfg.FindBlockByInstruction(read)!;
        var phi = end.Instructions[0]; var owner = first.DeclaringType!;
        var operands = new System.Collections.Generic.List<IOperand> { phi.Operands[0] };
        cfg.EntryBlock.Successors.Clear(); cfg.Blocks = [cfg.EntryBlock, end, cfg.ExitBlock];
        end.Predecessors.Clear(); var previous = cfg.EntryBlock;
        void Link(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }
        for (var i = 0; i < 66; i++)
        {
            if (i >= 2) owner.Fields.Add(new MetadataLayoutTestField("Field" + i, first.FieldType,
                FieldAttributes.Public | FieldAttributes.Static, owner, 96 + i * 4));
            var test = new Block { ID = 100 + i * 2 }; var branch = new Block { ID = 101 + i * 2 };
            var selected = new LocalVariable("selected" + i, new(null, "selected" + i), first.FieldType);
            var condition = new LocalVariable("condition" + i, new(null, "condition" + i), method.AppContext.SystemTypes.SystemBooleanType);
            method.Locals.AddRange([selected, condition]); operands.Add(selected);
            test.Instructions = [new(-1, OpCode.CheckEqual, condition, method.ParameterLocals[1], new Immediate(i)),
                new(-1, OpCode.ConditionalJump, branch, condition)];
            if (i == 65) test.Instructions = [new(-1, OpCode.Jump, branch)];
            branch.Instructions = [new(-1, OpCode.Move, selected, new Immediate(96 + i * 4)), new(-1, OpCode.Jump, end)];
            Link(previous, test); Link(test, branch); Link(branch, end);
            previous = test; cfg.Blocks.AddRange([test, branch]);
        }
        phi.SetOperands(operands);
        foreach (var block in cfg.Blocks) block.CalculateBlockType();
        Assert.That(StaticFieldSelectionRecovery.Run(method), Is.True);
        Assert.That(((StaticFieldChoices)read.Operands[2]).Cases.Count, Is.EqualTo(66));
        SsaForm.Remove(method); LocalVariables.RemoveUnused(method);
        var emitted = new AggregateExecutionHarness(method.AppContext).Emit(method);
        var fields = emitted.Assembly.GetTypes().SelectMany(t => t.GetFields()).ToArray();
        foreach (var field in fields) field.SetValue(null, 999);
        foreach (var index in new[] { 0, 1, 32, 65, -1 })
            Assert.That(emitted.GetMethod("Run")!.Invoke(null, new object[] { false, index }), Is.EqualTo(index == 0 ? 0UL : 999UL));
    }

    [TestCase(32, true)] [TestCase(33, true)] [TestCase(66, true)]
    [TestCase(255, true)] [TestCase(256, false)]
    public void ConstantSetLimitIsBounded(int count, bool accepted)
    {
        var (method, read, _, _) = StaticFieldSelectionTests.Create("valid", 0);
        var cfg = method.ControlFlowGraph!; var head = cfg.FindBlockByInstruction(read)!;
        var phi = head.Instructions[0]; var offset = phi.Operands[0];
        foreach (var predecessor in head.Predecessors) predecessor.Successors.Remove(head);
        head.Predecessors.Clear();
        var inputs = new System.Collections.Generic.List<IOperand> { offset };
        for (var i = 0; i < count; i++)
        {
            var branch = new Block { ID = 100 + i }; cfg.Blocks.Add(branch);
            cfg.EntryBlock.Successors.Add(branch); branch.Predecessors.Add(cfg.EntryBlock);
            branch.Successors.Add(head); head.Predecessors.Add(branch); inputs.Add(new Immediate(i * 4));
        }
        phi.SetOperands(inputs);
        Assert.That(FiniteOffsetProof.TryCollect(new MatchContext(method), offset, read, out var values), Is.EqualTo(accepted));
        if (accepted) Assert.That(values.Count, Is.EqualTo(count));
    }

    [Test]
    public void ConstantDefinedOnTheWrongIncomingEdgeIsNotEvidence()
    {
        var (method, read, _, _) = StaticFieldSelectionTests.Create("valid", 0);
        var phi = method.ControlFlowGraph!.FindBlockByInstruction(read)!.Instructions[0];
        phi.SetOperands(phi.Operands[0], phi.Operands[2], phi.Operands[1]);
        Assert.That(FiniteOffsetProof.TryCollect(new MatchContext(method), phi.Operands[0], read, out _), Is.False);
    }

    [TestCase(0)] [TestCase(32)] [TestCase(64)]
    public void SeededMutualLoopKeepsBothSelectionsAndExecutesRepeatedReads(int copyWidth)
    {
        var (method, read, _, second) = StaticFieldSelectionTests.Create("valid", 0);
        var cfg = method.ControlFlowGraph!; var head = cfg.FindBlockByInstruction(read)!;
        var phi = head.Instructions[0]; var offset = (LocalVariable)phi.Operands[0];
        var another = new LocalVariable("another", new(null, "another"));
        var back = new LocalVariable("back", new(null, "back"));
        var count = new LocalVariable("count", new(null, "count"), method.AppContext.SystemTypes.SystemInt32Type);
        var next = new LocalVariable("next", new(null, "next"), count.Type);
        var stop = new LocalVariable("stop", new(null, "stop"), method.AppContext.SystemTypes.SystemBooleanType);
        var latch = new Block { ID = 80 }; var finish = new Block { ID = 81 };
        finish.Instructions.Add(head.Instructions[^1]); head.Instructions.RemoveAt(head.Instructions.Count - 1);
        var secondPhi = new Instruction(-1, OpCode.Phi, another, phi.Operands[1], phi.Operands[2], offset);
        phi.SetOperands(offset, phi.Operands[1], phi.Operands[2], back);
        head.Instructions.Insert(0, secondPhi);
        head.Instructions.Insert(0, new(-1, OpCode.Phi, count, new Immediate(0), new Immediate(0), next));
        head.Instructions.Add(new(-1, OpCode.CheckGreaterOrEqual, stop, count, new Immediate(2)));
        head.Instructions.Add(new(-1, OpCode.ConditionalJump, finish, stop));
        latch.Instructions = [new(-1, OpCode.Move, back, another) { IntegerMoveWidth = copyWidth },
            new(-1, OpCode.Add, next, count, new Immediate(1)), new(-1, OpCode.Jump, head)];
        cfg.ExitBlock.Predecessors.Remove(head); head.Successors.Clear();
        void Link(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        Link(head, latch); Link(head, finish); Link(latch, head); Link(finish, cfg.ExitBlock);
        cfg.Blocks.Add(latch); cfg.Blocks.Add(finish);
        method.Locals.AddRange([another, back, count, next, stop]);
        foreach (var block in cfg.Blocks) block.CalculateBlockType();
        Assert.That(FiniteOffsetProof.TryCollect(new MatchContext(method), offset, read, out var values), Is.True);
        Assert.That(values, Is.EquivalentTo(new long[] { 96, 100 }));
        Assert.That(StaticFieldSelectionRecovery.Run(method), Is.True);
        SsaForm.Remove(method); LocalVariables.RemoveUnused(method);
        var emitted = new AggregateExecutionHarness(method.AppContext).Emit(method);
        var field = emitted.Assembly.GetTypes().SelectMany(t => t.GetFields()).Single(f => f.Name == second.Name);
        field.SetValue(null, -7);
        Assert.That(emitted.GetMethod("Run")!.Invoke(null, new object[] { false, 19 }), Is.EqualTo(19UL));
        Assert.That(emitted.GetMethod("Run")!.Invoke(null, new object[] { true, 19 }), Is.EqualTo((ulong)unchecked((uint)-7)));
    }

    [TestCase("unknown")] [TestCase("cycle")] [TestCase("multiple")]
    [TestCase("unseeded")] [TestCase("arithmetic")] [TestCase("truncation")]
    [TestCase("bad-phi")] [TestCase("budget")]
    public void UnsupportedOrUndefinedInputsCannotBecomeFieldEvidence(string reason)
    {
        var (method, read, _, _) = StaticFieldSelectionTests.Create(reason, 0);
        var cfg = method.ControlFlowGraph!; var head = cfg.FindBlockByInstruction(read)!;
        var phi = head.Instructions[0]; var offset = (LocalVariable)phi.Operands[0];
        var right = (LocalVariable)phi.Operands[2];
        var definition = cfg.Instructions.Single(i => i.Destination == right);
        switch (reason)
        {
            case "unseeded":
                // One unseeded self-cycle alongside a perfectly known other input.
                var home = cfg.FindBlockByInstruction(definition)!;
                foreach (var pred in home.Predecessors) pred.Successors.Remove(home);
                home.Predecessors.Clear(); home.Predecessors.Add(home); home.Successors.Add(home);
                definition.OpCode = OpCode.Phi; definition.SetOperands(right, right); break;
            case "arithmetic":
                definition.OpCode = OpCode.Add; definition.SetOperands(right, new Immediate(96), new Immediate(4)); break;
            case "truncation":
                definition.IntegerMoveWidth = 32; definition.SetOperand(1, new Immediate(0x100000064L)); break;
            case "bad-phi": phi.SetOperands(offset, phi.Operands[1]); break;
            case "budget":
                var block = cfg.FindBlockByInstruction(definition)!;
                for (var i = 0; i < 260; i++)
                {
                    var copy = new LocalVariable("copy" + i, new(null, "copy" + i)); method.Locals.Add(copy);
                    block.Instructions.Insert(block.Instructions.IndexOf(definition), new(-1, OpCode.Move, copy, definition.Operands[1]));
                    definition.SetOperand(1, copy);
                }
                break;
        }
        Assert.That(FiniteOffsetProof.TryCollect(new MatchContext(method), offset, read, out _), Is.False);
        Assert.That(StaticFieldSelectionRecovery.Run(method), Is.False);
        Assert.That(read.OpCode, Is.EqualTo(OpCode.Move));
    }
}
