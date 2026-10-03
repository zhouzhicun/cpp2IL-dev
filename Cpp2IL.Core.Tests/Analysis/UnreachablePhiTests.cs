using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Pipeline;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Tests.Analysis;

public class UnreachablePhiTests
{
    [TestCase(0)] [TestCase(1)] [TestCase(2)]
    public void RemovedPredecessorCannotLeaveAnUndefinedFieldOffset(int edge)
    {
        var (method, read, first, second) = StaticFieldSelectionTests.Create("valid", 0);
        var cfg = method.ControlFlowGraph!;
        var merge = cfg.FindBlockByInstruction(read)!;
        var phi = merge.Instructions.Single(i => i.OpCode == OpCode.Phi);
        var liveInputs = phi.Operands.ToArray();
        var orphan = new LocalVariable("orphan", new(null, "orphan"));
        var definition = new Instruction(100, OpCode.Phi, orphan, new Immediate(104), new Immediate(108));
        var dead = new Block { ID = 100, Instructions = [definition, new(101, OpCode.Jump, merge)] };
        var archive = new InstructionEvidenceArchive([definition]);
        cfg.Blocks.Add(dead); dead.Successors.Add(merge); merge.Predecessors.Insert(edge, dead);
        var inputs = phi.Operands.ToList(); inputs.Insert(edge + 1, orphan); phi.SetOperands(inputs);
        method.Locals.Add(orphan);

        cfg.RemoveUnreachableBlocks();

        Assert.That(phi.Operands, Is.EqualTo(liveInputs), "Phi values must stay paired with their incoming edge");
        Assert.That(cfg.Blocks, Does.Not.Contain(dead));
        Assert.That(archive.Retired.Single().Before.Opcode, Is.EqualTo("Phi"));
        Assert.That(archive.Original.Single().Operands.Count, Is.EqualTo(3));
        Assert.That(StaticFieldSelectionRecovery.Run(method), Is.True);
        SsaForm.Remove(method); LocalVariables.RemoveUnused(method);
        var emitted = new AggregateExecutionHarness(method.AppContext).Emit(method);
        var run = emitted.GetMethod("Run")!;
        var fields = emitted.Assembly.GetTypes().SelectMany(t => t.GetFields()).ToArray();
        fields.Single(f => f.Name == second.Name).SetValue(null, -7);
        foreach (var chooseSecond in new[] { false, true })
            Assert.That(run.Invoke(null, new object[] { chooseSecond, 313 }),
                Is.EqualTo(chooseSecond ? (ulong)unchecked((uint)-7) : 313UL));
    }

    [TestCase(false)] [TestCase(true)]
    public void MultipleDeadEdgesKeepEverySurvivingValueInOrder(bool reverseRemoval)
    {
        var cfg = new ISILControlFlowGraph([]);
        cfg.Blocks.Clear(); cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        var a = new Block(); var b = new Block(); var dead1 = new Block(); var dead2 = new Block(); var join = new Block();
        var value = new LocalVariable("value", new(null, "value"));
        var other = new LocalVariable("other", new(null, "other"));
        var first = new Instruction(-1, OpCode.Phi, value, new Immediate(90), new Immediate(11), new Immediate(91), new Immediate(22));
        var second = new Instruction(-1, OpCode.Phi, other, new Immediate(900), new Immediate(111), new Immediate(910), new Immediate(222));
        join.Instructions = [first, second, new(-1, OpCode.Return, value)];
        cfg.Blocks.AddRange(reverseRemoval ? [cfg.EntryBlock, a, b, dead2, dead1, join, cfg.ExitBlock]
            : [cfg.EntryBlock, a, b, dead1, dead2, join, cfg.ExitBlock]);
        void Link(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }
        Link(cfg.EntryBlock, a); Link(cfg.EntryBlock, b);
        Link(dead1, join); Link(a, join); Link(dead2, join); Link(b, join); Link(join, cfg.ExitBlock);
        // A disconnected cycle is unreachable too. Exit itself must be retained.
        Link(dead1, dead2); Link(dead2, dead1);
        cfg.RemoveUnreachableBlocks(); cfg.RemoveUnreachableBlocks();
        Assert.That(join.Predecessors, Is.EqualTo(new[] { a, b }));
        Assert.That(first.Operands.Skip(1).Cast<Immediate>().Select(i => i.Value), Is.EqualTo(new long[] { 11, 22 }));
        Assert.That(second.Operands.Skip(1).Cast<Immediate>().Select(i => i.Value), Is.EqualTo(new long[] { 111, 222 }));
        Assert.That(cfg.Blocks, Does.Contain(cfg.ExitBlock));
    }

    [Test]
    public void InconsistentPhiMappingLeavesTheGraphIntactForDiagnosis()
    {
        var (method, read, _, _) = StaticFieldSelectionTests.Create("valid", 0);
        var cfg = method.ControlFlowGraph!; var merge = cfg.FindBlockByInstruction(read)!;
        var phi = merge.Instructions.Single(i => i.OpCode == OpCode.Phi);
        var dead = new Block(); cfg.Blocks.Add(dead);
        dead.Successors.Add(merge); merge.Predecessors.Insert(0, dead);
        var inputs = phi.Operands.ToArray(); var edges = merge.Predecessors.ToArray();
        cfg.RemoveUnreachableBlocks(); cfg.RemoveUnreachableBlocks();
        Assert.That(merge.Predecessors, Is.EqualTo(edges));
        Assert.That(phi.Operands, Is.EqualTo(inputs));
        Assert.That(cfg.Blocks, Does.Contain(dead));
    }

    [Test]
    public void ReachableUnknownInputStillPreventsFieldRecovery()
    {
        var (method, read, _, _) = StaticFieldSelectionTests.Create("unknown", 0);
        var cfg = method.ControlFlowGraph!; var merge = cfg.FindBlockByInstruction(read)!;
        var phi = merge.Instructions.Single(i => i.OpCode == OpCode.Phi);
        var dead = new Block { Instructions = [new(-1, OpCode.Jump, merge)] };
        cfg.Blocks.Add(dead); dead.Successors.Add(merge); merge.Predecessors.Insert(0, dead);
        var inputs = phi.Operands.ToList(); inputs.Insert(1, new Immediate(100)); phi.SetOperands(inputs);
        cfg.RemoveUnreachableBlocks();
        Assert.That(StaticFieldSelectionRecovery.Run(method), Is.False);
        Assert.That(read.OpCode, Is.EqualTo(OpCode.Move));
    }
}
