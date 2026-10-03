using System.Collections.Generic;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Tests.Analysis;

public class GenericDispatchOutputTests
{
    private static LocalVariable Local(string name) => new(name, new Register(null, name));

    [Test]
    public void EarlierInvocationAtSameStackOffsetDoesNotKeepDeadOutputAlive()
    {
        var slot = Local("stack_-40");
        var cfg = new ISILControlFlowGraph([]);
        var earlier = new Instruction(0, OpCode.CallVoid, Imm(100), new AddressOf(slot));
        var current = new Instruction(1, OpCode.CallVoid, Imm(100), new AddressOf(slot));
        cfg.EntryBlock.Instructions.AddRange(new[] { earlier, current });
        cfg.EntryBlock.Successors.Add(cfg.ExitBlock);
        cfg.ExitBlock.Predecessors.Add(cfg.EntryBlock);
        Assert.That(GenericVirtualMethodDispatch.RemoveHelperIfUnused(cfg, current, -0x40), Is.True);
        Assert.That(earlier.OpCode, Is.EqualTo(OpCode.CallVoid));
    }

    [Test]
    public void AliasEstablishedBeforeHelperCanStillReadItsOutput()
    {
        var slot = Local("stack_-40"); var alias = Local("alias"); var value = Local("value");
        var cfg = new ISILControlFlowGraph([]);
        var helper = new Instruction(1, OpCode.CallVoid, Imm(100), new AddressOf(slot));
        cfg.EntryBlock.Instructions.AddRange(new Instruction[] {
            new(0, OpCode.Move, alias, new AddressOf(slot)), helper,
            new(2, OpCode.Move, value, new MemoryOperand(alias)), new(3, OpCode.Return, value) });
        cfg.EntryBlock.Successors.Add(cfg.ExitBlock); cfg.ExitBlock.Predecessors.Add(cfg.EntryBlock);
        Assert.That(GenericVirtualMethodDispatch.RemoveHelperIfUnused(cfg, helper, -0x40), Is.False);
    }

    [Test]
    public void LaterRewrittenInvocationAllowsEarlierHelperAndLookupCleanup()
    {
        var slot = Local("stack_-40");
        var cfg = new ISILControlFlowGraph([]);
        var first = new Instruction(0, OpCode.CallVoid, Imm(100), new AddressOf(slot));
        var second = new Instruction(1, OpCode.CallVoid, Imm(100), new AddressOf(slot));
        cfg.EntryBlock.Instructions.AddRange(new[] { first, second });
        cfg.EntryBlock.Successors.Add(cfg.ExitBlock); cfg.ExitBlock.Predecessors.Add(cfg.EntryBlock);
        Assert.That(GenericVirtualMethodDispatch.RemoveHelperIfUnused(cfg, first, -0x40), Is.False);
        var matches = new List<InterfaceDispatchRecovery.Match> {
            new(null!, null!, cfg.EntryBlock, null!, null!, true, first, -0x40),
            new(null!, null!, cfg.EntryBlock, null!, null!, true, second, -0x40) };
        GenericVirtualMethodDispatch.FinishRewrites(cfg, matches);
        Assert.That(first.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(second.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(matches.TrueForAll(m => !m.FastPathOnly), Is.True);
    }

    [TestCase("none")]
    [TestCase("indirect")]
    [TestCase("field")]
    [TestCase("address_field")]
    [TestCase("array")]
    [TestCase("length")]
    public void SharedOutputKeepsHelperUntilAllConsumersAreGone(string consumer)
    {
        var slot = Local("stack_-40");
        var target = Local("target");
        var helper = new Instruction(0, OpCode.CallVoid, Imm(100), new AddressOf(slot));
        var load = new Instruction(1, OpCode.Move, target, slot);
        var cfg = new ISILControlFlowGraph([]);
        cfg.EntryBlock.Instructions.AddRange(new[] { helper, load });
        if (consumer == "indirect")
            cfg.EntryBlock.Instructions.Add(new(-1, OpCode.IndirectCall, target, Local("result")));
        else if (consumer != "none")
        {
            IOperand value = consumer switch
            {
                "field" => new FieldReference(null!, slot, 0),
                "address_field" => new AddressOf(new FieldReference(null!, slot, 0)),
                "array" => new ArrayAccess(slot, Imm(0)),
                _ => new ArrayLength(slot)
            };
            cfg.EntryBlock.Instructions.Add(new(-1, OpCode.CallVoid, Imm(200), value));
        }
        cfg.EntryBlock.Successors.Add(cfg.ExitBlock);
        cfg.ExitBlock.Predecessors.Add(cfg.EntryBlock);
        Assert.That(GenericVirtualMethodDispatch.RemoveHelperIfUnused(cfg, helper, -0x40), Is.EqualTo(consumer == "none"));
        Assert.That(helper.OpCode, Is.EqualTo(consumer == "none" ? OpCode.Nop : OpCode.CallVoid));
    }

    [TestCase("none", true)]
    [TestCase("unrelated_store", true)]
    [TestCase("call", false)]
    [TestCase("indirect", false)]
    [TestCase("low_store", false)]
    [TestCase("high_store", false)]
    [TestCase("overlap", false)]
    [TestCase("unknown_store", false)]
    [TestCase("field_store", false)]
    [TestCase("array_store", false)]
    [TestCase("arith_memory_store", false)]
    [TestCase("escape", false)]
    [TestCase("before", false)]
    [TestCase("other_block", false)]
    public void RequiresBothReloadsFromUnclobberedSameBlockOutput(string mutation, bool expected)
    {
        var slot = Local("stack_-40");
        var infoSlot = Local("stack_-38");
        var target = Local("target");
        var info = Local("info");
        var helper = new Instruction(0, OpCode.CallVoid, Imm(100), Local("entry"), Local("method"), new AddressOf(slot));
        var targetLoad = new Instruction(1, OpCode.Move, target, slot);
        var infoLoad = new Instruction(2, OpCode.Move, info, infoSlot);
        var call = new Instruction(3, OpCode.IndirectCall, target, Local("result"), info);
        var block = new Block { Instructions = [helper, targetLoad, infoLoad, call] };
        Instruction? clobber = mutation switch
        {
            "call" => new(-1, OpCode.CallVoid, Imm(200)),
            "indirect" => new(-1, OpCode.IndirectCall, Local("anotherTarget"), Local("result2")),
            "low_store" => new(-1, OpCode.Move, slot, Imm(0)),
            "high_store" => new(-1, OpCode.Move, infoSlot, Imm(0)),
            "overlap" => new(-1, OpCode.Move, Local("stack_-44"), Imm(0)),
            "unrelated_store" => new(-1, OpCode.Move, Local("stack_-80"), Imm(0)),
            "unknown_store" => new(-1, OpCode.Move, new MemoryOperand(Local("pointer")), Imm(0)),
            "field_store" => new(-1, OpCode.Move, new FieldReference(null!, Local("alias"), 0), Imm(0)),
            "array_store" => new(-1, OpCode.Move, new ArrayAccess(Local("alias"), Imm(0)), Imm(0)),
            "arith_memory_store" => new(-1, OpCode.Xor, new MemoryOperand(Local("alias")), Imm(0), Imm(1)),
            "escape" => new(-1, OpCode.Move, Local("escaped"), new AddressOf(slot)),
            _ => null
        };
        if (clobber != null) block.Instructions.Insert(1, clobber);
        if (mutation == "before") { block.Instructions.Remove(infoLoad); block.Instructions.Insert(0, infoLoad); }
        if (mutation == "other_block") block.Instructions.Remove(infoLoad);
        Assert.That(GenericVirtualMethodDispatch.HasReachingOutputPair(block, helper, targetLoad, infoLoad, call, -0x40), Is.EqualTo(expected));
    }
}
