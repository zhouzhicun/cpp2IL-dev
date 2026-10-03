using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class BoxValueRecoveryTests
{
    [Test]
    public void UsesTheTypedProducerInsteadOfTheReusedFramesOldType()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "BoxValue", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", app.SystemTypes.SystemObjectType, MethodAttributes.Static);
        var value = new LocalVariable("value", new Register(null, "X0"), app.SystemTypes.SystemInt32Type);
        var slot = new LocalVariable("slot", new Register(null, "stack_-B8"), app.SystemTypes.SystemBooleanType);
        var result = new LocalVariable("result", new Register(null, "result"), app.SystemTypes.SystemObjectType);
        var box = new Instruction(2, OpCode.Box, result, app.SystemTypes.SystemInt32Type, new AddressOf(slot));
        method.ControlFlowGraph = new ISILControlFlowGraph([new(0, OpCode.Move, slot, value), box, new(3, OpCode.Return, result)]);
        Assert.That(BoxValueRecovery.Run(method), Is.True);
        Assert.That(box.Operands[2], Is.SameAs(value));
        Assert.That(BoxValueRecovery.Run(method), Is.False);
    }

    [Test]
    public void AdjacentStoreAndBoxIgnoreAnUnrelatedSiblingFrameAddress()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "BranchBox", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", app.SystemTypes.SystemObjectType, MethodAttributes.Static);
        var slot = new LocalVariable("slot", new Register(null, "stack_-74"));
        var unrelated = new LocalVariable("unrelated", new Register(null, "stack_-90"));
        var address = new LocalVariable("address", new Register(null, "X9"));
        var result = new LocalVariable("result", new Register(null, "X0"), app.SystemTypes.SystemObjectType);
        var store = new Instruction(0, OpCode.Move, slot, new Immediate(0))
            { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) };
        var box = new Instruction(1, OpCode.Box, result, app.SystemTypes.SystemInt32Type, new AddressOf(slot));
        var cfg = new ISILControlFlowGraph([]);
        var left = new Block { ID = 2, Instructions = [store, box, new(2, OpCode.Return, result)] };
        var right = new Block { ID = 3, Instructions = [new(3, OpCode.Move, address, new AddressOf(unrelated)), new(4, OpCode.Return, result)] };
        cfg.EntryBlock.Successors.Add(left); cfg.EntryBlock.Successors.Add(right);
        left.Predecessors.Add(cfg.EntryBlock); right.Predecessors.Add(cfg.EntryBlock);
        left.Successors.Add(cfg.ExitBlock); right.Successors.Add(cfg.ExitBlock);
        cfg.ExitBlock.Predecessors.Add(left); cfg.ExitBlock.Predecessors.Add(right);
        cfg.Blocks.AddRange([left, right]); method.ControlFlowGraph = cfg;

        Assert.That(BoxValueRecovery.Run(method), Is.True);
        Assert.That(box.Operands[2], Is.TypeOf<Immediate>());
        Assert.That(((Immediate)box.Operands[2]).Value, Is.Zero);
    }
}
