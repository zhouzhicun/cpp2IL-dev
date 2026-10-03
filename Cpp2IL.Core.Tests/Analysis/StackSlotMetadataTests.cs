using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class StackSlotMetadataTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase(48, false), TestCase(64, true)]
    public void SignatureProtectsEveryByteOfAnUntypedFrameArgument(int size, bool throughAlias)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Payload" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < size / 8; i++) owner.InjectFieldContext("Part" + i, _app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var callee = owner.InjectMethodContext("Consume", _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, type);
        var start = new LocalVariable("frame", new Register(null, "stack_-100"));
        var tail = new LocalVariable("tail", new Register(null, "stack_-" + (256 - size + 4).ToString("X")));
        var outside = new LocalVariable("outside", new Register(null, "stack_-" + (256 - size).ToString("X")));
        var alias = new LocalVariable("pointer", new Register(null, "X2"));
        var save = new Instruction(0, OpCode.Move, tail, new Immediate(123)) { MemoryAccessSize = 4 };
        var extra = new Instruction(1, OpCode.Move, outside, new Immediate(456)) { MemoryAccessSize = 4 };
        IOperand argument = throughAlias ? alias : new AddressOf(start);
        var cfg = new ISILControlFlowGraph([save, extra, new(2, OpCode.Move, alias, new AddressOf(start)), new(3, OpCode.CallVoid, callee, argument), new(4, OpCode.Return)]);
        var protectedSlots = StackSlotAliasing.AddressedSlotOffsets(cfg, _app);
        Assert.That(protectedSlots.Contains(StackSlotAliasing.SlotOffset(tail)!.Value), Is.True);
        Assert.That(protectedSlots.Contains(StackSlotAliasing.SlotOffset(outside)!.Value), Is.False);
        SsaSimplifier.Run(cfg, [], protectedSlots);
        DeadCodeEliminator.Run(cfg);
        Assert.That(save.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(extra.OpCode, Is.EqualTo(OpCode.Nop));
    }

    [Test]
    public void UnknownExtentDoesNotPretendThatBytesAfterThirtyTwoAreDead()
    {
        var start = new LocalVariable("frame", new Register(null, "stack_-100"));
        var tail = new LocalVariable("tail", new Register(null, "stack_-C0"));
        var write = new Instruction(0, OpCode.Move, tail, new Immediate(123)) { MemoryAccessSize = 8 };
        var cfg = new ISILControlFlowGraph([write, new(1, OpCode.CallVoid, new Immediate(42), new AddressOf(start)), new(2, OpCode.Return)]);
        SsaSimplifier.Run(cfg, [], StackSlotAliasing.AddressedSlotOffsets(cfg, _app));
        DeadCodeEliminator.Run(cfg);
        Assert.That(write.OpCode, Is.EqualTo(OpCode.Move));
    }
}
