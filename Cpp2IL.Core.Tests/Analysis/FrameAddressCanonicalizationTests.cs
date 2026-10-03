using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameAddressCanonicalizationTests
{
    private static Register Reg(string name) => new(null, name);
    private static MethodAnalysisContext Method(List<Instruction> instructions)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "FrameAddresses", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        method.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        return method;
    }

    [Test]
    public void NamesDistinctArgumentSlotsBeforeSsaAndPreservesCallClobbers()
    {
        var first = new Instruction(1, OpCode.Add, Reg("X1"), Reg("X19"), new Immediate(512));
        var second = new Instruction(2, OpCode.Add, Reg("X2"), Reg("X19"), new Immediate(400));
        var clobbered = new Instruction(4, OpCode.Add, Reg("X3"), Reg("X1"), new Immediate(8));
        var saved = new Instruction(5, OpCode.Subtract, Reg("X4"), Reg("X19"), new Immediate(112));
        var method = Method([
            new(0, OpCode.Move, Reg("X19"), new AddressOf(Reg("stack_-A80"))), first, second,
            new(3, OpCode.Call, new Immediate(0x100), Reg("X0"), Reg("X1"), Reg("X2")), clobbered, saved,
            new(6, OpCode.Move, Reg("X5"), new MemoryOperand(Reg("X4"))), new(7, OpCode.Return),
        ]);
        Assert.That(FramePointerDereference.Run(method), Is.True);
        AssertSlot(first, "stack_-880"); AssertSlot(second, "stack_-8F0"); AssertSlot(saved, "stack_-AF0");
        Assert.That(clobbered.OpCode, Is.EqualTo(OpCode.Add), "X1 does not survive the call");
        var takes = method.GetExtraData<HashSet<Instruction>>(FramePointerDereference.NonClobberingTakesKey)!;
        Assert.That(takes.Contains(first), Is.False, "the final argument slot escapes, not just its intermediate base");
        Assert.That(FramePointerDereference.Run(method), Is.False, "canonicalization is idempotent");
    }

    [TestCase(false)]
    [TestCase(true)]
    public void OnlyAgreedMergeAddressesAreCanonicalized(bool disagree)
    {
        var join = new Instruction(4, OpCode.Add, Reg("X1"), Reg("X19"), new Immediate(16));
        var alternative = new Instruction(3, OpCode.Move, Reg("X19"), new AddressOf(Reg(disagree ? "stack_-200" : "stack_-100")));
        var method = Method([
            new(0, OpCode.ConditionalJump, alternative, Reg("condition")),
            new(1, OpCode.Move, Reg("X19"), new AddressOf(Reg("stack_-100"))),
            new(2, OpCode.Jump, join), alternative, join, new(5, OpCode.Return),
        ]);
        FramePointerDereference.Run(method);
        if (disagree) Assert.That(join.OpCode, Is.EqualTo(OpCode.Add));
        else AssertSlot(join, "stack_-F0");
    }

    [Test]
    public void CapturedHiddenReturnBufferNamesEachPostCallStore()
    {
        var firstStore = new Instruction(3, OpCode.Move, new MemoryOperand(Reg("HIDDENRETBUF")), Reg("TEMPRET"));
        var secondStore = new Instruction(7, OpCode.Move, new MemoryOperand(Reg("HIDDENRETBUF")), Reg("TEMPRET"));
        var method = Method([
            new(0, OpCode.Move, Reg("X8"), new AddressOf(Reg("stack_-650"))),
            new(1, OpCode.Move, Reg("HIDDENRETBUF"), Reg("X8")),
            new(2, OpCode.Call, new Immediate(0x100), Reg("TEMPRET")), firstStore,
            new(4, OpCode.Move, Reg("X8"), new AddressOf(Reg("stack_-650"))),
            new(5, OpCode.Move, Reg("HIDDENRETBUF"), Reg("X8")),
            new(6, OpCode.Call, new Immediate(0x100), Reg("TEMPRET")), secondStore,
            new(8, OpCode.Return),
        ]);
        FramePointerDereference.Run(method);
        Assert.That(firstStore.Operands[0], Is.EqualTo(Reg("stack_-650")));
        Assert.That(secondStore.Operands[0], Is.EqualTo(Reg("stack_-650")));
        method.DominatorInfo = new DominatorInfo(method.ControlFlowGraph!);
        SsaForm.Build(method);
        Assert.That(((Register)firstStore.Operands[0]).Version, Is.Not.EqualTo(((Register)secondStore.Operands[0]).Version));
    }

    private static void AssertSlot(Instruction instruction, string name)
    {
        Assert.That(instruction.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(instruction.Operands[1], Is.TypeOf<AddressOf>());
        Assert.That(((Register)((AddressOf)instruction.Operands[1]).Target).Name, Is.EqualTo(name));
    }
}
