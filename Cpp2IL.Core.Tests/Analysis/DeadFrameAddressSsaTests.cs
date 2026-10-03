using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Tests.Analysis;

public class DeadFrameAddressSsaTests
{
    private static Register Slot => new(null, "stack_-C0");
    private static Register Pointer => new(null, "X1");
    private static Register Value => new(null, "value");

    private static Instruction Ins(int index, OpCode code, params IOperand[] operands) => new(index, code, operands.ToList());

    private static void Check(List<Instruction> code, Instruction read, bool clobbered)
    {
        var original = code.ToArray();
        var graph = new ISILControlFlowGraph(code);
        SsaForm.Build(graph, new DominatorInfo(graph));
        var definition = (Register)original[0].Destination!;
        var use = (Register)read.Operands[1];
        Assert.That(use.Version == definition.Version, Is.EqualTo(!clobbered));
        Assert.That(original.All(i => graph.Instructions.Contains(i)), Is.True, "Evidence instructions must survive SSA");
    }

    [TestCase(false)]
    [TestCase(true)]
    public void DeadPointerDoesNotInvalidateStoredValue(bool overwrite)
    {
        var read = Ins(3, OpCode.Move, Value, Slot);
        var code = new List<Instruction> { Ins(0, OpCode.Move, Slot, new Immediate(42)),
            Ins(1, OpCode.Move, Pointer, new AddressOf(Slot)) };
        if (overwrite) code.Add(Ins(2, OpCode.Move, Pointer, new Immediate(0)));
        code.Add(read);
        code.Add(Ins(4, OpCode.Return, Value));
        Check(code, read, false);
    }

    [TestCase("argument")]
    [TestCase("indirect-target")]
    [TestCase("memory-base")]
    [TestCase("memory-index")]
    [TestCase("pointer-address")]
    [TestCase("read-modify-write")]
    public void LivePointerRetainsConservativeClobber(string consumer)
    {
        var read = Ins(3, OpCode.Move, Value, Slot);
        var use = consumer switch
        {
            "argument" => Ins(2, OpCode.Call, new Immediate(0x1234), Value, Pointer),
            "indirect-target" => Ins(2, OpCode.IndirectCall, Pointer, Value),
            "memory-base" => Ins(2, OpCode.Move, new MemoryOperand(Pointer), Value),
            "memory-index" => Ins(2, OpCode.Move, Value, new MemoryOperand(Value, Pointer)),
            "pointer-address" => Ins(2, OpCode.Move, Value, new AddressOf(Pointer)),
            _ => Ins(2, OpCode.Add, Pointer, Pointer, new Immediate(8))
        };
        Check([Ins(0, OpCode.Move, Slot, new Immediate(42)), Ins(1, OpCode.Move, Pointer, new AddressOf(Slot)),
            use, read, Ins(4, OpCode.Return, Value)], read, true);
    }

    [Test]
    public void CallReturnOverwritesPointerWithoutReadingIt()
    {
        var read = Ins(3, OpCode.Move, Value, Slot);
        Check([Ins(0, OpCode.Move, Slot, new Immediate(42)), Ins(1, OpCode.Move, Pointer, new AddressOf(Slot)),
            Ins(2, OpCode.Call, new Immediate(0x1234), Pointer), read, Ins(4, OpCode.Return, Value)], read, false);
    }

    [TestCase(OpCode.NotImplemented)]
    [TestCase(OpCode.Invalid)]
    [TestCase(OpCode.Interrupt)]
    public void UnknownNativeConsumerCannotProvePointerDead(OpCode code)
    {
        var read = Ins(3, OpCode.Move, Value, Slot);
        Check([Ins(0, OpCode.Move, Slot, new Immediate(42)), Ins(1, OpCode.Move, Pointer, new AddressOf(Slot)),
            Ins(2, code, new StringLiteral("STUR X0, [X1]")), read, Ins(4, OpCode.Return, Value)], read, true);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void PriorAddressAliasCanConsumePointerStorage(bool framePointer)
    {
        var pointer = framePointer ? new Register(null, "stack_-D0") : Pointer;
        var alias = new Register(null, "alias");
        var read = Ins(4, OpCode.Move, Value, Slot);
        Check([Ins(0, OpCode.Move, Slot, new Immediate(42)), Ins(1, OpCode.Move, alias, new AddressOf(pointer)),
            Ins(2, OpCode.Move, pointer, new AddressOf(Slot)), Ins(3, OpCode.CallVoid, new Immediate(0x1234), alias),
            read, Ins(5, OpCode.Return, Value)], read, true);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void EveryBranchMustKillPointerBeforeAnyUse(bool liveOnOneArm)
    {
        var read = Ins(7, OpCode.Move, Value, Slot);
        var otherArm = liveOnOneArm ? Ins(5, OpCode.CallVoid, new Immediate(0x1234), Pointer)
            : Ins(5, OpCode.Move, Pointer, new Immediate(0));
        Check([Ins(0, OpCode.Move, Slot, new Immediate(42)), Ins(1, OpCode.Move, Pointer, new AddressOf(Slot)),
            Ins(2, OpCode.ConditionalJump, otherArm, Value), Ins(3, OpCode.Move, Pointer, new Immediate(0)),
            Ins(4, OpCode.Jump, read), otherArm, Ins(6, OpCode.Jump, read), read,
            Ins(8, OpCode.Return, Value)], read, liveOnOneArm);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void LoopTraversalFindsReadAndTerminatesWithoutRead(bool live)
    {
        var read = Ins(4, OpCode.Move, Value, Slot);
        var head = live ? Ins(2, OpCode.CallVoid, new Immediate(0x1234), Pointer)
            : Ins(2, OpCode.Move, Value, new Immediate(0));
        Check([Ins(0, OpCode.Move, Slot, new Immediate(42)), Ins(1, OpCode.Move, Pointer, new AddressOf(Slot)),
            head, Ins(3, OpCode.ConditionalJump, head, Value), read, Ins(5, OpCode.Return, Value)], read, live);
    }
}
