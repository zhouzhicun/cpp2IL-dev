using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameStructCopyRecoveryTests
{
    private static Register R(string name) => new(null, name);
    private static MethodAnalysisContext Method(List<Instruction> instructions)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "FrameCopies", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        method.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        return method;
    }

    [TestCase(108, true)]
    [TestCase(64, false)]
    public void WholeCopyReplacesInitializationWithAnIndependentSsaValue(long length, bool whole)
    {
        var initial = new Instruction(0, OpCode.Move, R("stack_-260"), new Immediate(0));
        var produced = new Instruction(1, OpCode.Move, R("stack_-650"), R("TEMPRET")) { AggregateStoreSize = 108 };
        var copy = new Instruction(5, OpCode.Call, new Immediate(0x100), R("X0"), R("X0"), R("X1"), R("X2"));
        var read = new Instruction(6, OpCode.Move, R("result"), R("stack_-260"));
        var method = Method([initial, produced,
            new(2, OpCode.Move, R("X0"), new AddressOf(R("stack_-260"))),
            new(3, OpCode.Move, R("X1"), new AddressOf(R("stack_-650"))),
            new(4, OpCode.Move, R("X2"), new Immediate(length)), copy, read, new(7, OpCode.Return, R("result"))]);
        Assert.That(FrameStructCopyRecovery.Run(method, _ => "memcpy"), Is.EqualTo(whole));
        if (!whole) { Assert.That(copy.IsCall, Is.True); return; }
        method.DominatorInfo = new DominatorInfo(method.ControlFlowGraph!);
        SsaForm.Build(method);
        Assert.That(((Register)copy.Operands[0]).Version, Is.Not.EqualTo(((Register)initial.Operands[0]).Version));
        Assert.That(read.Operands[1], Is.EqualTo(copy.Operands[0]), "the later read must see the copy, not a new alias version or zero-init");
        Assert.That(copy.Operands[1], Is.EqualTo(produced.Operands[0]), "taking memcpy's source address does not write the source");
    }

    [TestCase(108, true)] [TestCase(107, false)] [TestCase(-1, true)] [TestCase(0, false)]
    public void CheckedCopyRequiresAProvedSufficientDestinationCapacityBeforeSsa(int capacity, bool recovered)
    {
        var produced = new Instruction(0, OpCode.Move, R("stack_-200"), R("TEMPRET")) { AggregateStoreSize = 108 };
        IOperand bound = capacity == 0 ? R("UNKNOWN_BOUND") : new Immediate(capacity);
        var copy = new Instruction(3, OpCode.Call, new Immediate(0x100), R("X0"), R("X0"), R("X1"), new Immediate(108), bound);
        var method = Method([produced,
            new(1, OpCode.Move, R("X0"), new AddressOf(R("stack_-400"))),
            new(2, OpCode.Move, R("X1"), new AddressOf(R("stack_-200"))), copy, new(4, OpCode.Return)]);
        FrameStructCopyRecovery.Run(method, _ => "__memcpy_chk");
        Assert.That(copy.OpCode, Is.EqualTo(recovered ? OpCode.Move : OpCode.Call));
    }

    [TestCase(32, false)] [TestCase(64, true)]
    public void TruncatingAPointerCannotBeRecoveredAsAFrameCopy(int pointerWidth, bool recovered)
    {
        var produced = new Instruction(0, OpCode.Move, R("stack_-200"), R("TEMPRET")) { AggregateStoreSize = 108 };
        var pointer = new Instruction(1, OpCode.Move, R("X1"), new AddressOf(R("stack_-200"))) { IntegerMoveWidth = pointerWidth };
        var copy = new Instruction(3, OpCode.Call, new Immediate(0x100), R("X0"), R("X0"), R("X1"), new Immediate(108));
        var method = Method([produced, pointer,
            new(2, OpCode.Move, R("X0"), new AddressOf(R("stack_-400"))), copy, new(4, OpCode.Return)]);
        FrameStructCopyRecovery.Run(method, _ => "memcpy");
        Assert.That(copy.OpCode, Is.EqualTo(recovered ? OpCode.Move : OpCode.Call));
    }
}
