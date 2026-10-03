using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameBoxValueCaptureTests
{
    private static Register R(string name) => new(null, name);
    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    public void BoxReadsTheStoreAfterAddressSetupUnlessThePointerWasClobbered(bool interveningCall, bool separateBlock)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "FrameBox", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", app.SystemTypes.SystemObjectType, MethodAttributes.Static);
        var store = new Instruction(3, OpCode.Move, R("stack_-B8"), R("value"));
        var box = new Instruction(4, OpCode.Call, new Immediate(0x100), R("X0"), R("klass"), R("X1"));
        var instructions = new List<Instruction> {
            new(0, OpCode.Move, R("stack_-B8"), new Immediate(0)),
            new(1, OpCode.Move, R("X1"), new AddressOf(R("stack_-B8"))) };
        if (interveningCall) instructions.Add(new(2, OpCode.CallVoid, new Immediate(0x200)));
        else if (separateBlock) instructions.Add(new(2, OpCode.Jump, store));
        instructions.AddRange([store, box, new(5, OpCode.Return, R("X0"))]);
        var cfg = method.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        FramePointerDereference.Run(method);
        Assert.That(FrameBoxValueCapture.Run(method, address => address == 0x100), Is.EqualTo(!interveningCall));
        if (interveningCall) { Assert.That(box.Operands[3], Is.TypeOf<Register>()); return; }
        method.DominatorInfo = new DominatorInfo(cfg); SsaForm.Build(method);
        Assert.That(((AddressOf)box.Operands[3]).Target, Is.EqualTo(store.Operands[0]));
    }
}
