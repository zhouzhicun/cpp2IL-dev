using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis.Idioms;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class StackBoxEvidenceTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void RecoversTheHeaderConsumerButRejectsItsLaterScalarReuse(bool overwritten)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "StackBox", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", app.SystemTypes.SystemObjectType, MethodAttributes.Static);
        LocalVariable Local(string name, string register, int version = 1) => new(name, new Register(null, register, version));
        var beforeHeader = Local("before", "stack_-48", 0);
        var header = Local("header", "stack_-48");
        var payload = Local("value", "stack_-38");
        var scalar = Local("reused", "stack_-48", 2);
        var pointer = Local("pointer", "X0");
        var result = Local("result", "result");
        var anchor = new Instruction(2, OpCode.Move, header, app.SystemTypes.SystemInt32Type);
        var call = new Instruction(5, OpCode.Call, new StringLiteral(overwritten ? "il2cpp_vm_object_box" : "Enum.ToString"), result,
            overwritten ? new AddressOf(scalar) : pointer);
        var instructions = new List<Instruction> { new(0, OpCode.Move, pointer, new AddressOf(beforeHeader)),
            new(1, OpCode.Move, payload, new Immediate(7)), anchor };
        if (overwritten) instructions.Add(new(4, OpCode.Move, scalar, new Immediate(42)));
        instructions.Add(call); instructions.Add(new(6, OpCode.Return, result));
        method.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        var context = new MatchContext(method) { Current = anchor };
        Assert.That(new FakeBoxOnStack().Rewrite(anchor, context), Is.EqualTo(!overwritten));
        Assert.That(method.ControlFlowGraph.Instructions.Count(i => i.OpCode == OpCode.Box), Is.EqualTo(overwritten ? 0 : 1));
        if (overwritten) Assert.That(call.Operands[2], Is.TypeOf<AddressOf>());
    }
}
