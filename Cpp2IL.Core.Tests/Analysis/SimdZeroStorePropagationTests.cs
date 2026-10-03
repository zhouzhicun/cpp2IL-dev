using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class SimdZeroStorePropagationTests
{
    [TestCase(0, false, true)]
    [TestCase(1, false, false)]
    [TestCase(0, true, false)]
    public void MaterializesOnlyProvenZeroLanesAtStorageSites(long value, bool redefine, bool expected)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "ZeroStores", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var lane = new LocalVariable("lane", new Register(null, "V0_L", 1));
        var slotA = new LocalVariable("a", new Register(null, "stack_-20"), app.SystemTypes.SystemSingleType);
        var slotB = new LocalVariable("b", new Register(null, "stack_-10"), app.SystemTypes.SystemInt32Type);
        var temp = new LocalVariable("temp", new Register(null, "X0"));
        var first = new Instruction(1, OpCode.Move, slotA, lane);
        var second = new Instruction(2, OpCode.Move, slotB, lane);
        var other = new Instruction(3, OpCode.Move, temp, lane);
        var instructions = new List<Instruction> { new(0, OpCode.Move, lane, new Immediate(value)), first, second, other };
        if (redefine) instructions.Add(new(4, OpCode.Move, lane, new Immediate(8)));
        method.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        Assert.That(SimdZeroStorePropagation.Run(method), Is.EqualTo(expected));
        if (expected)
        {
            Assert.That(first.Operands[1], Is.TypeOf<Immediate>());
            Assert.That(((Immediate)first.Operands[1]).Value, Is.Zero);
            Assert.That(((Immediate)second.Operands[1]).Value, Is.Zero);
            Assert.That(SimdZeroStorePropagation.Run(method), Is.False);
        }
        else Assert.That(first.Operands[1], Is.SameAs(lane));
        Assert.That(other.Operands[1], Is.SameAs(lane), "ordinary register dataflow is preserved");
    }
}
