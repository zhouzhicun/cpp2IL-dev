using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class LateSemanticReviewTests
{
    [Test]
    public void UnknownNativeStorageIsNotInventedFromTheScalarConsumerType()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "Late" + Guid.NewGuid().ToString("N"),
            t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Read", t.SystemSingleType,
            MethodAttributes.Public | MethodAttributes.Static, [t.SystemIntPtrType]);
        var pointer = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "X0"), t.SystemIntPtrType)
            { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "S0"), t.SystemSingleType);
        method.ParameterLocals = [pointer]; method.Locals = [pointer, result]; method.AnalysisWarnings = [];
        var memory = new MemoryOperand(pointer, addend: 36);
        var load = new Instruction(0, OpCode.Move, result, memory)
            { Address = 0x1234, MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, true, false) };
        method.ControlFlowGraph = new([load, new(1, OpCode.Return, result)]);
        LateSemanticReview.Run(method);
        Assert.That(load.Operands[1], Is.EqualTo(memory));
        Assert.That(load.Address, Is.EqualTo(0x1234));
        Assert.That(load.MemoryAccessSize, Is.EqualTo(4));
        Assert.That(pointer.Type, Is.SameAs(t.SystemIntPtrType));
    }
}
