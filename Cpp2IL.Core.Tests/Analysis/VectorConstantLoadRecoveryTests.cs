using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class VectorConstantLoadRecoveryTests
{
    [TestCase("valid", true)] [TestCase("ordered", false)] [TestCase("scalar", false)]
    [TestCase("unmapped", false)] [TestCase("dynamic", false)] [TestCase("partial", false)]
    public void OnlyAnEntireProvenReadOnlyVectorLaneBecomesBits(string shape, bool expected)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Pool", app.SystemTypes.SystemInt64Type, MethodAttributes.Static, []);
        var result = new LocalVariable("bits", new Register(null, "BITS"), app.SystemTypes.SystemInt64Type);
        var memory = new MemoryOperand(shape == "dynamic" ? result : null, addend: 0x123456);
        var load = new Instruction(0, OpCode.Move, result, memory)
        {
            MemoryAccessSize = shape == "partial" ? 4 : 8,
            NativeMemoryLane = shape == "scalar" ? null : new(16, 8, 8, shape == "ordered")
        };
        method.ControlFlowGraph = new([load]);
        const long bits = 0x3F8000003F19999A;
        Assert.That(VectorConstantLoadRecovery.Run(method, address =>
        {
            Assert.That(address, Is.EqualTo(0x123456UL));
            return shape == "unmapped" ? null : bits;
        }), Is.EqualTo(expected));
        if (expected) Assert.That(((Immediate)load.Operands[1]).Value, Is.EqualTo(bits));
        else Assert.That(load.Operands[1], Is.EqualTo(memory));
    }
}
