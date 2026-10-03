using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ScalarFloatConstantLoadRecoveryTests
{
    [TestCase(4, 0x431D8000UL, 157.5d)]
    [TestCase(8, 0x3FF8000000000000UL, 1.5d)]
    public void ConvertsProvenFloatingLoadFromReadOnlyAddress(int size, ulong bits, double expected)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "FloatPool",
            app.SystemTypes.SystemVoidType, MethodAttributes.Static, []);
        var destination = new LocalVariable("value", new Register(null, "S1"),
            size == 4 ? app.SystemTypes.SystemSingleType : app.SystemTypes.SystemDoubleType);
        var load = new Instruction(0xE2D26C, OpCode.Move, destination, new MemoryOperand(addend: 0x506280))
        {
            MemoryAccessSize = size,
            NativeMemoryAccess = new(size, size * 8, false, true, false)
        };
        method.ControlFlowGraph = new([load]);

        Assert.That(ScalarFloatConstantLoadRecovery.Run(method, (address, width) =>
        {
            Assert.Multiple(() => { Assert.That(address, Is.EqualTo(0x506280UL)); Assert.That(width, Is.EqualTo(size)); });
            return bits;
        }), Is.True);
        Assert.That(load.Operands[1], size == 4
            ? Is.TypeOf<FloatLiteral>().With.Property("Value").EqualTo((float)expected)
            : Is.TypeOf<DoubleLiteral>().With.Property("Value").EqualTo(expected));
    }

    [TestCase(false, false, 4)]
    [TestCase(true, true, 4)]
    [TestCase(true, false, 2)]
    public void RejectsNonFloatingOrderedOrUnsupportedLoads(bool floating, bool ordered, int size)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "NotFloatPool",
            app.SystemTypes.SystemVoidType, MethodAttributes.Static, []);
        var destination = new LocalVariable("value", new Register(null, "S1"), app.SystemTypes.SystemSingleType);
        var memory = new MemoryOperand(addend: 0x506280);
        var load = new Instruction(0, OpCode.Move, destination, memory)
        {
            MemoryAccessSize = size,
            NativeMemoryAccess = new(size, size * 8, false, floating, ordered)
        };
        method.ControlFlowGraph = new([load]);
        Assert.That(ScalarFloatConstantLoadRecovery.Run(method, (_, _) => 0x431D8000UL), Is.False);
        Assert.That(load.Operands[1], Is.EqualTo(memory));
    }
}
