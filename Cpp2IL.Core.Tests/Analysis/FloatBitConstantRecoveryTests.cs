using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FloatBitConstantRecoveryTests
{
    [TestCase(false)] [TestCase(true)]
    public void AConstantMergeNeedsIdenticalBitsOnEveryIncomingEdge(bool conflict)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Merge", app.SystemTypes.SystemSingleType, MethodAttributes.Static, []);
        var merged = new LocalVariable("merged", new Register(null, "MERGED"));
        var result = new LocalVariable("result", new Register(null, "RESULT"));
        var move = new Instruction(1, OpCode.Move, result, merged) { IntegerToFloatBitMoveWidth = 32 };
        method.ControlFlowGraph = new([new(0, OpCode.Phi, merged, new Immediate(0x7F800000), new Immediate(conflict ? 0 : 0x7F800000)), move, new(2, OpCode.Return, result)]);
        Assert.That(FloatBitConstantRecovery.Run(method), Is.EqualTo(!conflict));
        Assert.That(move.OpCode, Is.EqualTo(conflict ? OpCode.Move : OpCode.BitCast));
    }

    [TestCase(true)] [TestCase(false)]
    public void TypedIntegerParameterIsReinterpretedRatherThanNumericallyConverted(bool single)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var floating = single ? t.SystemSingleType : t.SystemDoubleType;
        var integer = single ? t.SystemInt32Type : t.SystemInt64Type;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "FloatInput" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", floating, MethodAttributes.Public | MethodAttributes.Static, integer);
        var source = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "X0"), integer) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "V0"), integer);
        var move = new Instruction(0, OpCode.Move, result, source) { IntegerToFloatBitMoveWidth = single ? 32 : 64 };
        method.ControlFlowGraph = new([move, new(1, OpCode.Return, result)]);
        method.Locals = [source, result]; method.ParameterLocals = [source]; method.AnalysisWarnings = [];
        SsaSimplifier.Run(method);
        Assert.That(move.OpCode, Is.EqualTo(OpCode.BitCast));
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        var random = new Random(925);
        for (var i = 0; i < 1000; i++)
        {
            var bits = i == 0 ? (single ? 0x7F800000L : 0x7FF0000000000000L) : random.NextInt64(long.MinValue, long.MaxValue);
            object input = single ? (object)unchecked((int)bits) : bits;
            var returned = run.Invoke(null, [input])!;
            Assert.That(single ? BitConverter.SingleToInt32Bits((float)returned) : BitConverter.DoubleToInt64Bits((double)returned),
                Is.EqualTo(single ? unchecked((int)bits) : bits));
        }
    }

    [TestCase(0x7F800000L, true)] [TestCase(0x80000000L, true)] [TestCase(1L, true)]
    [TestCase(0x7FC12345L, true)] [TestCase(0x7FF0000000000000L, false)]
    [TestCase(long.MinValue, false)] [TestCase(1L, false)]
    public void FmovConstantKeepsIeeeBitsAfterSsaCleanup(long bits, bool single)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var floating = single ? t.SystemSingleType : t.SystemDoubleType;
        var integer = single ? t.SystemInt32Type : t.SystemInt64Type;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "FloatBits" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", floating, MethodAttributes.Public | MethodAttributes.Static);
        var source = new LocalVariable("source", new Register(null, "X25"), integer);
        var result = new LocalVariable("result", new Register(null, "V1"), integer);
        var move = new Instruction(1, OpCode.Move, result, source) { IntegerToFloatBitMoveWidth = single ? 32 : 64 };
        method.ControlFlowGraph = new([new(0, OpCode.Move, source, new Immediate(bits)), move, new(2, OpCode.Return, result)]);
        method.Locals = [source, result]; method.ParameterLocals = []; method.AnalysisWarnings = [];
        SsaSimplifier.Run(method);
        Assert.That(move.OpCode, Is.EqualTo(OpCode.BitCast));
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        var returned = run.Invoke(null, null)!;
        Assert.That(single ? BitConverter.SingleToInt32Bits((float)returned) : BitConverter.DoubleToInt64Bits((double)returned),
            Is.EqualTo(single ? unchecked((int)bits) : bits));
    }
}
