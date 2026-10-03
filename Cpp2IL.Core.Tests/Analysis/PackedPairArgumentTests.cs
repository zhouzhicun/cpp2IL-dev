using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public partial class IntegerPairArgumentRecoveryTests
{
    [TestCase(false)] [TestCase(true)]
    public void NativeReturnCapturesBothIntegerRegistersBeforeDeadCodeRemoval(bool nested)
    {
        var t = _app.SystemTypes;
        var words = Struct("ReturnWords", t.SystemInt32Type, t.SystemInt32Type);
        var type = nested ? Struct("ReturnNested", words, words)
            : Struct("ReturnFlat", t.SystemInt32Type, t.SystemInt32Type, t.SystemInt32Type, t.SystemInt32Type);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "NativeReturn", t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static, t.SystemUInt64Type, t.SystemUInt64Type);
        var native = Disarm.Disassembler.Disassemble(BitConverter.GetBytes(0xD65F03C0u), 0x4000).ToList();
        var body = new System.Collections.Generic.List<Instruction>();
        new Cpp2IL.Core.InstructionSets.NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        var pack = body.Single(i => i.OpCode == OpCode.PackIntegerPair);
        Assert.That(((Register)pack.Operands[2]).Name, Is.EqualTo("X0"));
        Assert.That(((Register)pack.Operands[3]).Name, Is.EqualTo("X1"));
        var low = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "X0"), t.SystemUInt64Type) { ParameterIndex = 0 };
        var high = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "X1"), t.SystemUInt64Type) { ParameterIndex = 1 };
        var result = new LocalVariable("result", (Register)pack.Operands[0], type);
        pack.SetOperands(result, type, low, high);
        body.Single(i => i.OpCode == OpCode.Return).SetOperands(result);
        method.ControlFlowGraph = new(body); method.ParameterLocals = [low, high]; method.Locals = [low, high, result]; method.AnalysisWarnings = [];
        DeadCodeEliminator.Run(method);
        Assert.That(IntegerPairArgumentRecovery.LowerPacks(method), Is.True);
        SsaSimplifier.Run(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        Assert.That(AggregateExecutionHarness.Flatten(run.Invoke(null, [0xFFFFFFFF80000000UL, 0x7FFFFFFF12345678UL])!),
            Is.EqualTo(new object[] { int.MinValue, -1, 0x12345678, int.MaxValue }));
    }

    [TestCase(false, false)] [TestCase(true, false)] [TestCase(false, true)]
    public void PackedPairReconstructsEveryFieldFromItsActualRegisterLane(bool nested, bool smallAggregateLane)
    {
        var t = _app.SystemTypes;
        var words = Struct("TwoWords", t.SystemInt32Type, t.SystemInt32Type);
        var type = nested ? Struct("FourWords", words, words)
            : Struct("FourWords", t.SystemInt32Type, t.SystemInt32Type, t.SystemInt32Type, t.SystemInt32Type);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Unrelated", "ExecutePair", t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static,
            smallAggregateLane ? words : t.SystemUInt64Type, t.SystemUInt64Type);
        var low = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "ARG0"), method.Parameters[0].ParameterType) { ParameterIndex = 0 };
        var high = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "ARG1"), t.SystemUInt64Type) { ParameterIndex = 1 };
        var result = new LocalVariable("result", new Register(null, "PAIR"), type);
        var pack = new Instruction(0, OpCode.PackIntegerPair, result, type, low, high) { Address = 0x4000 };
        method.ControlFlowGraph = new([pack, new(1, OpCode.Return, result)]);
        method.ParameterLocals = [low, high]; method.Locals = [low, high, result]; method.AnalysisWarnings = [];
        Assert.That(IntegerPairArgumentRecovery.LowerPacks(method), Is.True);
        Assert.That(IntegerPairArgumentRecovery.LowerPacks(method), Is.False);
        PackedIntegerOperandRecovery.Run(method);
        SsaSimplifier.Run(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var random = new Random(6402);
        for (var trial = 0; trial < 1000; trial++)
        {
            var a = (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1);
            var b = (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1);
            var c = (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1);
            var d = (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1);
            object lo = (ulong)(uint)a | (ulong)(uint)b << 32;
            if (smallAggregateLane) { var at = 0; lo = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType, [a, b], ref at); }
            var hi = (ulong)(uint)c | (ulong)(uint)d << 32;
            Assert.That(AggregateExecutionHarness.Flatten(run.Invoke(null, [lo, hi])!), Is.EqualTo(new object[] { a, b, c, d }));
        }
    }

    [TestCase(0)] [TestCase(1)]
    public void PackedWholeValueDoesNotOverwriteTheOtherChangedLane(int wholeLane)
    {
        var t = _app.SystemTypes;
        var type = Struct("FourSignedWords", t.SystemInt32Type, t.SystemInt32Type, t.SystemInt32Type, t.SystemInt32Type);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Unrelated", "WholePacked", t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static, type, t.SystemUInt64Type);
        var whole = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "ARG0"), type) { ParameterIndex = 0 };
        var other = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "ARG1"), t.SystemUInt64Type) { ParameterIndex = 1 };
        var result = new LocalVariable("result", new Register(null, "PAIR"), type);
        var pack = new Instruction(0, OpCode.PackIntegerPair, result, type, wholeLane == 0 ? whole : other, wholeLane == 0 ? other : whole);
        method.ControlFlowGraph = new([pack, new(1, OpCode.Return, result)]);
        method.ParameterLocals = [whole, other]; method.Locals = [whole, other, result]; method.AnalysisWarnings = [];
        Assert.That(IntegerPairArgumentRecovery.LowerPacks(method), Is.True);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var at = 0;
        var value = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType, [1, -2, 3, -4], ref at);
        var replacement = (ulong)unchecked((uint)int.MinValue) | (ulong)(uint)int.MaxValue << 32;
        var expected = wholeLane == 0 ? new object[] { 1, -2, int.MinValue, int.MaxValue } : [int.MinValue, int.MaxValue, 3, -4];
        Assert.That(AggregateExecutionHarness.Flatten(run.Invoke(null, [value, replacement])!), Is.EqualTo(expected));
    }
}
