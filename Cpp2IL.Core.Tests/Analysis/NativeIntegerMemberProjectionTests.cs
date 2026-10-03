using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeIntegerMemberProjectionTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private MethodAnalysisContext Build(int shape, bool scalar = false, bool metadataType = false)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Pair" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("x", t.SystemInt32Type, FieldAttributes.Public);
        owner.InjectFieldContext("y", t.SystemInt32Type, FieldAttributes.Public);
        var pair = new GenericInstanceTypeAnalysisContext(owner, []);
        TypeAnalysisContext argument = metadataType
            ? _app.Assemblies.SelectMany(a => a.Types).Single(t => t.FullName == "UnityEngine.Vector2Int") : pair;
        var method = owner.InjectMethodContext("Read", shape is 0 or 1 ? t.SystemUInt64Type : t.SystemInt64Type,
            MethodAttributes.Public | MethodAttributes.Static, t.SystemInt64Type, scalar ? t.SystemUInt64Type : argument);
        method.ParameterOperands = [new Register(null, "X0"), new Register(null, "X1")]; method.AnalysisWarnings = [];
        // Native forms from D3BBEC/D3BBF0 and D3E8FC/D3E900; use X20 as the common saved argument.
        var operation = shape switch { 0 => 0x92407E96u, 1 => 0xD360FE95u, 2 => 0x9360FE8Bu, _ => 0x93407E8Au };
        var result = shape switch { 0 => "X22", 1 => "X21", 2 => "X11", _ => "X10" };
        var native = Disassembler.Disassemble(new uint[] { 0xAA0103F4, operation }.SelectMany(BitConverter.GetBytes).ToArray(), 0x1000).ToList();
        Assert.That(native[1].Mnemonic, Is.EqualTo(shape switch { 0 => Arm64Mnemonic.AND, 1 => Arm64Mnemonic.LSR, 2 => Arm64Mnemonic.ASR, _ => Arm64Mnemonic.SXTW }));
        var body = new List<Instruction>();
        for (var i = 0; i < native.Count; i++) new NewArmV8InstructionSet().ConvertInstructionStatement(native[i], native, i, body, [], method);
        body.Add(new(body.Count, OpCode.Return, new Register(null, result)));
        method.ControlFlowGraph = new(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method);
        return method;
    }

    private MethodInfo Emit(MethodAnalysisContext method)
    {
        LocalVariables.ResolveTypesAndFields(method);
        SsaSimplifier.Run(method); DeadCodeEliminator.Run(method);
        SsaForm.Remove(method); CopyCoalescer.Run(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        return new AggregateExecutionHarness(_app).Emit(method).GetMethod("Read")!;
    }

    [TestCase(0xABCDEF0180000001UL, 0x80000001UL)]
    [TestCase(0xFFFFFFFFFFFFFFFFUL, 0xFFFFFFFFUL)]
    [TestCase(0x100000000UL, 0UL)]
    public void NativeAndWordMaskClearsHighBitsOfAScalar(ulong value, ulong expected)
    {
        var run = Emit(Build(0, scalar: true));
        Assert.That(run.Invoke(null, [0L, value]), Is.EqualTo(expected));
    }

    [TestCase(0, -1, 123, 4294967295L)]
    [TestCase(0, 7, -1, 7L)]
    [TestCase(1, 7, -1, 4294967295L)]
    [TestCase(1, -1, 123, 123L)]
    [TestCase(2, 7, -1, -1L)]
    [TestCase(2, -1, int.MinValue, -2147483648L)]
    [TestCase(3, -1, 123, -1L)]
    [TestCase(3, int.MinValue, -1, -2147483648L)]
    public void NativeWordSelectionReadsTheExactIntegerMember(int shape, int x, int y, long expected)
    {
        var method = Build(shape);
        Assert.That(IntegerAggregateParameterRecovery.Run(method, new Arm64CallingConventionResolver()), Is.True);
        Assert.That(IntegerAggregateParameterRecovery.Run(method, new Arm64CallingConventionResolver()), Is.False);
        var run = Emit(method);
        var record = run.GetParameters()[1].ParameterType; var value = Activator.CreateInstance(record)!;
        record.GetField("x")!.SetValue(value, x); record.GetField("y")!.SetValue(value, y);
        var result = run.Invoke(null, [0L, value]);
        if (shape is 0 or 1) Assert.That(result, Is.EqualTo((ulong)expected));
        else Assert.That(result, Is.EqualTo(expected));
    }

    [TestCase(0, 4294967295L), TestCase(1, 4294967294L), TestCase(2, -2L), TestCase(3, -1L)]
    public void MetadataVectorMemberSurvivesAControlFlowEdge(int shape, long expected)
    {
        var method = Build(shape, metadataType: true);
        var body = method.ControlFlowGraph!.Instructions.ToList();
        body.Insert(1, new(-1, OpCode.Jump, body[1]));
        method.ControlFlowGraph = new(body);
        Assert.That(IntegerAggregateParameterRecovery.Run(method, new Arm64CallingConventionResolver()), Is.True);
        var run = Emit(method);
        var record = run.GetParameters()[1].ParameterType; var value = Activator.CreateInstance(record)!;
        record.GetField("m_X")!.SetValue(value, -1); record.GetField("m_Y")!.SetValue(value, -2);
        var result = run.Invoke(null, [0L, value]);
        if (shape is 0 or 1) Assert.That(result, Is.EqualTo((ulong)expected));
        else Assert.That(result, Is.EqualTo(expected));
    }

    [TestCase("unknown-width"), TestCase("partial-shift"), TestCase("narrow-copy"), TestCase("different-address"), TestCase("redefined")]
    public void IntegerMemberSelectionRequiresCompleteNativeEvidence(string kind)
    {
        var method = Build(1);
        var body = method.ControlFlowGraph!.Instructions.ToList();
        var shift = body.Single(i => i.OpCode == OpCode.ShiftRightUnsigned);
        var conversion = body.Single(i => i.OpCode == OpCode.Convert);
        if (kind == "unknown-width") shift.IntegerShiftWidth = 0;
        if (kind == "partial-shift") shift.SetOperand(2, new Immediate(31));
        if (kind == "narrow-copy") body[0].IntegerMoveWidth = 32;
        if (kind == "different-address") conversion.Address += 4;
        if (kind == "redefined") body.Insert(1, new(-1, OpCode.Move, body[0].Destination!, new Immediate(0)));
        method.ControlFlowGraph = new(body);
        var before = method.ControlFlowGraph.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(IntegerAggregateParameterRecovery.Run(method, new Arm64CallingConventionResolver()), Is.False);
        Assert.That(method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }
}
