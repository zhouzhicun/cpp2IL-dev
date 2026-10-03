using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class SmallIntegerAggregateProjectionTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private GenericInstanceTypeAnalysisContext Record(params TypeAnalysisContext[] fields)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Record" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < fields.Length; i++) owner.InjectFieldContext("Member" + i, fields[i], FieldAttributes.Public);
        return new(owner, []);
    }
    // Reflection lets the same tests run against frozen Core versions lacking the new annotation.
    private static readonly FieldInfo? FmovWidth = typeof(Instruction).GetField("IntegerToFloatBitMoveWidth");
    private static Instruction Fmov(Instruction instruction, int width)
    { FmovWidth?.SetValue(instruction, width);return instruction; }
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private static void Cleanup(MethodAnalysisContext method)
    {
        for (var i = 0; i < 3; i++) { DeadCodeEliminator.Run(method);SsaSimplifier.Run(method); }
        SsaForm.Remove(method);CopyCoalescer.Run(method);DeadCodeEliminator.Run(method);LocalVariables.RemoveUnused(method);
    }
    private static object Make(Type type, params object[] fields)
    {
        var result = Activator.CreateInstance(type)!;
        var members = type.GetFields();for (var i = 0; i < fields.Length; i++) members[i].SetValue(result, fields[i]);return result;
    }

    [Test, Combinatorial]
    public void FloatingMemberFromIntegerRegisterKeepsItsOriginalBits([Values(0, 1, 2)] int shape, [Values] bool decoded)
    {
        var t = _app.SystemTypes;
        var type = shape == 0 ? Record(t.SystemBooleanType, t.SystemSingleType)
            : shape == 1 ? Record(t.SystemBooleanType, Record(t.SystemSingleType)) : Record(t.SystemSingleType, t.SystemInt32Type);
        var method = ((InjectedTypeAnalysisContext)type.GenericType).InjectMethodContext("Read", t.SystemSingleType, MethodAttributes.Public | MethodAttributes.Static, t.SystemInt32Type, type);
        method.ParameterOperands = [new Register(null, "X0"), new Register(null, "X1")];method.AnalysisWarnings = [];
        if (decoded)
        {
            var words = shape == 2 ? new uint[] { 0xaa0103f3, 0x1e270260 } : new uint[] { 0xaa0103f3, 0xd360fe68, 0x1e270100 };
            var native = Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), 0xb000).ToList();
            Assert.That(native.Last().Mnemonic, Is.EqualTo(Arm64Mnemonic.FMOV));
            if (shape != 2) Assert.That(native[1].Mnemonic, Is.EqualTo(Arm64Mnemonic.LSR));
            var body = new List<Instruction>();
            for (var i = 0; i < native.Count; i++) new NewArmV8InstructionSet().ConvertInstructionStatement(native[i], native, i, body, [], method);
            if (FmovWidth != null) Assert.That(FmovWidth.GetValue(body.Single(i => i.Destination is Register { Name: "V0" })), Is.EqualTo(32));
            body.Add(new(body.Count, OpCode.Return, new Register(null, "V0")));
            method.ControlFlowGraph = new ISILControlFlowGraph(body);method.DominatorInfo = new(method.ControlFlowGraph);
            SsaForm.Build(method);LocalVariables.CreateAll(method);
        }
        else
        {
            var input = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "X1"), type);
            var copy = L("copy");var normalized = L("normalized");var shifted = L("shifted");var output = L("float", t.SystemSingleType);
            var body = new List<Instruction> { new(0, OpCode.Move, copy, input) { IntegerMoveWidth = 64 } };
            if (shape != 2)
            {
                body.Add(new(1, OpCode.Convert, normalized, t.SystemUInt64Type, copy) { Address = 0xb004 });
                body.Add(new(2, OpCode.ShiftRightUnsigned, shifted, normalized, new Immediate(32)) { Address = 0xb004, IntegerShiftWidth = 64 });
            }
            body.Add(Fmov(new(body.Count, OpCode.Move, output, shape == 2 ? copy : shifted) { Address = 0xb008 }, 32));
            body.Add(new(body.Count, OpCode.Return, output));
            method.ControlFlowGraph = new ISILControlFlowGraph(body);method.ParameterLocals = [input];method.Locals = [input, copy, normalized, shifted, output];
        }
        Assert.That(IntegerAggregateParameterRecovery.Run(method, new Arm64CallingConventionResolver()), Is.True);
        Assert.That(IntegerAggregateParameterRecovery.Run(method, new Arm64CallingConventionResolver()), Is.False);
        LocalVariables.ResolveTypesAndFields(method);Cleanup(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Read")!;var record = run.GetParameters()[1].ParameterType;
        var random = new Random(388);uint[] edges = [0, 0x80000000, 1, 0x7f800000, 0xff800000, 0x7fc12345, 0xffc12345, 0x7f7fffff, uint.MaxValue];
        for (var trial = 0; trial < 3000; trial++)
        {
            var bits = trial < edges.Length ? edges[trial] : (uint)random.NextInt64(0, 1L << 32);
            var value = BitConverter.Int32BitsToSingle((int)bits);
            var argument = shape == 2 ? Make(record, value, trial) : shape == 1
                ? Make(record, trial % 2 == 0, Make(record.GetField("Member1")!.FieldType, value)) : Make(record, trial % 2 == 0, value);
            var actual = (float)run.Invoke(null, [171, argument])!;
            Assert.That(BitConverter.SingleToInt32Bits(actual), Is.EqualTo((int)bits));
        }
    }

    [Test, Combinatorial]
    public void FloatingProjectionCoversBothLanesAndTheLastArgumentRegister([Values(0, 1, 2, 3)] int shape, [Values] bool decoded)
    {
        var t = _app.SystemTypes;var single = shape >= 2;
        var type = shape == 0 ? Record(t.SystemDoubleType, t.SystemInt64Type)
            : shape == 1 ? Record(t.SystemInt64Type, t.SystemDoubleType)
            : shape == 2 ? Record(t.SystemInt64Type, t.SystemBooleanType, t.SystemSingleType)
            : Record(t.SystemInt32Type, t.SystemSingleType);
        var first = shape == 0 ? 0 : shape == 3 ? 7 : 6;
        var parameters = Enumerable.Repeat<TypeAnalysisContext>(t.SystemInt64Type, first).Append(type).ToArray();
        var method = ((InjectedTypeAnalysisContext)type.GenericType).InjectMethodContext("Read", single ? t.SystemSingleType : t.SystemDoubleType,
            MethodAttributes.Public | MethodAttributes.Static, parameters);
        method.ParameterOperands = Enumerable.Range(0, first + 1).Select(i => (IOperand)new Register(null, $"X{i}")).ToList();method.AnalysisWarnings = [];
        var selected = shape is 1 or 2 ? first + 1 : first;
        if (decoded)
        {
            // MOV X19, Xn; optional LSR X8, X19, #32; FMOV S0,W8 or D0,X19.
            var words = single ? new uint[] { 0xaa0003f3u | (uint)selected << 16, 0xd360fe68, 0x1e270100 }
                : new uint[] { 0xaa0003f3u | (uint)selected << 16, 0x9e670260 };
            var native = Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), 0xc000).ToList();var body = new List<Instruction>();
            Assert.That(native.Last().Mnemonic, Is.EqualTo(Arm64Mnemonic.FMOV));
            for (var i = 0; i < native.Count; i++) new NewArmV8InstructionSet().ConvertInstructionStatement(native[i], native, i, body, [], method);
            if (FmovWidth != null) Assert.That(FmovWidth.GetValue(body.Single(i => i.Destination is Register { Name: "V0" })), Is.EqualTo(single ? 32 : 64));
            body.Add(new(body.Count, OpCode.Return, new Register(null, "V0")));
            method.ControlFlowGraph = new ISILControlFlowGraph(body);method.DominatorInfo = new(method.ControlFlowGraph);
            SsaForm.Build(method);LocalVariables.CreateAll(method);
        }
        else
        {
            var low = new LocalVariable(method.Parameters[first].ParameterName, new Register(null, $"X{first}"), type);
            var high = L($"X{first + 1}");var copy = L("copy");var shift = L("shift");var result = L("float");
            var body = new List<Instruction> { new(0, OpCode.Move, copy, selected == first ? low : high) { IntegerMoveWidth = 64 } };
            if (single) body.Add(new(1, OpCode.ShiftRightUnsigned, shift, copy, new Immediate(32)) { IntegerShiftWidth = 64 });
            body.Add(Fmov(new(body.Count, OpCode.Move, result, single ? shift : copy), single ? 32 : 64));body.Add(new(body.Count, OpCode.Return, result));
            method.ParameterLocals = [low];method.Locals = [low, high, copy, shift, result];method.ControlFlowGraph = new ISILControlFlowGraph(body);
        }
        Assert.That(IntegerAggregateParameterRecovery.Run(method, new Arm64CallingConventionResolver()), Is.True);
        Assert.That(IntegerAggregateParameterRecovery.Run(method, new Arm64CallingConventionResolver()), Is.False);
        LocalVariables.ResolveTypesAndFields(method);Cleanup(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Read")!;var record = run.GetParameters()[first].ParameterType;
        var random = new Random(3881);ulong[] edges = single ? [0, 0x80000000, 0x7f800001, 0xffc12345, uint.MaxValue]
            : [0, 0x8000000000000000, 0x7ff0000000000001, 0xfff8123456789abc, ulong.MaxValue];
        for (var trial = 0; trial < 1000; trial++)
        {
            var bytes = new byte[8];random.NextBytes(bytes);var bits = trial < edges.Length ? edges[trial] : BitConverter.ToUInt64(bytes);
            object value = single ? (object)BitConverter.Int32BitsToSingle((int)bits) : BitConverter.Int64BitsToDouble((long)bits);
            var argument = shape == 0 ? Make(record, value, (long)trial) : shape == 1 ? Make(record, (long)trial, value)
                : shape == 2 ? Make(record, (long)trial, trial % 2 == 0, value) : Make(record, trial, value);
            var args = Enumerable.Repeat<object>(713L, first).Append(argument).ToArray();var actual = run.Invoke(null, args)!;
            var observed = single ? (ulong)(uint)BitConverter.SingleToInt32Bits((float)actual) : (ulong)BitConverter.DoubleToInt64Bits((double)actual);
            Assert.That(observed, Is.EqualTo(single ? (uint)bits : bits));
        }
    }

    [TestCase(32)] [TestCase(64)]
    public void SingleLaneBooleanProjectionKeepsEveryByte(int width)
    {
        var t = _app.SystemTypes;var type = Record(t.SystemBooleanType, t.SystemSingleType);var ret = width == 32 ? t.SystemUInt32Type : t.SystemUInt64Type;
        var method = ((InjectedTypeAnalysisContext)type.GenericType).InjectMethodContext("Read", ret, MethodAttributes.Public | MethodAttributes.Static, t.SystemInt32Type, type);
        var input = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "X1"), type);var copy = L("copy");var result = L("result", ret);
        method.ParameterOperands = [new Register(null, "X0"), input.Register];method.ParameterLocals = [input];method.Locals = [input, copy, result];method.AnalysisWarnings = [];
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, OpCode.Move, copy, input) { IntegerMoveWidth = 64 },
            new(1, OpCode.And, result, copy, new Immediate(255)) { IntegerArithmeticWidth = width }, new(2, OpCode.Return, result)]);
        Assert.That(IntegerAggregateParameterRecovery.Run(method, new Arm64CallingConventionResolver()), Is.True);Cleanup(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Read")!;
        for (var i = 0; i < 256; i++)
        {
            var b = (byte)i;var flag = System.Runtime.CompilerServices.Unsafe.As<byte, bool>(ref b);
            var value = Make(run.GetParameters()[1].ParameterType, flag, 4.75f);
            Assert.That(Convert.ToUInt64(run.Invoke(null, [29, value])), Is.EqualTo((ulong)i));
        }
    }

    [TestCase("unknown-fmov")] [TestCase("wrong-fmov-width")] [TestCase("narrow-copy")]
    [TestCase("non-byte-shift")] [TestCase("padding")] [TestCase("unknown-shift-width")]
    [TestCase("different-conversion-address")] [TestCase("wrong-conversion-type")]
    [TestCase("redefined")] [TestCase("integer-field")] [TestCase("hfa")]
    public void FloatingProjectionRequiresCompleteRegisterAndLayoutEvidence(string kind)
    {
        var t = _app.SystemTypes;var type = kind == "hfa" ? Record(t.SystemSingleType, t.SystemSingleType)
            : Record(t.SystemBooleanType, kind == "integer-field" ? t.SystemInt32Type : t.SystemSingleType);
        var method = ((InjectedTypeAnalysisContext)type.GenericType).InjectMethodContext("Read", t.SystemSingleType, MethodAttributes.Public | MethodAttributes.Static, type);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "X0"), type);var copy = L("copy");var normal = L("normal");var shifted = L("shifted");var output = L("output");
        var producer = new Instruction(0, OpCode.Move, copy, input) { IntegerMoveWidth = kind == "narrow-copy" ? 32 : 64 };
        var conversion = new Instruction(1, OpCode.Convert, normal, kind == "wrong-conversion-type" ? t.SystemInt32Type : t.SystemUInt64Type, copy) { Address = kind == "different-conversion-address" ? 0x9100UL : 0x9000UL };
        var shift = new Instruction(2, OpCode.ShiftRightUnsigned, shifted, normal, new Immediate(kind == "non-byte-shift" ? 31 : kind == "padding" ? 8 : 32)) { Address = 0x9000, IntegerShiftWidth = kind == "unknown-shift-width" ? 0 : 64 };
        var move = Fmov(new Instruction(3, OpCode.Move, output, shifted), kind == "unknown-fmov" ? 0 : kind == "wrong-fmov-width" ? 64 : 32);
        var body = new List<Instruction> { producer, conversion, shift, move, new(4, OpCode.Return, output) };
        if (kind == "redefined") body.Insert(1, new(-1, OpCode.Move, copy, new Immediate(0)));
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ParameterOperands = [input.Register];method.ParameterLocals = [input];method.Locals = [input, copy, normal, shifted, output];method.ControlFlowGraph = new ISILControlFlowGraph(body);
        var before = string.Join("\n", method.ControlFlowGraph.Instructions);
        if (kind == "integer-field")
        {
            // The integer member can now be projected, but FMOV must still transfer its bits,
            // never become a numeric integer-to-float conversion or a float field read.
            Assert.That(IntegerAggregateParameterRecovery.Run(method, new Arm64CallingConventionResolver()), Is.True);
            Assert.That(move.OpCode, Is.EqualTo(OpCode.Move));
            Assert.That(move.Operands[1], Is.SameAs(shifted));
            Assert.That(FmovWidth!.GetValue(move), Is.EqualTo(32));
            return;
        }
        Assert.That(IntegerAggregateParameterRecovery.Run(method, new Arm64CallingConventionResolver()), Is.False);
        Assert.That(string.Join("\n", method.ControlFlowGraph.Instructions), Is.EqualTo(before));
    }
}
