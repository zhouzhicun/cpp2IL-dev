using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class IntegerOperandConversionTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp]
    public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private LocalVariable Local(string name, TypeAnalysisContext type) => new(name, new Register(null, name), type);

    [TestCase("Int32", true)] [TestCase("Byte", true)] [TestCase("Int64", false)]
    [TestCase("Single", false)] [TestCase("Object", false)]
    public void AManagedNarrowConsumerTruncatesWithoutRetypingWideProducer(string consumer, bool expected)
    {
        var target = _app.Assemblies.SelectMany(a => a.Types).First(t => t.FullName == "System." + consumer);
        var source = Local("nativeX", _app.SystemTypes.SystemInt64Type);
        Assert.That(IntegerOperandConversion.ForNarrowConsumer(source, target), Is.EqualTo(expected ? CilOpCodes.Conv_I4 : (CilOpCode?)null));
        Assert.That(source.Type, Is.SameAs(_app.SystemTypes.SystemInt64Type));
        Assert.That(IntegerOperandConversion.ForNarrowConsumer(Local("floating", _app.SystemTypes.SystemDoubleType), target), Is.Null);
    }

    [Test]
    public void PreservesNativeXShiftWithoutChangingAddressShape()
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "ShiftWidth", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var arm = Disassembler.Disassemble(BitConverter.GetBytes(0xD3607D09U), 0).ToList(); // LSL X9,X8,#32
        var instructions = new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(arm[0], arm, 0, instructions, [], method);
        Assert.That(instructions, Has.Count.EqualTo(1), "no casts may hide the affine expression from early recovery");
        var shift = instructions.Single();
        Assert.That(shift.OpCode, Is.EqualTo(OpCode.ShiftLeft));
        Assert.That(shift.IntegerShiftWidth, Is.EqualTo(64));
        var array = Local("array", new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemByteType));
        var result = new LocalVariable("result", new Register(null, "result"));
        shift.SetOperands(result, new ArrayLength(array), new Immediate(32));
        Assert.That(LocalVariables.PropagateIntegerResult(shift, method), Is.True);
        Assert.That(result.Type, Is.SameAs(_app.SystemTypes.SystemInt64Type));
        Assert.That(IntegerOperandConversion.For(shift).Left, Is.EqualTo(CilOpCodes.Conv_U8));
        result.Type = null; // ArrayRecovery can expose Length only after the normal inference rounds.
        method.ControlFlowGraph = new ISILControlFlowGraph([shift]);
        UntypedLocalFallback.Run(method);
        Assert.That(result.Type, Is.SameAs(_app.SystemTypes.SystemInt64Type));
        shift.OpCode = OpCode.Multiply;
        Assert.That(shift.IntegerShiftWidth, Is.Zero, "an idiom changing the operation must not inherit stale shift semantics");
    }

    [TestCase(32, 32, 1L)]
    [TestCase(64, 32, 4294967296L)]
    [TestCase(32, 31, 2147483648L)]
    [TestCase(64, 63, long.MinValue)]
    public void ConstantFoldingUsesNativeShiftCountMaskAndResultWidth(int width, int count, long expected)
    {
        var result = Local("result", width == 32 ? _app.SystemTypes.SystemInt32Type : _app.SystemTypes.SystemInt64Type);
        var shift = new Instruction(0, OpCode.ShiftLeft, result, new Immediate(1), new Immediate(count)) { IntegerShiftWidth = width };
        ConstantFolder.Run(new ISILControlFlowGraph([shift]));
        Assert.That(shift.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(((Immediate)shift.Operands[1]).Value, Is.EqualTo(expected));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void PromotesMixedIntegerOperandsWithSourceSignedness(bool unsigned)
    {
        var narrow = Local("narrow", unsigned ? _app.SystemTypes.SystemUInt32Type : _app.SystemTypes.SystemInt32Type);
        var wide = Local("wide", _app.SystemTypes.SystemInt64Type);
        var result = Local("result", _app.SystemTypes.SystemInt64Type);
        var plan = IntegerOperandConversion.For(new Instruction(0, OpCode.Add, result, narrow, wide));
        Assert.That(plan.Left, Is.EqualTo(unsigned ? CilOpCodes.Conv_U8 : CilOpCodes.Conv_I8));
        Assert.That(plan.Right, Is.Null);
        Assert.That(plan.Result, Is.Null);
    }

    [Test]
    public void NativeWordShiftTruncatesInputAndZeroExtendsWideDestination()
    {
        var wide = Local("wide", _app.SystemTypes.SystemInt64Type);
        var shift = new Instruction(0, OpCode.ShiftLeft, wide, wide, new Immediate(3)) { IntegerShiftWidth = 32 };
        var plan = IntegerOperandConversion.For(shift);
        Assert.That(plan.Left, Is.EqualTo(CilOpCodes.Conv_I4));
        Assert.That(plan.Result, Is.EqualTo(CilOpCodes.Conv_U8));
    }

    [Test]
    public void LeavesReferenceAndFloatOperandsToTheirOwnRules()
    {
        var integer = Local("integer", _app.SystemTypes.SystemInt32Type);
        foreach (var type in new[] { _app.SystemTypes.SystemObjectType, _app.SystemTypes.SystemSingleType })
        {
            var other = Local("other", type);
            Assert.That(IntegerOperandConversion.For(new Instruction(0, OpCode.Add, other, other, integer)), Is.EqualTo(default(IntegerOperandConversion.Plan)));
        }
    }

    [Test]
    public void FullIlTransfersWidenWithTheSourceSignedness(
        [Values(false, true)] bool unsignedSource, [Values(false, true)] bool unsignedDestination,
        [Values(false, true)] bool call)
    {
        var t = _app.SystemTypes;
        var sourceType = unsignedSource ? t.SystemUInt32Type : t.SystemInt32Type;
        var destinationType = unsignedDestination ? t.SystemUInt64Type : t.SystemInt64Type;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "WideConsumer" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", destinationType, MethodAttributes.Public | MethodAttributes.Static, sourceType);
        var identity = owner.InjectMethodContext("Identity", destinationType, MethodAttributes.Public | MethodAttributes.Static, destinationType);
        var source = Local(method.Parameters[0].ParameterName, sourceType); var value = Local("value", destinationType);
        method.ControlFlowGraph = new ISILControlFlowGraph([call ? new(0, OpCode.Call, identity, value, source) : new(0, OpCode.Move, value, source), new(1, OpCode.Return, value)]);
        method.Locals = [source, value]; method.ParameterLocals = [source]; method.AnalysisWarnings = [];
        var harness = new AggregateExecutionHarness(_app);
        if (call)
        {
            var callee = harness.Method(identity); callee.CilMethodBody = new CilMethodBody();
            callee.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); callee.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        var run = harness.Emit(method).GetMethod("Run")!; var random = new Random(353);
        for (var trial = 0; trial < 3000; trial++)
        {
            uint bits = trial < 4 ? new uint[] { 0, uint.MaxValue, 0x80000000, 0x7fffffff }[trial] : (uint)random.NextInt64(0, 1L << 32);
            object input = unsignedSource ? (object)bits : unchecked((int)bits);
            ulong expected = unsignedSource ? bits : unchecked((ulong)(long)(int)bits);
            object output = unsignedDestination ? (object)expected : unchecked((long)expected);
            Assert.That(run.Invoke(null, [input]), Is.EqualTo(output));
        }
    }
}
