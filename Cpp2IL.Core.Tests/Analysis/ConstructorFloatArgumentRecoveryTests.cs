using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ConstructorFloatArgumentRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    public static IEnumerable<object[]> Conversions()
    {
        foreach (var source in new[] { "Int32", "UInt32", "Int64", "UInt64" })
        foreach (var target in new[] { "Single", "Double" })
        foreach (var scale in new[] { 0, 7, source.EndsWith("64") ? 64 : 32 })
            yield return [source, target, scale];
    }
    private TypeAnalysisContext Type(string name) => name switch
    {
        "Int32" => _app.SystemTypes.SystemInt32Type, "UInt32" => _app.SystemTypes.SystemUInt32Type,
        "Int64" => _app.SystemTypes.SystemInt64Type, "UInt64" => _app.SystemTypes.SystemUInt64Type,
        "Single" => _app.SystemTypes.SystemSingleType, _ => _app.SystemTypes.SystemDoubleType
    };
    private sealed record Fixture(MethodAnalysisContext Method, MethodAnalysisContext Ctor,
        Instruction Allocation, Instruction Conversion, List<Instruction> Body, LocalVariable Input);
    private Fixture Build(string source, string target, int scale)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Delay" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        owner.InjectFieldContext("Value", Type(target), FieldAttributes.Public);
        var ctor = owner.InjectMethodContext(".ctor", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, Type(target));
        var method = owner.InjectMethodContext("Run", owner, MethodAttributes.Public | MethodAttributes.Static, Type(source));
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "INPUT"), Type(source));
        var result = new LocalVariable("result", new Register(null, "RESULT"), owner);
        var value = new LocalVariable("value", new Register(null, "VALUE"), Type(target));
        var condition = new LocalVariable("condition", new Register(null, "CONDITION"), _app.SystemTypes.SystemBooleanType);
        var allocation = new Instruction(-1, OpCode.Newobj, result, owner) { Address = 0x5100 };
        var conversion = new Instruction(-1, OpCode.IntegerToFloat, value, Type(target), input, Type(source), new Immediate(scale)) { Address = 0x5108 };
        var failure = new Instruction(-1, OpCode.Throw, _app.SystemTypes.SystemExceptionType);
        List<Instruction> body = [allocation, new(-1, OpCode.CheckEqual, condition, result, new Immediate(0)),
            new(-1, OpCode.ConditionalJump, failure, condition), conversion,
            new(-1, OpCode.CallVoid, ctor, result, value), new(-1, OpCode.Return, result), failure];
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ControlFlowGraph = new(body); method.ParameterLocals = [input];
        method.Locals = [input, result, value, condition]; method.AnalysisWarnings = [];
        return new(method, ctor, allocation, conversion, body, input);
    }

    [TestCaseSource(nameof(Conversions))]
    public void ConversionKeepsSourceWidthSignednessAndScaleAtConstruction(string source, string target, int scale)
    {
        var f = Build(source, target, scale);
        Assert.That(ObjectConstructionRecovery.Run(f.Method), Is.True);
        Assert.That(f.Allocation.OpCode, Is.EqualTo(OpCode.ConstructObject));
        var captured = f.Method.ControlFlowGraph!.Instructions.Single(i => i.Destination == f.Allocation.Operands[2]);
        Assert.That(captured.OpCode, Is.EqualTo(OpCode.IntegerToFloat));
        Assert.That(captured.Address, Is.EqualTo(f.Conversion.Address));
        Assert.That(captured.Operands.Skip(1), Is.EqualTo(f.Conversion.Operands.Skip(1)));
        var h = new AggregateExecutionHarness(_app); var ctor = h.Constructor(f.Ctor);
        ctor.CilMethodBody!.Instructions.Add(CilOpCodes.Ldarg_0);
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, ctor.Parameters[0]);
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Stfld, ctor.DeclaringType!.Fields.Single(x => x.Name == "Value"));
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = h.Emit(f.Method).GetMethod("Run")!;
        ulong[] edges = [0, 1, 0x7fffffff, 0x80000000, uint.MaxValue, long.MaxValue, 1UL << 63, ulong.MaxValue,
            (1UL << 54) + 3, (1UL << 63) + (1UL << 39) + 1];
        var random = new Random(599);
        for (var n = 0; n < 200; n++)
        {
            var bytes = new byte[8]; random.NextBytes(bytes);
            var bits = n < edges.Length ? edges[n] : BitConverter.ToUInt64(bytes);
            object input = source switch { "Int32" => (object)unchecked((int)bits), "UInt32" => (uint)bits,
                "Int64" => unchecked((long)bits), _ => bits };
            var result = run.Invoke(null, [input])!;
            var actual = result.GetType().GetField("Value")!.GetValue(result)!;
            if (target == "Single")
            {
                var expected = source switch { "Int32" => (float)(int)input, "UInt32" => (float)(uint)input,
                    "Int64" => (float)(long)input, _ => (float)(ulong)input };
                Assert.That(BitConverter.SingleToInt32Bits((float)actual), Is.EqualTo(BitConverter.SingleToInt32Bits(MathF.ScaleB(expected, -scale))));
            }
            else
            {
                var expected = source switch { "Int32" => (double)(int)input, "UInt32" => (double)(uint)input,
                    "Int64" => (double)(long)input, _ => (double)(ulong)input };
                Assert.That(BitConverter.DoubleToInt64Bits((double)actual), Is.EqualTo(BitConverter.DoubleToInt64Bits(Math.ScaleB(expected, -scale))));
            }
        }
    }

    [TestCase("memory")] [TestCase("write")] [TestCase("implicit-frame")]
    [TestCase("negative-scale")] [TestCase("excess-scale")] [TestCase("source-type")]
    [TestCase("target-type")] [TestCase("address")]
    public void UnprovedConversionIsNotMovedAcrossTheAllocationGuard(string shape)
    {
        var f = Build("Int32", "Single", 0);
        switch (shape)
        {
            case "memory": f.Conversion.SetOperand(2, new MemoryOperand(f.Input)); break;
            case "write": f.Conversion.AggregateStoreSize = 4; break;
            case "implicit-frame": f.Conversion.AggregateFrameDefinitions = [new Register(null, "FRAME")]; break;
            case "negative-scale": f.Conversion.SetOperand(4, new Immediate(-1)); break;
            case "excess-scale": f.Conversion.SetOperand(4, new Immediate(33)); break;
            case "source-type": f.Conversion.SetOperand(3, _app.SystemTypes.SystemObjectType); break;
            case "target-type": f.Conversion.SetOperand(1, _app.SystemTypes.SystemInt32Type); break;
            case "address": f.Conversion.SetOperand(2, new AddressOf(f.Input)); break;
        }
        var before = string.Join("\n", f.Method.ControlFlowGraph!.Instructions);
        Assert.That(ObjectConstructionRecovery.Run(f.Method), Is.False);
        Assert.That(string.Join("\n", f.Method.ControlFlowGraph.Instructions), Is.EqualTo(before));
    }
}
