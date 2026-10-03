using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text.Json;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeScalarMathResultTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Load() => app = TestGameLoader.LoadSimple2019Game();
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static float SingleArithmetic(float a, float b, uint operation) => operation switch
    {
        0x1e212800 => a + b,
        0x1e213800 => a - b,
        _ => a * b
    };

    [TestCase(0x1e212800U)] // fadd s0,s0,s1
    [TestCase(0x1e213800U)] // fsub s0,s0,s1
    [TestCase(0x1e210800U)] // fmul s0,s0,s1
    public void DoubleOnlyMathConsumerCannotWidenItsSinglePrecisionProducer(uint operation)
    {
        var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "MathInput" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemSingleType, MethodAttributes.Public | MethodAttributes.Static, t.SystemSingleType, t.SystemSingleType);
        var bytes = new[] { operation, 0x1e21c000U }.SelectMany(BitConverter.GetBytes).ToArray(); // fsqrt s0,s0
        method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0).ToList();
        var body = new List<Instruction>();
        var lifter = new NewArmV8InstructionSet();
        for (var i = 0; i < native.Count; i++) lifter.ConvertInstructionStatement(native[i], native, i, body, [], method);
        var callee = (MethodAnalysisContext)body.Single(i => i.OpCode == OpCode.Call).Operands[0];
        Assert.That(callee.ReturnType.FullName, Is.EqualTo("System.Double"));
        var harness = new AggregateExecutionHarness(app);
        var bound = harness.Method(callee); bound.CilMethodBody = new CilMethodBody();
        bound.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, bound.Parameters[0]);
        bound.CilMethodBody.Instructions.Add(CilOpCodes.Call, bound.DeclaringModule!.DefaultImporter.ImportMethod(typeof(Math).GetMethod("Sqrt", [typeof(double)])!));
        bound.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        body.Add(new(-1, OpCode.Return, new Register(null, "V0")));
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ParameterOperands = [new Register(null, "V0"), new Register(null, "V1")]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method); LocalVariables.ResolveTypesAndFields(method);
        SsaSimplifier.Run(method); DeadCodeEliminator.Run(method); SsaForm.Remove(method); CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
        var run = harness.Emit(method).GetMethod("Run")!;
        var random = new Random(100402);
        for (var i = 0; i < 20000; i++)
        {
            var a = BitConverter.Int32BitsToSingle(random.Next(0x00800000, 0x7f800000));
            var b = BitConverter.Int32BitsToSingle(random.Next(0x00800000, 0x7f800000));
            var expected = MathF.Sqrt(SingleArithmetic(a, b, operation));
            var actual = (float)run.Invoke(null, [a, b])!;
            Assert.That(BitConverter.SingleToInt32Bits(actual), Is.EqualTo(BitConverter.SingleToInt32Bits(expected)),
                $"operation={operation:X8}, a={a:R}, b={b:R}");
        }
    }
    private static readonly Lazy<JsonElement[]> Evidence = new(() =>
    {
        using var data = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "Fixtures", "arm64-sqrt-oracle.json")));
        return data.RootElement.GetProperty("cases").EnumerateArray().Select(r => r.Clone()).ToArray();
    });
    public static IEnumerable<TestCaseData> Variants() => Evidence.Value.GroupBy(r => r.GetProperty("word").GetUInt32())
        .SelectMany(g => new[] { -1, 0, 1 }.Select(half => new TestCaseData(g.Key, half)
            .SetName("NativeScalarMath_" + g.Key.ToString("X8") + "_half" + half)));

    [TestCaseSource(nameof(Variants))]
    public void SqrtThroughActualCilPreservesScalarRoundingAndPhysicalRegisterBits(uint word, int half)
    {
        var rows = Evidence.Value.Where(r => r.GetProperty("word").GetUInt32() == word).ToArray();
        var single = rows[0].GetProperty("fp").GetInt32() == 32;
        var t = app.SystemTypes; var scalar = single ? t.SystemSingleType : t.SystemDoubleType;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "ScalarMath" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", half < 0 ? scalar : t.SystemUInt64Type, MethodAttributes.Public | MethodAttributes.Static, scalar);
        var bytes = BitConverter.GetBytes(word); method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0).ToList();
        var destination = "V" + rows[0].GetProperty("destination").GetInt32();
        List<Instruction> body = [
            new(-1, OpCode.Move, new Register(null, destination + "_L"), new Immediate(unchecked((long)0xFEDCBA9876543210UL))),
            new(-1, OpCode.Move, new Register(null, destination + "_H"), new Immediate(unchecked((long)0xABCDABCDABCDABCDUL)))];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        Assert.That(body.Any(i => i.OpCode == OpCode.NotImplemented), Is.False);
        var call = body.Single(i => i.OpCode == OpCode.Call);
        var callee = (MethodAnalysisContext)call.Operands[0];
        Assert.That(callee.Name, Is.EqualTo("Sqrt"));
        Assert.That(callee.ReturnType.FullName, Is.EqualTo("System.Double"), "This fixture must exercise the double-only fallback.");
        Assert.That(call.HasSignatureArguments, Is.True);
        var harness = new AggregateExecutionHarness(app);
        var bound = harness.Method(callee); bound.CilMethodBody = new CilMethodBody();
        bound.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, bound.Parameters[0]);
        bound.CilMethodBody.Instructions.Add(CilOpCodes.Call, bound.DeclaringModule!.DefaultImporter.ImportMethod(typeof(Math).GetMethod("Sqrt", [typeof(double)])!));
        bound.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        body.Add(new(-1, OpCode.Return, new Register(null, destination + (half < 0 ? "" : half == 0 ? "_L" : "_H"))));
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ParameterOperands = [new Register(null, "V1")]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method); LocalVariables.ResolveTypesAndFields(method);
        SsaSimplifier.Run(method); DeadCodeEliminator.Run(method); SsaForm.Remove(method); CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
        var run = harness.Emit(method).GetMethod("Run")!;
        foreach (var row in rows)
        {
            var input = row.GetProperty("input").GetUInt64();
            object fp = single ? (object)BitConverter.Int32BitsToSingle(unchecked((int)input)) : BitConverter.Int64BitsToDouble(unchecked((long)input));
            var result = run.Invoke(null, [fp])!;
            var bits = half >= 0 ? (ulong)result : single ? unchecked((uint)BitConverter.SingleToInt32Bits((float)result))
                : unchecked((ulong)BitConverter.DoubleToInt64Bits((double)result));
            Assert.That(bits, Is.EqualTo(row.GetProperty(half < 0 ? "result" : half == 0 ? "low" : "high").GetUInt64()),
                $"word={word:X8} input={input:X16} half={half}");
        }
    }
}
