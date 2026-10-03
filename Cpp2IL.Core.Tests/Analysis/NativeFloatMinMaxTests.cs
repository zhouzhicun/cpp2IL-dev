using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text.Json;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeFloatMinMaxTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Load() => app = TestGameLoader.LoadSimple2019Game();
    private static readonly Lazy<JsonElement[]> Evidence = new(() =>
    {
        using var data = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory,
            "Fixtures", "arm64-float-minmax-oracle.json")));
        return data.RootElement.GetProperty("cases").EnumerateArray().Select(r => r.Clone()).ToArray();
    });
    public static IEnumerable<TestCaseData> Variants() => Evidence.Value.GroupBy(r => r.GetProperty("word").GetUInt32())
        .SelectMany(g => new[] { -1, 0, 1 }.Select(half => new TestCaseData(g.Key, half)
            .SetName("NativeFloatMinMax_" + g.Key.ToString("X8") + "_half" + half)));

    [TestCaseSource(nameof(Variants))]
    public void DecoderThroughCILMatchesNativeNaNPayloadAndSignedZero(uint word, int half)
    {
        var rows = Evidence.Value.Where(r => r.GetProperty("word").GetUInt32() == word).ToArray(); var first = rows[0];
        var single = first.GetProperty("fp").GetInt32() == 32;
        var type = single ? app.SystemTypes.SystemSingleType : app.SystemTypes.SystemDoubleType;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "FloatMinMax" + Guid.NewGuid().ToString("N"),
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", half < 0 ? type : app.SystemTypes.SystemUInt64Type,
            MethodAttributes.Public | MethodAttributes.Static, type, type);
        var bytes = BitConverter.GetBytes(word); method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
        var destination = "V" + first.GetProperty("destination").GetInt32();
        List<Instruction> body =
        [
            new(-1, OpCode.Move, new Register(null, destination + "_L"), new Immediate(unchecked((long)0xBAD0BAD0BAD0BAD0UL))),
            new(-1, OpCode.Move, new Register(null, destination + "_H"), new Immediate(unchecked((long)0xBAD1BAD1BAD1BAD1UL)))
        ];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        Assert.That(body.Count(i => i.OpCode == OpCode.FloatMinMax), Is.EqualTo(1), native[0].ToString());
        Assert.That(body.Any(i => i.OpCode == OpCode.NotImplemented), Is.False, native[0].ToString());
        body.Add(new(-1, OpCode.Return, new Register(null, destination + (half < 0 ? "" : half == 0 ? "_L" : "_H"))));
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ParameterOperands = [new Register(null, "V1"), new Register(null, "V2")]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method); LocalVariables.ResolveTypesAndFields(method);
        SsaSimplifier.Run(method); DeadCodeEliminator.Run(method); SsaForm.Remove(method); CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        object FP(ulong bits) => single ? (object)BitConverter.Int32BitsToSingle(unchecked((int)bits))
            : BitConverter.Int64BitsToDouble(unchecked((long)bits));
        foreach (var row in rows)
        {
            var a = row.GetProperty("left").GetUInt64(); var b = row.GetProperty("right").GetUInt64();
            var result = run.Invoke(null, [FP(a), FP(b)])!;
            var bits = half >= 0 ? (ulong)result : single ? unchecked((uint)BitConverter.SingleToInt32Bits((float)result))
                : unchecked((ulong)BitConverter.DoubleToInt64Bits((double)result));
            Assert.That(bits, Is.EqualTo(row.GetProperty(half < 0 ? "result" : half == 0 ? "low" : "high").GetUInt64()),
                $"{word:X8} a={a:X16}, b={b:X16}, half={half}");
        }
    }

    [TestCase(0x1EE25820U)] // FMIN H0,H1,H2 (FP16 is outside this S/D contract).
    [TestCase(0x4EA2F420U)] // Vector FMIN V0.4S,V1.4S,V2.4S.
    public void LifterDoesNotAcceptAnotherFloatingShape(uint word)
    {
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "MinMaxShape" + Guid.NewGuid().ToString("N"),
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        List<Instruction> body = [];
        Assert.That(Arm64FloatMinMaxLifter.TryLift(word, 0, method,
            (address, opcode, operands) => { var result = new Instruction(0, opcode, operands); body.Add(result); return result; }), Is.False);
        Assert.That(body, Is.Empty);
    }
}
