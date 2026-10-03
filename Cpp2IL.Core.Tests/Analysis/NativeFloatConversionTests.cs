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

public class NativeFloatConversionTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static readonly Lazy<JsonElement[]> Evidence = new(() =>
    {
        using var document = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "Fixtures", "arm64-float-oracle.json")));
        return document.RootElement.GetProperty("cases").EnumerateArray().Select(r => r.Clone()).ToArray();
    });
    public static IEnumerable<TestCaseData> Variants() => Evidence.Value.GroupBy(r => r.GetProperty("word").GetUInt32())
        .Select(g => new TestCaseData(g.Key).SetName("NativeFloatConversion_" + g.Key.ToString("X8")));

    [TestCaseSource(nameof(Variants))]
    public void CILValueMatchesTheNativeCpuIncludingRoundingSaturationAndNaN(uint word)
    {
        var rows = Evidence.Value.Where(r => r.GetProperty("word").GetUInt32() == word).ToArray(); var first = rows[0];
        var fp = first.GetProperty("fp").GetInt32(); var width = first.GetProperty("integer").GetInt32(); var unsigned = first.GetProperty("unsigned").GetBoolean();
        var t = _app.SystemTypes; var source = fp == 32 ? t.SystemSingleType : t.SystemDoubleType;
        var target = width == 32 ? unsigned ? t.SystemUInt32Type : t.SystemInt32Type : unsigned ? t.SystemUInt64Type : t.SystemInt64Type;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "FloatingContract" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", target, MethodAttributes.Public | MethodAttributes.Static, source);
        var bytes = BitConverter.GetBytes(word); method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
        List<Instruction> body = [];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        Assert.That(body.Any(i => i.OpCode == OpCode.NotImplemented), Is.False, native[0].ToString());
        Assert.That(body.Count(i => i.OpCode == OpCode.FloatToInteger), Is.EqualTo(1), native[0].ToString());
        var rounding = first.GetProperty("rounding").GetString() switch { "M" => 1, "P" => 2, "N" => 3, "A" => 4, _ => 0 };
        Assert.That(((Immediate)body.Single(i => i.OpCode == OpCode.FloatToInteger).Operands[4]).Value, Is.EqualTo(rounding), native[0].ToString());
        body.Add(new(-1, OpCode.Return, new Register(null, "X0")));
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ParameterOperands = [new Register(null, "V1")]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method); LocalVariables.ResolveTypesAndFields(method);
        SsaSimplifier.Run(method); DeadCodeEliminator.Run(method);
        SsaForm.Remove(method); CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        foreach (var row in rows)
        {
            var inputBits = row.GetProperty("input").GetUInt64();
            object input = fp == 32 ? (object)BitConverter.Int32BitsToSingle(unchecked((int)inputBits)) : BitConverter.Int64BitsToDouble(unchecked((long)inputBits));
            var returned = run.Invoke(null, [input])!;
            ulong bits = returned switch { uint v => v, int v => unchecked((uint)v), ulong v => v, long v => unchecked((ulong)v), _ => throw new Exception("Wrong result type") };
            Assert.That(bits, Is.EqualTo(row.GetProperty("value").GetUInt64()), $"word={word:X8}, input={inputBits:X16}");
        }
    }
}
