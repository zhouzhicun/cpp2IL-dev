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

public class NativeVectorOracleTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static readonly Lazy<Dictionary<uint, JsonElement[]>> Evidence = new(() =>
    {
        var rows = new List<JsonElement>();
        foreach (var file in new[] { "arm64-vector-oracle.json", "arm64-vector-lanes-oracle.json", "arm64-vector-logical-immediate-oracle.json", "arm64-vector-gp-copy-oracle.json", "arm64-vector-word-arithmetic-oracle.json", "arm64-vector-word-compare-oracle.json", "arm64-vector-modified-immediate-oracle.json" })
        {
            using var document = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "Fixtures", file)));
            rows.AddRange(document.RootElement.GetProperty("cases").EnumerateArray().Select(r => r.Clone()));
        }
        return rows
            .GroupBy(r => r.GetProperty("word").GetUInt32()).ToDictionary(g => g.Key, g => g.ToArray());
    });
    public static IEnumerable<TestCaseData> Variants() => Evidence.Value.SelectMany(g => new[] { 0, 1 }
        .Select(half => new TestCaseData(g.Key, half).SetName("VectorCpu_" + g.Value[0].GetProperty("operation").GetString() + "_half" + half)));

    [TestCaseSource(nameof(Variants))]
    public void CompleteVectorBitsMatchHardwareIncludingOverlapAndClearedUpperHalf(uint word, int half)
    {
        var rows = Evidence.Value[word]; var rd = rows[0].GetProperty("destination").GetInt32();
        var t = _app.SystemTypes; var assembly = _app.Assemblies.First();
        var owner = new InjectedTypeAnalysisContext(assembly, "Independent", "VectorOracle" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemUInt64Type, MethodAttributes.Public | MethodAttributes.Static,
            Enumerable.Repeat<TypeAnalysisContext>(t.SystemUInt64Type, rows[0].GetProperty("inputs").GetArrayLength()).ToArray());
        var helpers = assembly.GetTypeByFullName(IlGenerator.HelpersFullName)
            ?? assembly.InjectType("Cpp2ILInjected", "Cpp2ILHelpers", t.SystemObjectType, TypeAttributes.Public);
        foreach (var (name, arity) in Cpp2IL.Core.Utils.SimdHelperCatalog.Helpers)
            if (helpers.Methods.All(m => m.Name != name))
                helpers.Methods.Add(new InjectedMethodAnalysisContext(helpers, name, t.SystemObjectType, MethodAttributes.Static,
                    Enumerable.Repeat(t.SystemObjectType, arity).ToArray()));
        var bytes = BitConverter.GetBytes(word); method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
        List<Instruction> body = [];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        Assert.That(body.Any(i => i.OpCode == OpCode.NotImplemented), Is.False, native[0].ToString());
        Register R(string name) => new(null, name);
        for (var lane = 0; lane < 2; lane++)
        {
            body.Add(new(-1, OpCode.ExtractIntegerWord, R("WORD" + lane), t.SystemUInt32Type, R($"V{rd}_{(half == 0 ? "L" : "H")}"), new Immediate(lane * 4)));
            body.Add(new(-1, OpCode.Convert, R("WORD" + lane), t.SystemUInt64Type, R("WORD" + lane), t.SystemUInt32Type));
        }
        body.Add(new(-1, OpCode.ShiftLeft, R("OBSERVED"), R("WORD1"), new Immediate(32)) { IntegerShiftWidth = 64 });
        body.Add(new(-1, OpCode.Or, R("OBSERVED"), R("OBSERVED"), R("WORD0")) { IntegerArithmeticWidth = 64 });
        body.Add(new(-1, OpCode.Return, R("OBSERVED")));
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ParameterOperands = Enumerable.Range(0, 6).Select(i => (IOperand)R("V" + i / 2 + (i % 2 == 1 ? "_H" : ""))).ToList();
        if (method.Parameters.Count == 7) method.ParameterOperands.Add(R("X3"));
        method.AnalysisWarnings = []; method.ControlFlowGraph = new(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method);
        for (var pass = 0; pass < 5; pass++)
        {
            LocalVariables.ResolveTypesAndFields(method); IntegerWordExtractionRecovery.Run(method);
            PackedFloatSnapshotRecovery.Run(method); SsaSimplifier.Run(method); DeadCodeEliminator.Run(method);
        }
        Assert.That(method.ControlFlowGraph.Instructions.Where(i => i.OpCode == OpCode.ExtractIntegerWord || i.IsCall), Is.Empty);
        SsaForm.Remove(method); CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        foreach (var row in rows)
        {
            var arguments = row.GetProperty("inputs").EnumerateArray().Select(v => (object)v.GetUInt64()).ToArray();
            var expected = row.GetProperty("result")[half].GetUInt64();
            Assert.That(run.Invoke(null, arguments), Is.EqualTo(expected), $"word={word:X8}; inputs={string.Join(",", arguments.Select(a => ((ulong)a).ToString("X16")))}");
        }
    }
}
