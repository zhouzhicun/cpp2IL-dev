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

public class NativeIntegerOracleTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static JsonElement Evidence => JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory,
        "Fixtures", "arm64-integer-oracle.json"))).RootElement;
    public static IEnumerable<TestCaseData> Instructions() => Evidence.GetProperty("cases").EnumerateArray()
        .GroupBy(row => row.GetProperty("word").GetUInt32())
        .SelectMany(group => new[] { false, true }.Select(flags => new TestCaseData(group.Key, flags)
            .SetName($"Hardware_{group.First().GetProperty("name").GetString()}_{group.First().GetProperty("width").GetInt32()}_{(flags ? "NZCV" : "Result")}")));

    [TestCaseSource(nameof(Instructions))]
    public void CILMatchesPhysicalArm64Cpu(uint word, bool observeFlags)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "CpuEvidence" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemUInt64Type, MethodAttributes.Public | MethodAttributes.Static,
            t.SystemUInt64Type, t.SystemUInt64Type, t.SystemUInt64Type);
        var bytes = BitConverter.GetBytes(word); method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
        Register R(string name) => new(null, name);
        List<Instruction> body = [];
        foreach (var (flag, bit) in new[] { ("N", 3), ("Z", 2), ("C", 1), ("V", 0) })
        {
            body.Add(new(-1, OpCode.ShiftRightUnsigned, R(flag), R("INFLAGS"), new Immediate(bit)) { IntegerShiftWidth = 64 });
            body.Add(new(-1, OpCode.And, R(flag), R(flag), new Immediate(1)) { IntegerArithmeticWidth = 64 });
        }
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        Assert.That(body.Any(i => i.OpCode == OpCode.NotImplemented), Is.False);
        if (observeFlags)
        {
            body.Add(new(-1, OpCode.Move, R("FLAGS"), new Immediate(0)));
            foreach (var (flag, bit) in new[] { ("N", 3), ("Z", 2), ("C", 1), ("V", 0) })
            {
                body.Add(new(-1, OpCode.ShiftLeft, R("FLAGBIT"), R(flag), new Immediate(bit)) { IntegerShiftWidth = 64 });
                body.Add(new(-1, OpCode.Or, R("FLAGS"), R("FLAGS"), R("FLAGBIT")) { IntegerArithmeticWidth = 64 });
            }
        }
        body.Add(new(-1, OpCode.Return, R(observeFlags ? "FLAGS" : "X0")));
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ParameterOperands = [R("X1"), R("X2"), R("INFLAGS")]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method); LocalVariables.ResolveTypesAndFields(method);
        for (var pass = 0; pass < 4; pass++)
        { FlagConditionRecovery.Run(method); ConstantFolder.Run(method); SsaSimplifier.Run(method); LocalVariables.PropagateTypes(method); }
        DeadCodeEliminator.Run(method); SsaForm.Remove(method); CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        foreach (var row in Evidence.GetProperty("cases").EnumerateArray().Where(row => row.GetProperty("word").GetUInt32() == word))
        {
            var a = row.GetProperty("a").GetUInt64(); var b = row.GetProperty("b").GetUInt64(); var before = row.GetProperty("before").GetUInt64();
            var expected = row.GetProperty(observeFlags ? "after" : "result").GetUInt64();
            Assert.That(run.Invoke(null, [a, b, before]), Is.EqualTo(expected), $"word={word:X8}; a={a:X16}; b={b:X16}; NZCV={before:X}");
        }
    }
}
