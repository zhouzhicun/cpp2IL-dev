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

public class NativeScalarAuditTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static readonly Lazy<Dictionary<uint, JsonElement[]>> Evidence = new(() =>
    {
        var rows = new List<JsonElement>();
        foreach (var file in new[] { "arm64-scalar-audit.json", "arm64-system-crc-oracle.json" })
        {
            using var document = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "Fixtures", file)));
            rows.AddRange(document.RootElement.GetProperty("cases").EnumerateArray().Select(r => r.Clone()));
        }
        return rows
            .GroupBy(r => r.GetProperty("word").GetUInt32()).ToDictionary(g => g.Key, g => g.ToArray());
    });
    public static IEnumerable<TestCaseData> Variants() => Evidence.Value.SelectMany(g => new[] { false, true }
        .Select(flags => new TestCaseData(g.Key, flags).SetName("ScalarAudit_" + g.Value[0].GetProperty("operation").GetString() + (flags ? "_NZCV" : "_Result"))));

    [TestCaseSource(nameof(Variants))]
    public void ExistingScalarPathMatchesIndependentHardware(uint word, bool observeFlags)
    {
        var rows = Evidence.Value[word]; var rd = rows[0].GetProperty("destination").GetInt32();
        var t = _app.SystemTypes;
        var assembly = _app.Assemblies.First();
        var helpers = assembly.GetTypeByFullName(IlGenerator.HelpersFullName)
            ?? assembly.InjectType("Cpp2ILInjected", "Cpp2ILHelpers", t.SystemObjectType, TypeAttributes.Public);
        foreach (var name in new[] { "MulHigh", "MulHighUnsigned" })
            if (helpers.Methods.All(m => m.Name != name))
                helpers.Methods.Add(new InjectedMethodAnalysisContext(helpers, name, name == "MulHigh" ? t.SystemInt64Type : t.SystemUInt64Type,
                    MethodAttributes.Static, [t.SystemUInt64Type, t.SystemUInt64Type]));
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "ScalarAudit" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemUInt64Type, MethodAttributes.Public | MethodAttributes.Static,
            Enumerable.Repeat<TypeAnalysisContext>(t.SystemUInt64Type, 5).ToArray());
        var bytes = BitConverter.GetBytes(word); method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
        Register R(string name) => new(null, name);
        List<Instruction> body = [];
        foreach (var (flag, bit) in new[] { ("N", 3), ("Z", 2), ("C", 1), ("V", 0) })
        {
            body.Add(new(-1, OpCode.ShiftRightUnsigned, R(flag), R("INFLAGS"), new Immediate(bit)) { IntegerShiftWidth = 64 });
            body.Add(new(-1, OpCode.And, R(flag), R(flag), new Immediate(1)) { IntegerArithmeticWidth = 64 });
        }
        var first = body.Count;
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        Assert.That(body.Any(i => i.OpCode == OpCode.NotImplemented), Is.False, native[0].ToString());
        foreach (var branch in body.Skip(first).Where(i => i.OpCode is OpCode.Jump or OpCode.ConditionalJump).ToArray())
            if (branch.Operands[0] is Immediate target)
                branch.SetOperand(0, body.Skip(first).First(i => i.Address == target.UnsignedValue));
        if (observeFlags)
        {
            body.Add(new(-1, OpCode.Move, R("FLAGS"), new Immediate(0)));
            foreach (var (flag, bit) in new[] { ("N", 3), ("Z", 2), ("C", 1), ("V", 0) })
            {
                body.Add(new(-1, OpCode.ShiftLeft, R("FLAGBIT"), R(flag), new Immediate(bit)) { IntegerShiftWidth = 64 });
                body.Add(new(-1, OpCode.Or, R("FLAGS"), R("FLAGS"), R("FLAGBIT")) { IntegerArithmeticWidth = 64 });
            }
        }
        body.Add(new(-1, OpCode.Return, R(observeFlags ? "FLAGS" : "X" + rd)));
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ParameterOperands = [R("X0"), R("X1"), R("X2"), R("X3"), R("INFLAGS")];
        method.AnalysisWarnings = []; method.ControlFlowGraph = new(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method); LocalVariables.ResolveTypesAndFields(method);
        for (var pass = 0; pass < 4; pass++)
        { FlagConditionRecovery.Run(method); ConstantFolder.Run(method); SsaSimplifier.Run(method); LocalVariables.PropagateTypes(method); }
        DeadCodeEliminator.Run(method); SsaForm.Remove(method); CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        foreach (var row in rows)
        {
            var arguments = row.GetProperty("inputs").EnumerateArray().Select(v => (object)v.GetUInt64()).ToArray();
            Assert.That(run.Invoke(null, arguments), Is.EqualTo(row.GetProperty("result")[observeFlags ? 1 : 0].GetUInt64()),
                $"word={word:X8}; inputs={string.Join(",", arguments.Select(a => ((ulong)a).ToString("X16")))}");
        }
    }
}
