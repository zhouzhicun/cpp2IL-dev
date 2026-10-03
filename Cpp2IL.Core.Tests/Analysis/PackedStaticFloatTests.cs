using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Idioms;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class PackedStaticFloatTests
{
    [TestCase(false, "valid")] [TestCase(true, "valid")]
    [TestCase(false, "gap")] [TestCase(false, "overlap")] [TestCase(false, "integer")] [TestCase(false, "ordered")]
    public void PairBroadcastAndSnapshotUseExactStaticFields(bool read, string evidence)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes; var assembly = app.Assemblies.First();
        var helpers = assembly.GetTypeByFullName(IlGenerator.HelpersFullName)
            ?? assembly.InjectType("Cpp2ILInjected", "Cpp2ILHelpers", t.SystemObjectType, TypeAttributes.Public);
        foreach (var (name, arity) in SimdHelperCatalog.Helpers)
            if (helpers.Methods.All(m => m.Name != name))
                helpers.Methods.Add(new InjectedMethodAnalysisContext(helpers, name, t.SystemObjectType, MethodAttributes.Static,
                    Enumerable.Repeat(t.SystemObjectType, arity).ToArray()));
        var owner = new InjectedTypeAnalysisContext(assembly, "Independent", "Statics" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        for (var i = 0; i < 3; i++) owner.Fields.Add(new MetadataLayoutTestField("Part" + i,
            i == 1 && evidence == "integer" ? t.SystemInt32Type : t.SystemSingleType,
            FieldAttributes.Public | FieldAttributes.Static, owner, i == 1 ? evidence == "gap" ? 12 : evidence == "overlap" ? 0 : 4 : i * 4));
        var method = owner.InjectMethodContext("Run", t.SystemSingleType, MethodAttributes.Public | MethodAttributes.Static);
        var storage = new LocalVariable("storage", new(null, "STORAGE"), new StaticFieldStorageTypeAnalysisContext(owner, assembly));
        var pair = new LocalVariable("pair", new(null, "PAIR")); var high = new LocalVariable("high", new(null, "HIGH"), t.SystemSingleType);
        var access = new MemoryOperand(storage);
        var native = new NativeMemoryAccess(8, 64, false, true, evidence == "ordered");
        var produce = read ? new Instruction(0, OpCode.Move, pair, access) { MemoryAccessSize = 8, NativeMemoryAccess = native }
            : new Instruction(0, OpCode.Call, helpers.Methods.Single(m => m.Name == "SimdDUP1"), pair, new Immediate(BitConverter.SingleToInt32Bits(0.375f))) { NativeSimdOperation = new(2, 32, 0, null) };
        var consume = read ? new Instruction(2, OpCode.Call, helpers.Methods.Single(m => m.Name == "SimdEXTRACTS2"), high, pair, new Immediate(1))
            : new Instruction(2, OpCode.Move, access, pair) { MemoryAccessSize = 8, NativeMemoryAccess = native };
        method.ControlFlowGraph = new([produce,
            read ? new(1, OpCode.Move, new FieldReference(owner.Fields[1], storage, 4), new FloatLiteral(99)) : new(1, OpCode.Nop),
            consume, new(3, OpCode.Return, read ? high : new FloatLiteral(0))]);
        method.ParameterLocals = []; method.Locals = [storage, pair, high]; method.AnalysisWarnings = [];
        Assert.That(PackedFloatSnapshotRecovery.Run(method), Is.EqualTo(evidence == "valid"));
        if (evidence != "valid") return;
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var emitted = new AggregateExecutionHarness(app).Emit(method); var run = emitted.GetMethod("Run")!;
        var fields = emitted.Assembly.GetTypes().SelectMany(x => x.GetFields()).Where(f => f.Name.StartsWith("Part")).OrderBy(f => f.Name).ToArray();
        fields[0].SetValue(null, 11f); fields[1].SetValue(null, 22f); fields[2].SetValue(null, 33f);
        Assert.That(run.Invoke(null, []), Is.EqualTo(read ? 22f : 0f));
        Assert.That(fields[0].GetValue(null), Is.EqualTo(read ? 11f : 0.375f));
        Assert.That(fields[1].GetValue(null), Is.EqualTo(read ? 99f : 0.375f));
        Assert.That(fields[2].GetValue(null), Is.EqualTo(33f));
    }
}
