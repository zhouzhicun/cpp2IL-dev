using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class PackedStaticIntegerFloatTests
{
    [TestCase(false, "valid")] [TestCase(true, "valid")]
    [TestCase(false, "valid", true)]
    [TestCase(false, "gap")] [TestCase(false, "overlap")]
    [TestCase(false, "floating_field")] [TestCase(false, "ordered")]
    [TestCase(false, "thread_static")]
    public void ExactStaticIntegerPairFeedsFloatArithmeticAndRetainsSnapshot(bool literalLocal, string evidence, bool gpUse = false)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes; var assembly = app.Assemblies.First();
        var owner = new InjectedTypeAnalysisContext(assembly, "Independent", "StaticIntegerFloat" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        owner.Fields.Add(new MetadataLayoutTestField("Low", t.SystemInt32Type, FieldAttributes.Public | FieldAttributes.Static, owner, 8));
        owner.Fields.Add(new MetadataLayoutTestField("High", evidence == "floating_field" ? t.SystemSingleType : t.SystemInt32Type,
            FieldAttributes.Public | FieldAttributes.Static, owner, evidence == "gap" ? 16 : evidence == "overlap" ? 8 : 12));
        var helper = new InjectedTypeAnalysisContext(assembly, "Cpp2ILInjected", "Cpp2ILHelpers", t.SystemObjectType, TypeAttributes.Public);
        var pairHelper = helper.InjectMethodContext("SimdPAIR2", t.SystemObjectType, MethodAttributes.Static, t.SystemObjectType, t.SystemObjectType);
        var multiplyHelper = helper.InjectMethodContext("SimdFMUL2", t.SystemObjectType, MethodAttributes.Static, t.SystemObjectType, t.SystemObjectType);
        var extractHelper = helper.InjectMethodContext("SimdEXTRACTS2", t.SystemObjectType, MethodAttributes.Static, t.SystemObjectType, t.SystemInt32Type);
        var method = owner.InjectMethodContext("Run", t.SystemSingleType, MethodAttributes.Public | MethodAttributes.Static);
        LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new(null, name), type);
        var storage = Local("storage", evidence == "thread_static" ? new ThreadStaticFieldStorageTypeAnalysisContext(owner) : new StaticFieldStorageTypeAnalysisContext(owner, assembly));
        var packed = Local("packed"); var low = Local("low", t.SystemInt32Type); var high = Local("high", t.SystemInt32Type);
        var lowFloat = Local("lowFloat", t.SystemSingleType); var highFloat = Local("highFloat", t.SystemSingleType);
        var pair = Local("pair"); var squared = Local("squared"); var multiplied = Local("multiplied");
        var selected = Local("selected", t.SystemSingleType); var result = Local("result", t.SystemSingleType);
        var constant = Local("constant", t.SystemDoubleType);
        var bits = (long)((ulong)(uint)BitConverter.SingleToInt32Bits(50f) << 32 | (uint)BitConverter.SingleToInt32Bits(2f));
        var literal = new DoubleLiteral(BitConverter.Int64BitsToDouble(bits));
        var load = new Instruction(0, OpCode.Move, packed, new MemoryOperand(storage, addend: 8))
            { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, evidence == "ordered") };
        method.ControlFlowGraph = new([load,
            new(1, OpCode.Move, new FieldReference(owner.Fields[1], storage, 12), new Immediate(999)),
            new(2, OpCode.ExtractIntegerWord, low, t.SystemInt32Type, packed, new Immediate(0)),
            new(3, OpCode.ExtractIntegerWord, high, t.SystemInt32Type, packed, new Immediate(4)),
            new(4, OpCode.Convert, lowFloat, t.SystemSingleType, low, t.SystemInt32Type),
            new(5, OpCode.Convert, highFloat, t.SystemSingleType, high, t.SystemInt32Type),
            new(6, OpCode.Call, pairHelper, pair, lowFloat, highFloat) { NativeSimdOperation = new(2, 32, 0, 0) },
            new(7, OpCode.Call, multiplyHelper, squared, pair, pair) { NativeSimdOperation = new(2, 32, null, null) },
            literalLocal ? new(8, OpCode.Move, constant, literal) : new(8, OpCode.Nop),
            new(9, OpCode.Call, multiplyHelper, multiplied, squared, literalLocal ? constant : literal) { NativeSimdOperation = new(2, 32, null, null) },
            new(10, OpCode.Call, extractHelper, selected, multiplied, new Immediate(1)),
            new(11, OpCode.Add, result, multiplied, selected) { FloatingArithmeticWidth = 32 }, new(12, OpCode.Return, result)]);
        method.ParameterLocals = []; method.Locals = [storage, packed, low, high, lowFloat, highFloat, pair, squared, multiplied, selected, result, constant]; method.AnalysisWarnings = [];
        if (gpUse)
        {
            // The same D snapshot can also be observed as W bits by FMOV/ADD LSL.
            // Seeing that integer shift must not block capture of its high vector lane.
            var copied = Local("wordAlias", t.SystemUInt64Type);
            var shifted = Local("shifted", t.SystemUInt32Type);
            method.Locals.AddRange([copied, shifted]);
            var block = method.ControlFlowGraph.FindBlockByInstruction(load)!;
            block.Instructions.InsertRange(1, [new(-1, OpCode.Move, copied, packed),
                new(-1, OpCode.ShiftLeft, shifted, copied, new Immediate(2)) { IntegerShiftWidth = 32 }]);
        }
        var valid = evidence is "valid" or "floating_field";
        Assert.That(PackedIntegralLoadRecovery.Run(method), Is.EqualTo(valid));
        if (!valid) return;
        Assert.That(IntegerWordExtractionRecovery.Run(method), Is.True);
        Assert.That(PackedFloatSnapshotRecovery.Run(method), Is.True);
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        Assert.That(method.ControlFlowGraph.Instructions.Any(i => i.NativeSimdOperation != null || i.OpCode == OpCode.ExtractIntegerWord), Is.False);
        var emitted = new AggregateExecutionHarness(app).Emit(method); var run = emitted.GetMethod("Run")!;
        var fields = emitted.Assembly.GetTypes().Single(type => type.GetField("Low", BindingFlags.Public | BindingFlags.Static) != null)
            .GetFields(BindingFlags.Public | BindingFlags.Static);
        foreach (var a in new[] { 0, 1, -1, 27, 12345, int.MinValue, int.MaxValue })
        foreach (var b in new[] { 0, 1, -1, 17, 16777217, int.MinValue, int.MaxValue })
        {
            fields.Single(f => f.Name == "Low").SetValue(null, a);
            fields.Single(f => f.Name == "High").SetValue(null, evidence == "floating_field" ? (object)BitConverter.Int32BitsToSingle(b) : b);
            var expected = (float)a * (float)a * 2f + (float)b * (float)b * 50f;
            Assert.That(run.Invoke(null, []), Is.EqualTo(expected), $"{a}, {b}");
            Assert.That(fields.Single(f => f.Name == "High").GetValue(null),
                Is.EqualTo(evidence == "floating_field" ? (object)BitConverter.Int32BitsToSingle(999) : 999));
        }
    }
}
