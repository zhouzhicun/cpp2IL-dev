using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class PackedStructWordResultTests
{
    [TestCase("load")] [TestCase("copy")] [TestCase("unproved")] [TestCase("ordered")]
    [TestCase("convert_unsigned")] [TestCase("convert_signed")]
    public void SignedWordCopiedIntoPackedValueKeepsNativeZeroExtension(string proof)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "WordEdge" + Guid.NewGuid().ToString("N"), t.SystemValueTypeType,
            TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("Low", t.SystemInt32Type, FieldAttributes.Public);
        owner.InjectFieldContext("High", t.SystemInt32Type, FieldAttributes.Public);
        var record = new GenericInstanceTypeAnalysisContext(owner, []);
        var method = owner.InjectMethodContext("Run", record, MethodAttributes.Public | MethodAttributes.Static, record);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new(null, "P"), record) { ParameterIndex = 0 };
        var word = new LocalVariable("word", new(null, "W"), proof == "convert_unsigned" ? t.SystemUInt32Type : t.SystemInt32Type);
        var result = new LocalVariable("packedResult", new(null, "R"), record);
        var low = GenericInstanceFieldLayout.Layout(record, 8).Single(f => f.Field.Name == "Low");
        var read = new Instruction(0, OpCode.Move, word, new FieldReference(low.Field, input, 0));
        if (proof is "convert_unsigned" or "convert_signed")
        {
            read.OpCode = OpCode.Convert;
            read.SetOperands([word, word.Type!, new FieldReference(low.Field, input, 0), t.SystemInt32Type]);
        }
        if (proof is "load" or "ordered")
        { read.MemoryAccessSize = 4; read.NativeMemoryAccess = new(4, 32, false, false, proof == "ordered"); }
        var copy = new Instruction(1, OpCode.Move, result, word) { IntegerMoveWidth = proof == "copy" ? 32 : 0 };
        method.ControlFlowGraph = new([read, copy, new(2, OpCode.Return, result)]);
        method.ParameterLocals = [input]; method.Locals = [input, word, result]; method.AnalysisWarnings = [];
        if (proof == "load")
            Assert.That(CopyProvenanceBarriers.Collect(method.ControlFlowGraph), Does.Contain(read), "Do not inline away the W-load proof at a packed edge.");
        var expected = proof is "load" or "copy" or "convert_unsigned";
        Assert.That(PackedStructResultRecovery.Run(method), Is.EqualTo(expected));
        if (!expected) return;
        Assert.That(PackedStructResultRecovery.Run(method), Is.False);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        foreach (var lowValue in new[] { 0, -1, int.MinValue, int.MaxValue })
        {
            var value = Activator.CreateInstance(run.ReturnType)!;
            value.GetType().GetField("Low")!.SetValue(value, lowValue);
            value.GetType().GetField("High")!.SetValue(value, -123);
            var actual = run.Invoke(null, [value])!;
            Assert.That(actual.GetType().GetField("Low")!.GetValue(actual), Is.EqualTo(lowValue));
            Assert.That(actual.GetType().GetField("High")!.GetValue(actual), Is.EqualTo(0));
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void WordFieldLoadIntoPackedJoinZeroesTheHighComponent(bool ordered)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "PackedRead" + Guid.NewGuid().ToString("N"), t.SystemValueTypeType,
            TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("Low", t.SystemInt32Type, FieldAttributes.Public); owner.InjectFieldContext("High", t.SystemInt32Type, FieldAttributes.Public);
        var record = new GenericInstanceTypeAnalysisContext(owner, []);
        var method = owner.InjectMethodContext("Run", record, MethodAttributes.Public | MethodAttributes.Static, record);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new(null, "P"), record) { ParameterIndex = 0 };
        var result = new LocalVariable("packedResult", new(null, "R"), record);
        var field = GenericInstanceFieldLayout.Layout(record, 8).Single(f => f.Field.Name == "Low");
        var read = new Instruction(0, OpCode.Move, result, new FieldReference(field.Field, input, 0))
        { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, ordered) };
        method.ControlFlowGraph = new([read, new(1, OpCode.Return, result)]);
        method.ParameterLocals = [input]; method.Locals = [input, result]; method.AnalysisWarnings = [];
        Assert.That(NativeIntegerLoadRecovery.Run(method), Is.EqualTo(!ordered));
        if (ordered) return;
        Assert.That(NativeIntegerLoadRecovery.Run(method), Is.False);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        foreach (var low in new[] { 0, -1, int.MinValue, int.MaxValue })
        {
            var value = Activator.CreateInstance(run.ReturnType)!;
            value.GetType().GetField("Low")!.SetValue(value, low); value.GetType().GetField("High")!.SetValue(value, -123);
            var actual = run.Invoke(null, [value])!;
            Assert.That(actual.GetType().GetField("Low")!.GetValue(actual), Is.EqualTo(low));
            Assert.That(actual.GetType().GetField("High")!.GetValue(actual), Is.EqualTo(0));
        }
    }

    [TestCase("move", true)] [TestCase("add", true)] [TestCase("subtract", true)] [TestCase("shift", true)]
    [TestCase("move", false)] [TestCase("add", false)]
    public void ProvenWordResultsHaveZeroUpperHalfInAnAggregateView(string operation, bool nativeWidth)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "WordResult" + Guid.NewGuid().ToString("N"), t.SystemValueTypeType,
            TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("Low", t.SystemUInt32Type, FieldAttributes.Public);
        owner.InjectFieldContext("High", t.SystemUInt32Type, FieldAttributes.Public);
        var record = new GenericInstanceTypeAnalysisContext(owner, []);
        var method = owner.InjectMethodContext("Run", record, MethodAttributes.Public | MethodAttributes.Static, t.SystemUInt32Type);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new(null, "P0"), t.SystemUInt32Type) { ParameterIndex = 0 };
        var word = new LocalVariable("word", new(null, "WORD"), t.SystemUInt32Type);
        var result = new LocalVariable("result", new(null, "RESULT"), record);
        var producer = new Instruction(0, OpCode.Move, word, input) { IntegerMoveWidth = nativeWidth ? 32 : 0 };
        var calculation = operation == "move" ? new Instruction(1, OpCode.Move, result, word)
            : new(1, operation == "add" ? OpCode.Add : operation == "subtract" ? OpCode.Subtract : OpCode.ShiftLeft, result, input, new Immediate(1))
                { IntegerArithmeticWidth = nativeWidth ? 32 : 0, IntegerShiftWidth = nativeWidth ? 32 : 0 };
        method.ParameterLocals = [input]; method.Locals = [input, word, result]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([producer, calculation, new(2, OpCode.Return, result)]);
        Assert.That(PackedStructResultRecovery.Run(method), Is.EqualTo(nativeWidth));
        if (!nativeWidth) return;
        Assert.That(PackedStructResultRecovery.Run(method), Is.False);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        foreach (var value in new[] { 0U, 1U, uint.MaxValue, 0x80000000U, 0x7FFFFFFFU })
        {
            var returned = run.Invoke(null, [value])!;
            var expected = operation switch { "add" => unchecked(value + 1), "subtract" => unchecked(value - 1), "shift" => value << 1, _ => value };
            Assert.That(returned.GetType().GetField("Low")!.GetValue(returned), Is.EqualTo(expected));
            Assert.That(returned.GetType().GetField("High")!.GetValue(returned), Is.EqualTo(0U));
        }
    }
}
