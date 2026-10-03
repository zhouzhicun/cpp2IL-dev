using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class PackedFloatBitSelectBridgeTests
{
    [TestCase(0, 0)] [TestCase(0, 1)] [TestCase(1, 0)] [TestCase(1, 1)]
    public void InsertIntoZeroPairRetainsTheOtherWord(int targetLane, int observedLane)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes; var assembly = app.Assemblies.First();
        var shape = new InjectedTypeAnalysisContext(assembly, "Independent", "InsertPair" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        shape.InjectFieldContext("x", t.SystemSingleType, FieldAttributes.Public);
        shape.InjectFieldContext("y", t.SystemSingleType, FieldAttributes.Public);
        var pair = new GenericInstanceTypeAnalysisContext(shape, []); var array = new SzArrayTypeAnalysisContext(pair);
        var method = shape.InjectMethodContext("Run", t.SystemUInt32Type, MethodAttributes.Public | MethodAttributes.Static, array);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new(null, "INPUT"), array);
        var packed = new LocalVariable("packed", new(null, "V1"));
        var inserted = new LocalVariable("inserted", new(null, "V0"));
        var result = new LocalVariable("result", new(null, "RESULT"), t.SystemUInt32Type);
        var helpers = new InjectedTypeAnalysisContext(assembly, "Cpp2ILInjected", "Cpp2ILHelpers", t.SystemObjectType, TypeAttributes.Public);
        var ins = helpers.InjectMethodContext("SimdINSERTS4", t.SystemObjectType, MethodAttributes.Static,
            t.SystemObjectType, t.SystemObjectType, t.SystemInt32Type, t.SystemInt32Type);
        method.ControlFlowGraph = new([
            new(0, OpCode.Move, packed, new ArrayAccess(input, new Immediate(0)))
                { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, false) },
            new(1, OpCode.Call, ins, inserted, new Immediate(0), packed, new Immediate(targetLane), new Immediate(1))
                { NativeSimdOperation = new(2, 32, null, null) },
            new(2, OpCode.ExtractIntegerWord, result, t.SystemUInt32Type, inserted, new Immediate(observedLane * 4)),
            new(3, OpCode.Return, result)]);
        method.Locals = [input, packed, inserted, result]; method.ParameterLocals = [input]; method.AnalysisWarnings = [];
        Assert.That(PackedFloatSnapshotRecovery.Run(method), Is.True);
        Assert.That(method.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.ExtractIntegerWord || i.OpCode == OpCode.Call), Is.False);
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        uint[] patterns = [0, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC12345, 0xC0240000];
        foreach (var bits in patterns)
        {
            var index = 0; var value = AggregateExecutionHarness.Make(element, [23f, BitConverter.Int32BitsToSingle(unchecked((int)bits))], ref index);
            var values = Array.CreateInstance(element, 1); values.SetValue(value, 0);
            Assert.That(run.Invoke(null, [values]), Is.EqualTo(observedLane == targetLane ? bits : 0U));
        }
    }

    [TestCase(0, false)] [TestCase(1, false)] [TestCase(0, true)] [TestCase(1, true)]
    public void FloatMaskFloatRegionPreservesBothLanesAndOriginalReadTime(int lane, bool mutate)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes; var assembly = app.Assemblies.First();
        var shape = new InjectedTypeAnalysisContext(assembly, "Independent", "MaskPair" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        shape.InjectFieldContext("x", t.SystemSingleType, FieldAttributes.Public);
        shape.InjectFieldContext("y", t.SystemSingleType, FieldAttributes.Public);
        var pair = new GenericInstanceTypeAnalysisContext(shape, []); var array = new SzArrayTypeAnalysisContext(pair);
        var method = shape.InjectMethodContext("Run", t.SystemUInt32Type, MethodAttributes.Public | MethodAttributes.Static, array);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new(null, "INPUT"), array);
        var packed = new LocalVariable("packed", new(null, "V1"));
        var low = new LocalVariable("low", new(null, "LOW"), t.SystemUInt32Type);
        var high = new LocalVariable("high", new(null, "HIGH"), t.SystemUInt32Type);
        var wideLow = new LocalVariable("wideLow", new(null, "WL"), t.SystemUInt64Type);
        var wideHigh = new LocalVariable("wideHigh", new(null, "WH"), t.SystemUInt64Type);
        var shifted = new LocalVariable("shifted", new(null, "SHIFT"), t.SystemUInt64Type);
        var joined = new LocalVariable("joined", new(null, "JOIN"), t.SystemUInt64Type);
        var masked = new LocalVariable("masked", new(null, "MASK"), t.SystemUInt64Type);
        var resultPair = new LocalVariable("resultPair", new(null, "V2"));
        var result = new LocalVariable("result", new(null, "RESULT"), t.SystemUInt32Type);
        var holder = new LocalVariable("holder", new(null, "HOLDER"), new ByRefTypeAnalysisContext(pair));
        var helpers = new InjectedTypeAnalysisContext(assembly, "Cpp2ILInjected", "Cpp2ILHelpers", t.SystemObjectType, TypeAttributes.Public);
        var add = helpers.InjectMethodContext("SimdFADD2", t.SystemObjectType, MethodAttributes.Static, t.SystemObjectType, t.SystemObjectType);
        var rawDefinition = new Instruction(-1, OpCode.Xor, masked, joined, new Immediate(unchecked((long)0x8000000080000000))) { IntegerArithmeticWidth = 64 };
        var saved = shape.InjectFieldContext("Saved", t.SystemUInt64Type, FieldAttributes.Public | FieldAttributes.Static);
        var rawReader = new Instruction(-1, OpCode.Move, new FieldReference(saved, input, 0), masked);
        List<Instruction> body = [new(-1, OpCode.Move, packed, new ArrayAccess(input, new Immediate(0)))
                { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, false) },
            new(-1, OpCode.Move, holder, new AddressOf(new ArrayAccess(input, new Immediate(0))))];
        if (mutate)
        {
            var fields = GenericInstanceFieldLayout.Layout(pair, 8).ToArray();
            body.Add(new(-1, OpCode.Move, new FieldReference(fields[0].Field, holder, 0), new FloatLiteral(1234)));
            body.Add(new(-1, OpCode.Move, new FieldReference(fields[1].Field, holder, 4), new FloatLiteral(-5678)));
        }
        body.AddRange([new(-1, OpCode.ExtractIntegerWord, low, t.SystemUInt32Type, packed, new Immediate(0)),
            new(-1, OpCode.ExtractIntegerWord, high, t.SystemUInt32Type, packed, new Immediate(4)),
            new(-1, OpCode.Convert, wideLow, t.SystemUInt64Type, low), new(-1, OpCode.Convert, wideHigh, t.SystemUInt64Type, high),
            new(-1, OpCode.ShiftLeft, shifted, wideHigh, new Immediate(32)) { IntegerShiftWidth = 64 },
            new(-1, OpCode.Or, joined, wideLow, shifted) { IntegerArithmeticWidth = 64 }, rawDefinition, rawReader,
            new(-1, OpCode.Call, add, resultPair, masked, new Immediate(0)) { NativeSimdOperation = new(2, 32, null, null) },
            new(-1, OpCode.ExtractIntegerWord, result, t.SystemUInt32Type, resultPair, new Immediate(lane * 4)), new(-1, OpCode.Return, result)]);
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ControlFlowGraph = new(body); method.Locals = body.SelectMany(i => i.Operands).OfType<LocalVariable>().Concat([input]).Distinct().ToList();
        method.ParameterLocals = [input]; method.AnalysisWarnings = [];
        Assert.That(PackedFloatSnapshotRecovery.Run(method), Is.True);
        Assert.That(rawDefinition.OpCode, Is.EqualTo(OpCode.Xor));
        Assert.That(rawReader.Operands[1], Is.SameAs(masked));
        Assert.That(method.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.ExtractIntegerWord), Is.False);
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        for (var trial = 0; trial < 256; trial++)
        {
            float a = trial * 0.25f - 31.75f, b = 900.25f - trial * 1.5f;
            var index = 0; var value = AggregateExecutionHarness.Make(element, [a, b], ref index);
            var values = Array.CreateInstance(element, 1); values.SetValue(value, 0);
            var expected = -(lane == 0 ? a : b) + 0f;
            Assert.That(run.Invoke(null, [values]), Is.EqualTo(unchecked((uint)BitConverter.SingleToInt32Bits(expected))));
            if (mutate)
            {
                Assert.That(element.GetField("x")!.GetValue(values.GetValue(0)), Is.EqualTo(1234f));
                Assert.That(element.GetField("y")!.GetValue(values.GetValue(0)), Is.EqualTo(-5678f));
            }
        }
    }
}
