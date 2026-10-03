using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class PackedIntegralLoadRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase(16, false)] [TestCase(24, false)] [TestCase(16, true)] [TestCase(24, true)]
    public void ObjectPairUsesMetadataFieldSpanInsteadOfPointerSize(int offset, bool gap)
    {
        var t = _app.SystemTypes; var assembly = _app.Assemblies.First();
        var type = new InjectedTypeAnalysisContext(assembly, "Independent", "ObjectWords" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        for (var i = 0; i < 4; i++)
            type.Fields.Add(new MetadataLayoutTestField("Part" + i, t.SystemInt32Type, FieldAttributes.Public, type,
                16 + i * 4 + (gap && 16 + i * 4 == offset + 4 ? 4 : 0)));
        var method = type.InjectMethodContext("Run", t.SystemUInt64Type, MethodAttributes.Public | MethodAttributes.Static, type);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new(null, "X0"), type) { ParameterIndex = 0 };
        var pair = new LocalVariable("pair", new(null, "V0"));
        var load = new Instruction(0, OpCode.Move, pair, new MemoryOperand(input, addend: offset))
            { MemoryAccessSize = 8, NativeMemoryLane = new(16, offset - 16, 8, false) };
        method.ControlFlowGraph = new([load,
            new(1, OpCode.Move, new FieldReference(type.Fields[(offset - 16) / 4 + 1], input, offset + 4), new Immediate(99)),
            new(2, OpCode.Return, pair)]);
        method.ParameterLocals = [input]; method.Locals = [input, pair]; method.AnalysisWarnings = [];
        Assert.That(PackedIntegralLoadRecovery.Run(method), Is.EqualTo(!gap));
        if (gap) return;
        var emitted = new AggregateExecutionHarness(_app).Emit(method); var run = emitted.GetMethod("Run")!;
        var value = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(run.GetParameters()[0].ParameterType);
        for (var i = 0; i < 4; i++) value.GetType().GetField("Part" + i)!.SetValue(value, -100 - i);
        var at = (offset - 16) / 4;
        var expected = (ulong)unchecked((uint)(-100 - at)) | (ulong)unchecked((uint)(-101 - at)) << 32;
        Assert.That(run.Invoke(null, [value]), Is.EqualTo(expected));
        Assert.That(value.GetType().GetField("Part" + (at + 1))!.GetValue(value), Is.EqualTo(99));
    }

    private GenericInstanceTypeAnalysisContext Shape(string name, params TypeAnalysisContext[] fields)
    {
        var type = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", name,
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var n = 0; n < fields.Length; n++) type.InjectFieldContext("Part" + n, fields[n], FieldAttributes.Public);
        return new(type, []);
    }

    [TestCase(false, 0, false)] [TestCase(false, 8, false)] [TestCase(true, 0, false)] [TestCase(true, 8, false)]
    [TestCase(false, 0, true)] [TestCase(true, 8, true)]
    [TestCase(false, 0, false, true)] [TestCase(true, 8, false, true)]
    public void NativeEightByteReadKeepsBothWordsAndSnapshotsBeforeMutation(bool nested, int offset, bool simdSlice, bool floatingRegister = false)
    {
        var t = _app.SystemTypes;
        var inner = Shape("Words", t.SystemInt32Type, t.SystemInt32Type, t.SystemInt32Type, t.SystemInt32Type);
        var type = nested ? Shape("Container", inner, t.SystemUInt32Type)
            : Shape("Flat", t.SystemInt32Type, t.SystemInt32Type, t.SystemInt32Type, t.SystemInt32Type, t.SystemUInt32Type);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "LoadOwner", t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemUInt64Type, MethodAttributes.Public | MethodAttributes.Static, type, type);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "ARG0"), type) { ParameterIndex = 0 };
        var replacement = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "ARG1"), type) { ParameterIndex = 1 };
        var slot = new LocalVariable("snapshot", new Register(null, "stack_-40_v1"), type);
        var result = new LocalVariable("bits", new Register(null, "X21"), type); // old inference incorrectly assigned the full type
        var load = new Instruction(1, OpCode.Move, result, offset == 0 ? slot : new MemoryOperand(slot, addend: offset))
            { Address = 0x2000, MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, floatingRegister, false) };
        if (simdSlice) { load.NativeMemoryAccess = null; load.NativeMemoryLane = new(16, offset, 8, false); }
        method.ParameterLocals = [input, replacement]; method.Locals = [input, replacement, slot, result]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([new(0, OpCode.Move, slot, input), load, new(2, OpCode.Move, slot, replacement), new(3, OpCode.Return, result)]);
        if (floatingRegister)
        {
            var low = new LocalVariable("low", new Register(null, "LOW"), t.SystemUInt32Type);
            var high = new LocalVariable("high", new Register(null, "HIGH"), t.SystemUInt32Type);
            var lo64 = new LocalVariable("lo64", new Register(null, "LO64"), t.SystemUInt64Type);
            var hi64 = new LocalVariable("hi64", new Register(null, "HI64"), t.SystemUInt64Type);
            var shifted = new LocalVariable("shifted", new Register(null, "SHIFTED"), t.SystemUInt64Type);
            var packed = new LocalVariable("packed", new Register(null, "PACKED"), t.SystemUInt64Type);
            method.Locals.AddRange([low, high, lo64, hi64, shifted, packed]);
            method.ControlFlowGraph = new([new(0, OpCode.Move, slot, input), load, new(2, OpCode.Move, slot, replacement),
                new(3, OpCode.ExtractIntegerWord, low, t.SystemUInt32Type, result, new Immediate(0)),
                new(4, OpCode.ExtractIntegerWord, high, t.SystemUInt32Type, result, new Immediate(4)),
                new(5, OpCode.Convert, lo64, t.SystemUInt64Type, low, t.SystemUInt32Type),
                new(6, OpCode.Convert, hi64, t.SystemUInt64Type, high, t.SystemUInt32Type),
                new(7, OpCode.ShiftLeft, shifted, hi64, new Immediate(32)) { IntegerShiftWidth = 64 },
                new(8, OpCode.Or, packed, shifted, lo64) { IntegerArithmeticWidth = 64 }, new(9, OpCode.Return, packed)]);
        }
        Assert.That(PackedIntegralLoadRecovery.Run(method), Is.True);
        Assert.That(PackedIntegralLoadRecovery.Run(method), Is.False);
        Assert.That(method.ControlFlowGraph.Instructions.Contains(load), Is.True);
        Assert.That(load.Address, Is.EqualTo(0x2000));
        Assert.That(load.NativeMemoryAccess?.ByteCount ?? load.NativeMemoryLane!.ByteCount, Is.EqualTo(8));
        if (floatingRegister) Assert.That(IntegerWordExtractionRecovery.Run(method), Is.True);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var random = new Random(823);
        for (var trial = 0; trial < 500; trial++)
        {
            var words = Enumerable.Range(0, 4).Select(_ => (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1)).ToArray();
            var at = 0; var value = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType, [words[0], words[1], words[2], words[3], 0u], ref at);
            at = 0; var changed = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType, [8, 9, 10, 11, 12u], ref at);
            var expected = (ulong)(uint)words[offset / 4] | (ulong)(uint)words[offset / 4 + 1] << 32;
            Assert.That(run.Invoke(null, [value, changed]), Is.EqualTo(expected));
        }
    }

    [TestCase("ordered")] [TestCase("unknown")] [TestCase("wrong_register_width")]
    [TestCase("padding")] [TestCase("partial_field")] [TestCase("overrun")]
    [TestCase("aggregate_consumer")] [TestCase("ordered_slice")] [TestCase("invalid_slice")]
    public void UnprovedSpansStayUnmodified(string mutation)
    {
        var t = _app.SystemTypes;
        var type = mutation == "padding" ? Shape("Padded", t.SystemByteType, t.SystemInt64Type)
            : Shape("Words", t.SystemInt32Type, mutation == "floating" ? t.SystemSingleType : t.SystemInt32Type, t.SystemInt64Type);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Negative", t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemUInt64Type, MethodAttributes.Static, type);
        var source = new LocalVariable("source", new Register(null, "ARG0"), type);
        var result = new LocalVariable("result", new Register(null, "X0"));
        var load = new Instruction(0, OpCode.Move, result, new MemoryOperand(source, addend: mutation == "overrun" ? 12 : mutation == "partial_field" ? 1 : 0))
            { MemoryAccessSize = 8, NativeMemoryAccess = new(8, mutation == "wrong_register_width" ? 32 : 64, false, false, mutation == "ordered") };
        if (mutation == "unknown") load.NativeMemoryAccess = null;
        if (mutation is "aggregate_consumer" or "ordered_slice" or "invalid_slice")
        {
            load.NativeMemoryAccess = null;
            load.NativeMemoryLane = new(16, mutation == "invalid_slice" ? 12 : 0, 8, mutation == "ordered_slice");
        }
        if (mutation == "aggregate_consumer") method.ReturnType = type;
        method.ControlFlowGraph = new([load, new(1, OpCode.Return, result)]); method.Locals = [source, result];
        var before = load.ToString();
        Assert.That(PackedIntegralLoadRecovery.Run(method), Is.False);
        Assert.That(load.ToString(), Is.EqualTo(before));
        Assert.That(method.Locals.Count, Is.EqualTo(2));
    }

    [TestCase(false, 0)] [TestCase(false, 8)] [TestCase(false, 16)]
    [TestCase(true, 0)] [TestCase(true, 8)] [TestCase(true, 16)]
    public void NestedFloatWordsPreserveEveryBitAcrossFieldBoundariesAndMutation(bool referenceOwner, int offset)
    {
        var t = _app.SystemTypes;
        var triplet = Shape("FloatTriple" + Guid.NewGuid().ToString("N"), t.SystemSingleType, t.SystemSingleType, t.SystemSingleType);
        var pair = Shape("TriplePair" + Guid.NewGuid().ToString("N"), triplet, triplet);
        TypeAnalysisContext type = pair;
        if (referenceOwner)
        {
            var obj = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "FloatObject" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
            obj.Fields.Add(new MetadataLayoutTestField("Data", pair, FieldAttributes.Public, obj, 16));
            type = obj;
        }
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "FloatLoadOwner" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemUInt64Type, MethodAttributes.Public | MethodAttributes.Static, type, pair);
        var input = new LocalVariable("input", new(null, "X0"), type) { ParameterIndex = 0 };
        var replacement = new LocalVariable("replacement", new(null, "X1"), pair) { ParameterIndex = 1 };
        var bits = new LocalVariable("bits", new(null, "V0"));
        var spill = new LocalVariable("spill", new(null, "stack_-40_v1"), t.SystemUInt64Type);
        var load = new Instruction(0, OpCode.Move, bits, new MemoryOperand(input, addend: offset + (referenceOwner ? 16 : 0)))
            { Address = 0x2000, MemoryAccessSize = 8, NativeMemoryLane = new(32, offset, 8, false) };
        var store = new Instruction(1, OpCode.Move, spill, bits)
            { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
        IOperand replaced = referenceOwner ? new FieldReference(type.Fields[0], input, 16) : input;
        method.ParameterLocals = [input, replacement]; method.Locals = [input, replacement, bits, spill]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([load, store, new(2, OpCode.Move, replaced, replacement), new(3, OpCode.Return, spill)]);
        Assert.That(PackedIntegralLoadRecovery.Run(method), Is.True);
        Assert.That(PackedIntegralLoadRecovery.Run(method), Is.False);
        Assert.That(method.ControlFlowGraph.Instructions.Contains(load), Is.True);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var random = new Random(3845);
        for (var trial = 0; trial < 128; trial++)
        {
            var words = trial == 0 ? new uint[] { 0x80000000, 0x7fc12345, 0xffc54321, 0x00000001, 0x7f800000, 0xff800000 }
                : Enumerable.Range(0, 6).Select(_ => (uint)random.NextInt64(0, 1L << 32)).ToArray();
            var fields = words.Select(w => (object)BitConverter.Int32BitsToSingle(unchecked((int)w))).ToArray();
            var at = 0; var value = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType, fields, ref at);
            at = 0; var changed = AggregateExecutionHarness.Make(run.GetParameters()[1].ParameterType, Enumerable.Repeat((object)42f, 6).ToArray(), ref at);
            Assert.That(run.Invoke(null, [value, changed]), Is.EqualTo((ulong)words[offset / 4] | (ulong)words[offset / 4 + 1] << 32));
        }
    }
}
