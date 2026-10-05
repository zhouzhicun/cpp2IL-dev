using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public partial class IntegerPairArgumentRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private GenericInstanceTypeAnalysisContext Struct(string name, params TypeAnalysisContext[] fields)
    {
        var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Unrelated", name,
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < fields.Length; i++) definition.InjectFieldContext("Part" + i, fields[i], FieldAttributes.Public);
        return new GenericInstanceTypeAnalysisContext(definition, []);
    }

    [Test]
    public void PairSourcesParticipateInSsaAndCaptureTheSecondLaneBeforeAnOverwrite()
    {
        var type = Struct("Pair", _app.SystemTypes.SystemUInt64Type, _app.SystemTypes.SystemInt32Type);
        var low = new Register(null, "X1"); var high = new Register(null, "X2"); var result = new Register(null, "PAIRVALUE");
        var lowDef = new Instruction(0, OpCode.Move, low, new Immediate(0x1234));
        var highDef = new Instruction(1, OpCode.Add, high, new Register(null, "X4"), new Immediate(19));
        var pack = new Instruction(2, OpCode.PackIntegerPair, result, type, low, high);
        var overwrite = new Instruction(3, OpCode.Move, high, new Immediate(0));
        var ret = new Instruction(4, OpCode.Return, result);
        var cfg = new ISILControlFlowGraph([lowDef, highDef, pack, overwrite, ret]);
        SsaForm.Build(cfg, new DominatorInfo(cfg));
        Assert.That(pack.Destination, Is.EqualTo(ret.Operands[0]));
        Assert.That(pack.Sources, Is.EquivalentTo(new[] { lowDef.Destination, highDef.Destination }));
        Assert.That(pack.Operands[3], Is.Not.EqualTo(overwrite.Destination));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void LoweringKeepsBothValuesAndDoesNotTypeScalarProducersAsAStruct(bool nested)
    {
        var type = Struct("IndependentParts", nested ? Struct("PointerBox", _app.SystemTypes.SystemIntPtrType) : _app.SystemTypes.SystemUInt64Type,
            _app.SystemTypes.SystemInt16Type);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Unrelated", "PackOwner", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var caller = owner.InjectMethodContext("Pack", type, MethodAttributes.Static);
        var low = new LocalVariable("low", new Register(null, "X1"));
        var high = new LocalVariable("high", new Register(null, "X2"));
        var result = new LocalVariable("result", new Register(null, "PAIRVALUE"));
        var highDef = new Instruction(1, OpCode.Add, high, new Immediate(0x12345678), new Immediate(19));
        var pack = new Instruction(2, OpCode.PackIntegerPair, result, type, low, high) { Address = 0x4000 };
        var ret = new Instruction(3, OpCode.Return, result);
        caller.ControlFlowGraph = new ISILControlFlowGraph([highDef, pack, ret]);
        var inferrer = new ValueTransferInferrer();
        Assert.That(inferrer.Infer(pack, InferenceContext.Build(caller)), Is.True);
        Assert.That(result.Type, Is.SameAs(type));
        Assert.That(low.Type, Is.Null); Assert.That(high.Type, Is.Null);
        DeadCodeEliminator.Run(caller);
        Assert.That(highDef.OpCode, Is.EqualTo(OpCode.Add));
        Assert.That(IntegerPairArgumentRecovery.LowerPacks(caller), Is.True);
        Assert.That(IntegerPairArgumentRecovery.LowerPacks(caller), Is.False);
        SsaSimplifier.Run(caller.ControlFlowGraph, []); DeadCodeEliminator.Run(caller);
        var conversions = caller.ControlFlowGraph.Instructions.Where(i => i.OpCode == OpCode.Convert).ToList();
        Assert.That(conversions.Select(i => i.Operands[2]), Is.EqualTo(new[] { low, high }));
        Assert.That(conversions[1].Operands[1], Is.SameAs(_app.SystemTypes.SystemInt16Type), "consume only the real field width");
        Assert.That(caller.ControlFlowGraph.Instructions.Count(i => i.Operands.FirstOrDefault() is FieldReference), Is.EqualTo(2));
        Assert.That(ret.Operands[0], Is.InstanceOf<LocalVariable>());
        Assert.That(caller.ControlFlowGraph.Instructions.All(i => i.OpCode != OpCode.PackIntegerPair), Is.True);
    }

    [Test]
    public void AnUnusedPackAndItsIndependentLaneComputationAreDead()
    {
        var type = Struct("Pair", _app.SystemTypes.SystemUInt64Type, _app.SystemTypes.SystemInt32Type);
        var high = new LocalVariable("high", new Register(null, "X2"));
        var compute = new Instruction(0, OpCode.Add, high, new Immediate(3), new Immediate(9));
        var pack = new Instruction(1, OpCode.PackIntegerPair, new LocalVariable("unused", new Register(null, "PAIRVALUE")), type, new Immediate(0), high);
        var cfg = new ISILControlFlowGraph([compute, pack, new Instruction(2, OpCode.Return)]);
        DeadCodeEliminator.Run(cfg);
        Assert.That(compute.OpCode, Is.EqualTo(OpCode.Nop)); Assert.That(pack.OpCode, Is.EqualTo(OpCode.Nop));
    }

    [TestCase(0)]
    [TestCase(1)]
    public void WholeValueRepresentationSuppliesOnlyItsOwnLane(int wholeLane)
    {
        var type = Struct("TwoIndependentWords", _app.SystemTypes.SystemUInt64Type, _app.SystemTypes.SystemUInt64Type);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Unrelated", "WholeOwner", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var caller = owner.InjectMethodContext("Run", type, MethodAttributes.Static);
        var whole = new LocalVariable("whole", new Register(null, "TEMPRET"), type);
        var other = new LocalVariable("changedLane", new Register(null, "X2"), _app.SystemTypes.SystemUInt64Type);
        var result = new LocalVariable("result", new Register(null, "PAIR"), type);
        var pack = new Instruction(0, OpCode.PackIntegerPair, result, type, wholeLane == 0 ? whole : other, wholeLane == 0 ? other : whole);
        caller.ControlFlowGraph = new ISILControlFlowGraph([pack, new Instruction(1, OpCode.Return, result)]);
        Assert.That(IntegerPairArgumentRecovery.LowerPacks(caller), Is.True);
        var conversions = caller.ControlFlowGraph.Instructions.Where(i => i.OpCode == OpCode.Convert).ToList();
        Assert.That(conversions[1 - wholeLane].Operands[2], Is.SameAs(other), "must not silently reuse the complete old value");
        var read = (FieldReference)conversions[wholeLane].Operands[2];
        Assert.That(read.Local, Is.SameAs(whole)); Assert.That(read.Offset, Is.EqualTo(wholeLane * 8));
        Assert.That(IntegerPairArgumentRecovery.LowerPacks(caller), Is.False);
    }

    [TestCase("flat", true)]
    [TestCase("nested", true)]
    [TestCase("small_first", true)]
    [TestCase("packed", true)]
    [TestCase("float", false)]
    [TestCase("reference", false)]
    [TestCase("large", false)]
    [TestCase("explicit", false)]
    [TestCase("unknown", false)]
    public void RequiresCompleteNonOverlappingIntegerLayoutWithoutTypeOrFieldNames(string shape, bool expected)
    {
        var types = _app.SystemTypes;
        var type = shape switch
        {
            "nested" => Struct("NestedPayload", Struct("Wrapper", types.SystemIntPtrType), types.SystemInt32Type),
            "small_first" => Struct("ReorderedPayload", types.SystemInt16Type, types.SystemUInt64Type),
            "packed" => Struct("PackedPayload", types.SystemInt32Type, types.SystemInt32Type, types.SystemUInt64Type),
            "float" => Struct("FloatPayload", types.SystemInt64Type, types.SystemDoubleType),
            "reference" => Struct("ReferencePayload", types.SystemObjectType, types.SystemInt64Type),
            "large" => Struct("LargePayload", types.SystemInt64Type, types.SystemInt64Type, types.SystemInt64Type),
            "unknown" => Struct("UnknownPayload", Struct("Empty"), types.SystemInt64Type),
            _ => Struct("PlainPayload", types.SystemUInt64Type, types.SystemInt32Type),
        };
        if (shape == "explicit") type.GenericType.Attributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout;
        var layout = IntegerPairArgumentRecovery.Layout(type);
        Assert.That(layout != null, Is.EqualTo(expected));
        if (layout != null)
        {
            Assert.That(layout.Select(l => l.Offset), Is.EqualTo(shape == "packed" ? new long[] { 0, 4, 8 } : new long[] { 0, 8 }));
            Assert.That(layout[0].Path.Count, Is.EqualTo(shape == "nested" ? 2 : 1));
        }
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void PreservesBothLanesAndTheActualConstructedArgumentAcrossSimplification(bool instance, bool nested)
    {
        var type = Struct("Payload", nested ? Struct("Wrapper", _app.SystemTypes.SystemIntPtrType) : _app.SystemTypes.SystemUInt64Type,
            _app.SystemTypes.SystemInt32Type);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Caller", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var caller = owner.InjectMethodContext("Caller", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var callee = owner.InjectMethodContext("Consumer", _app.SystemTypes.SystemVoidType,
            instance ? MethodAttributes.Public : MethodAttributes.Static, type, _app.SystemTypes.SystemInt32Type);
        var lanes = Enumerable.Range(0, 16).Select(i => (IOperand)new LocalVariable("lane" + i,
            new Register(null, i < 8 ? "X" + i : "V" + (i - 8)))).ToList();
        var call = new Instruction(10, OpCode.CallVoid, [callee, .. lanes]);
        caller.ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(11, OpCode.Return)]);
        var convention = new Arm64CallingConventionResolver();
        // It is legal for the resolver to still be iterating the old block list when it inserts the construction.
        Dictionary<int, IOperand> replacements = null!;
        foreach (var instruction in caller.ControlFlowGraph.Instructions)
            if (instruction == call) replacements = IntegerPairArgumentRecovery.Prepare(caller, call, callee, convention);
        convention.RemapRawArguments(call, callee);
        foreach (var replacement in replacements) call.SetOperand(replacement.Key, replacement.Value);
        var first = instance ? 1 : 0;
        var argument = replacements[1 + first];
        Assert.That(call.Operands[2 + first], Is.SameAs(lanes[first + 2]), "following parameter remains in its own ABI slot");
        SsaSimplifier.Run(caller.ControlFlowGraph, []);
        DeadCodeEliminator.Run(caller);
        Assert.That(call.Operands[1 + first], Is.SameAs(argument), "field writes must not collapse to default(T)");
        var conversions = caller.ControlFlowGraph.Instructions.Where(i => i.OpCode == OpCode.Convert).ToList();
        Assert.That(conversions.Select(i => i.Operands[2]), Is.EqualTo(new[] { lanes[first], lanes[first + 1] }));
        Assert.That(caller.ControlFlowGraph.Instructions.Count(i => i.Operands.FirstOrDefault() is FieldReference), Is.EqualTo(2));
        Assert.That(IntegerPairArgumentRecovery.Prepare(caller, call, callee, convention), Is.Empty, "remapping is idempotent");
    }

    [Test, NonParallelizable]
    public void RejectsPackingOverridesWhenGenericLayoutWouldUseNaturalAlignment()
    {
        var definition = _app.AllTypes.First(t => t.FullName == "System.Collections.Generic.KeyValuePair`2");
        var type = new GenericInstanceTypeAnalysisContext(definition, [_app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt32Type]);
        var metadata = definition.Definition!;
        var saved = metadata.Bitfield;
        try
        {
            metadata.Bitfield &= ~(0xFu << 12);
            Assert.That(IntegerPairArgumentRecovery.Layout(type), Is.Not.Null);
            foreach (var packingCode in new uint[] { 1, 2, 3, 4 })
            {
                metadata.Bitfield = (metadata.Bitfield & ~(0xFu << 12)) | (packingCode << 12);
                Assert.That(IntegerPairArgumentRecovery.Layout(type), Is.Null, $"packing {metadata.SpecifiedPackingSize}");
            }
        }
        finally { metadata.Bitfield = saved; }
    }

    [TestCase(OpCode.Add, false, false, true)]
    [TestCase(OpCode.Add, true, false, true)]
    [TestCase(OpCode.Subtract, false, false, true)]
    [TestCase(OpCode.Subtract, true, false, false)]
    [TestCase(OpCode.Multiply, false, false, false)]
    [TestCase(OpCode.Add, false, true, false)]
    [TestCase(OpCode.Add, true, true, false)]
    [TestCase(OpCode.Subtract, false, true, false)]
    [TestCase(OpCode.Subtract, true, true, false)]
    [TestCase(OpCode.Multiply, false, true, false)]
    public void PointerOffsetIsANativeAddressOnlyForAddressArithmetic(OpCode op, bool swapped, bool managed, bool expected)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "PointerOwner", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var caller = owner.InjectMethodContext("Caller", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        TypeAnalysisContext sourceType = managed ? new ByRefTypeAnalysisContext(_app.SystemTypes.SystemInt64Type)
            : new PointerTypeAnalysisContext(_app.SystemTypes.SystemInt64Type);
        var pointer = new LocalVariable("pointer", new Register(null, "X1"), sourceType);
        var result = new LocalVariable("result", new Register(null, "X2"));
        var instruction = new Instruction(0, op, result, swapped ? new Immediate(3) : pointer, swapped ? pointer : new Immediate(3));
        Assert.That(PointerArithmeticInferrer.Infer(instruction, caller), Is.EqualTo(expected));
        if (expected) Assert.That(result.Type, Is.SameAs(_app.SystemTypes.SystemIntPtrType), "the offset is bytes, not elements");
        else Assert.That(result.Type, Is.Null, "a managed address must not lose GC tracking through inferred native-int typing");
        Assert.That(pointer.Type, Is.SameAs(sourceType));
        Assert.That(PointerArithmeticInferrer.Infer(new Instruction(1, OpCode.Subtract,
            new LocalVariable("difference", new Register(null, "X3")), pointer, pointer), caller), Is.False);
    }

    [TestCase("whole")]
    [TestCase("object")]
    [TestCase("stack")]
    public void LeavesWholeManagedValuesAndStackedAggregatesUnchanged(string reason)
    {
        var type = Struct("Payload", _app.SystemTypes.SystemUInt64Type, _app.SystemTypes.SystemInt32Type);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Unrelated", "CallOwner", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var caller = owner.InjectMethodContext("Caller", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var parameters = reason == "stack" ? Enumerable.Repeat(_app.SystemTypes.SystemInt64Type, 7).Concat(new TypeAnalysisContext[] { type }).ToArray() : new TypeAnalysisContext[] { type };
        var callee = owner.InjectMethodContext("Consume", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, parameters);
        var convention = new Arm64CallingConventionResolver();
        var operands = convention.ResolveForUnmanaged(_app, 0).Select(o => (IOperand)new LocalVariable("raw", (Register)o)).ToList();
        if (reason != "stack") ((LocalVariable)operands[0]).Type = reason == "whole" ? type : _app.SystemTypes.SystemObjectType;
        var call = new Instruction(0, OpCode.CallVoid, [callee, .. operands]);
        caller.ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return)]);
        var before = string.Join("\n", caller.ControlFlowGraph.Instructions);
        Assert.That(IntegerPairArgumentRecovery.Prepare(caller, call, callee, convention), Is.Empty);
        Assert.That(caller.Locals, Is.Empty);
        Assert.That(string.Join("\n", caller.ControlFlowGraph.Instructions), Is.EqualTo(before));
    }
}
