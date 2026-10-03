using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class StructRegionCopyRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private GenericInstanceTypeAnalysisContext Struct(string name, params TypeAnalysisContext[] fields)
    {
        var type = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "RegionTests", name + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        foreach (var field in fields) type.InjectFieldContext("Part" + type.Fields.Count, field, FieldAttributes.Public);
        return new(type, []);
    }
    private LocalVariable Slot(long offset, TypeAnalysisContext? type = null, int version = 0) =>
        new("slot" + offset + "v" + version, new Register(null, $"stack_-{-offset:X}_v{version}"), type);
    private static Instruction Copy(int index, IOperand destination, IOperand source, int size) =>
        new(index, OpCode.CallVoid, new Immediate(0), destination, source, new Immediate(size)) { NativePrototype = NativeCallPrototype.Find("memcpy") };

    [TestCase(false)] [TestCase(true)]
    public void TailRegionAndScalarPrefixPreserveCurrentOwnerSnapshotsAndEveryCallArgument(bool reuseAddress)
    {
        var single = _app.SystemTypes.SystemSingleType;
        var triple = Struct("Three", single, single, single); var quad = Struct("Four", single, single, single, single);
        var payload = Struct("Payload", triple, triple, quad);
        var holder = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "RegionTests", "Holder", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var captured = holder.InjectFieldContext("Captured", single, FieldAttributes.Public);
        var method = holder.InjectMethodContext("Run", payload, MethodAttributes.Public | MethodAttributes.Static, payload, payload, holder);
        var consume = holder.InjectMethodContext("Consume", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, payload, payload);
        var a = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "ARG0"), payload) { ParameterIndex = 0 };
        var b = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "ARG1"), payload) { ParameterIndex = 1 };
        var h = new LocalVariable(method.Parameters[2].ParameterName, new Register(null, "ARG2"), holder) { ParameterIndex = 2 };
        var source0 = Slot(-0x100, payload, 0); var source1 = Slot(-0x100, payload, 1); var source2 = Slot(-0x100, payload, 2);
        var buffer = Slot(-0x140); var field = GenericInstanceFieldLayout.Layout(payload, 8).Single(f => f.Offset == 12).Field;
        var body = new List<Instruction> { new(0, OpCode.Move, source0, a) { AggregateStoreSize = 40 } };
        if (reuseAddress) body.Add(new(1, OpCode.Move, source1, b) { AggregateStoreSize = 40 });
        var position = GenericInstanceFieldLayout.Layout(payload, 8).Single(f => f.Offset == 0).Field;
        var x = GenericInstanceFieldLayout.Layout(triple, 8).Single(f => f.Offset == 0).Field;
        var memberAddress = new LocalVariable("positionAddress", new Register(null, "POSITION_ADDRESS"), new ByRefTypeAnalysisContext(triple));
        var read = new LocalVariable("positionX", new Register(null, "POSITION_X"), single);
        body.Add(new(1, OpCode.Move, memberAddress, new AddressOf(new FieldReference(position, reuseAddress ? source1 : source0, 0))));
        body.Add(new(1, OpCode.Move, read, new FieldReference(x, memberAddress, 0)));
        var tail = Copy(2, new AddressOf(buffer), new AddressOf(new FieldReference(field, source0, 12)), 28);
        body.Add(tail);
        // Reusing the native source buffer after memcpy must not change the saved fields.
        body.Add(new(3, OpCode.Move, source2, reuseAddress ? a : b) { AggregateStoreSize = 40 });
        var argumentSlots = new List<LocalVariable>(); var tailCopies = new List<Instruction>();
        for (var arg = 0; arg < 2; arg++)
        {
            var start = -0x200 - 0x80 * arg;
            var first = Slot(start, single); argumentSlots.Add(first);
            body.Add(new(body.Count + 10, OpCode.Move, first, new FieldReference(captured, h, 16)) { MemoryAccessSize = 4 });
            body.Add(new(body.Count + 10, OpCode.Move, Slot(start + 4, single), read) { MemoryAccessSize = 4 });
            body.Add(new(body.Count + 10, OpCode.Move, Slot(start + 8, single), new FloatLiteral(3)) { MemoryAccessSize = 4 });
            var copy = Copy(body.Count + 10, new AddressOf(Slot(start + 12)), new AddressOf(buffer), 28);
            body.Add(copy); tailCopies.Add(copy);
        }
        body.Add(new(80, OpCode.Move, new FieldReference(captured, h, 16), new FloatLiteral(99)));
        var call = new Instruction(90, OpCode.CallVoid, consume, new AddressOf(argumentSlots[0]), new AddressOf(argumentSlots[1]));
        body.Add(call); var ret = new Instruction(91, OpCode.Return, a); body.Add(ret);
        method.ControlFlowGraph = new(body); method.ParameterLocals = [a, b, h]; method.AnalysisWarnings = [];
        method.Locals = body.SelectMany(i => i.Operands).OfType<LocalVariable>().Concat([buffer]).Distinct().ToList();
        Assert.That(StructRegionCopyRecovery.Run(method), Is.True);
        Assert.That(tail.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(tailCopies.All(i => i.OpCode == OpCode.Nop), Is.True);
        Assert.That(FrameStructArgumentRecovery.Run(method), Is.True);
        Assert.That(call.Operands.Skip(1).All(o => o is LocalVariable { Type: GenericInstanceTypeAnalysisContext }), Is.True);
        var result = call.Operands[2]; call.OpCode = OpCode.Nop; call.SetOperands(); ret.SetOperands(result);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var index = 0; var av = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType, Enumerable.Range(1, 10).Select(n => (object)(float)n).ToArray(), ref index);
        index = 0; var bv = AggregateExecutionHarness.Make(run.GetParameters()[1].ParameterType, Enumerable.Range(11, 10).Select(n => (object)(float)n).ToArray(), ref index);
        var hv = Activator.CreateInstance(run.GetParameters()[2].ParameterType)!; hv.GetType().GetField("Captured")!.SetValue(hv, 1f);
        var actual = AggregateExecutionHarness.Flatten(run.Invoke(null, [av, bv, hv])!).ToArray();
        Assert.That(actual, Is.EqualTo(new object[] { 1f, reuseAddress ? 11f : 1f, 3f }.Concat(Enumerable.Range(reuseAddress ? 14 : 4, 7).Select(n => (object)(float)n))));
        Assert.That(hv.GetType().GetField("Captured")!.GetValue(hv), Is.EqualTo(99f));
    }

    [TestCase("partial")] [TestCase("unknown")] [TestCase("oversized")]
    public void ScalarFieldCannotStandInForALargerCopyOrMemset(string mode)
    {
        var triple = Struct("Triple", _app.SystemTypes.SystemSingleType, _app.SystemTypes.SystemSingleType, _app.SystemTypes.SystemSingleType);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "RegionTests", "Host", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var source = new LocalVariable("source", new Register(null, "SOURCE"), triple); var destination = Slot(-0x40, triple);
        var size = mode == "partial" ? 8 : mode == "unknown" ? 0 : 24;
        var copy = Copy(0, new AddressOf(destination), new AddressOf(source), size);
        var clear = new Instruction(1, OpCode.CallVoid, new Immediate(0), new AddressOf(destination), new Immediate(0), new Immediate(size))
        { NativePrototype = NativeCallPrototype.Find("memset") };
        method.ControlFlowGraph = new([copy, clear, new(2, OpCode.Return)]); method.Locals = [source, destination];
        MemoryCopyRecovery.Run(method, true);
        Assert.That(copy.OpCode, Is.EqualTo(OpCode.CallVoid)); Assert.That(clear.OpCode, Is.EqualTo(OpCode.CallVoid));
    }

    [TestCase("overlap-write")] [TestCase("escape")] [TestCase("ordered")]
    [TestCase("earlier-base-escape")] [TestCase("field-address-escape")] [TestCase("unknown-effect")]
    [TestCase("mixed-call")] [TestCase("frame-field-write")]
    public void ChangedEscapedOrOrderedRegionsCannotBeReusedAsAnImmutableSnapshot(string mode)
    {
        var type = Struct("Words", _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "RegionTests", "RejectHost", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var source = new LocalVariable("value", new Register(null, "ARG"), type); var buffer = Slot(-0x80);
        var field = GenericInstanceFieldLayout.Layout(type, 8).Single(f => f.Offset == 8).Field;
        var save = Copy(0, new AddressOf(buffer), new AddressOf(new FieldReference(field, source, 8)), 16);
        var copy = Copy(2, new AddressOf(Slot(-0x100)), new AddressOf(buffer), 16);
        var sharedAddress = new AddressOf(buffer);
        var interference = mode switch
        {
            "escape" => new Instruction(1, OpCode.CallVoid, new Immediate(0x1234), new AddressOf(buffer)),
            "earlier-base-escape" => new Instruction(1, OpCode.CallVoid, new Immediate(0x1234), new AddressOf(Slot(-0x88))),
            "field-address-escape" => new Instruction(1, OpCode.CallVoid, new Immediate(0x1234),
                new AddressOf(new FieldReference(field, Slot(-0x88, type), 8))),
            "unknown-effect" => new Instruction(1, OpCode.NotImplemented, new Immediate(0)),
            "mixed-call" => new Instruction(1, OpCode.CallVoid,
                owner.InjectMethodContext("Mixed", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, type, new ByRefTypeAnalysisContext(type)),
                sharedAddress, sharedAddress),
            "frame-field-write" => new Instruction(1, OpCode.Move, new FieldReference(field, Slot(-0x88, type), 8), new Immediate(12))
                { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) },
            _ => new Instruction(1, OpCode.Move, Slot(mode == "ordered" ? -0x50 : -0x7C, _app.SystemTypes.SystemUInt32Type), new Immediate(1))
                { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, mode == "ordered") }
        };
        method.ControlFlowGraph = new([save, interference, copy, new(3, OpCode.Return)]);
        method.Locals = [source, buffer]; method.AnalysisWarnings = [];
        StructRegionCopyRecovery.Run(method);
        Assert.That(save.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(copy.OpCode, Is.EqualTo(OpCode.CallVoid));
    }

    [TestCase(8, false)] [TestCase(16, true)] [TestCase(-1, true)] [TestCase(0, false)]
    public void CheckedCopyRetainsItsCapacityFailureUnlessTheWholeExtentFits(int bound, bool allowed)
    {
        var type = Struct("CheckedWords", _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type);
        var method = ((InjectedTypeAnalysisContext)type.GenericType).InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var source = new LocalVariable("source", new Register(null, "SOURCE"), type);
        var field = GenericInstanceFieldLayout.Layout(type, 8).Single(f => f.Offset == 8).Field;
        IOperand capacity = bound == 0 ? new LocalVariable("unknown", new Register(null, "CAPACITY")) : new Immediate(bound);
        var call = new Instruction(0, OpCode.CallVoid, new Immediate(0), new AddressOf(Slot(-0x100)),
            new AddressOf(new FieldReference(field, source, 8)), new Immediate(16), capacity) { NativePrototype = NativeCallPrototype.Find("__memcpy_chk") };
        method.ControlFlowGraph = new([call, new(1, OpCode.Return)]); method.Locals = [source];
        Assert.That(StructRegionCopyRecovery.Run(method), Is.EqualTo(allowed));
        Assert.That(call.OpCode, Is.EqualTo(allowed ? OpCode.Nop : OpCode.CallVoid));

        var whole = new Instruction(0, OpCode.CallVoid, new Immediate(0), new AddressOf(Slot(-0x200, type)),
            new AddressOf(source), new Immediate(24), new Immediate(16)) { NativePrototype = NativeCallPrototype.Find("__memcpy_chk") };
        method.ControlFlowGraph = new([whole, new(1, OpCode.Return)]);
        MemoryCopyRecovery.Run(method, true);
        Assert.That(whole.OpCode, Is.EqualTo(OpCode.CallVoid), "whole-struct recovery must preserve the same bounds check");
    }

    [TestCase("move32")] [TestCase("add32")] [TestCase("ordered-spill")] [TestCase("floating-copy")] [TestCase("bitcast-copy")]
    public void TruncatedOrOrderedPointerProvenanceCannotNameAnIntactFrameRegion(string variant)
    {
        var type = Struct("PointerWords", _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type);
        var method = ((InjectedTypeAnalysisContext)type.GenericType).InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var source = new LocalVariable("source", new Register(null, "SOURCE"), type);
        var field = GenericInstanceFieldLayout.Layout(type, 8).Single(f => f.Offset == 8).Field;
        var pointer = new LocalVariable("pointer", new Register(null, "POINTER"));
        var definition = variant == "add32" ? new Instruction(0, OpCode.Add, pointer, new AddressOf(Slot(-0x100)), new Immediate(0)) { IntegerArithmeticWidth = 32 }
            : new Instruction(0, OpCode.Move, pointer, new AddressOf(Slot(-0x100)))
            { IntegerMoveWidth = variant == "move32" ? 32 : 64, MemoryAccessSize = variant == "ordered-spill" ? 8 : 0,
                FloatingMoveWidth = variant == "floating-copy" ? 64 : 0, IntegerToFloatBitMoveWidth = variant == "bitcast-copy" ? 64 : 0,
                NativeMemoryAccess = variant == "ordered-spill" ? new(8, 64, false, false, true) : null };
        var copy = Copy(1, pointer, new AddressOf(new FieldReference(field, source, 8)), 16);
        method.ControlFlowGraph = new([definition, copy, new(2, OpCode.Return)]); method.Locals = [source, pointer];
        Assert.That(StructRegionCopyRecovery.Run(method), Is.False);
        Assert.That(copy.OpCode, Is.EqualTo(OpCode.CallVoid));
    }

    [TestCase(OpCode.NotImplemented)] [TestCase(OpCode.IndirectCall)] [TestCase(OpCode.WriteMemory)]
    public void CurrentWholeFrameValueDoesNotCrossUnknownEffects(OpCode effect)
    {
        var type = Struct("UnknownWords", _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type);
        var method = ((InjectedTypeAnalysisContext)type.GenericType).InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var source = Slot(-0x100, type); var other = new LocalVariable("other", new Register(null, "OTHER"), type);
        var store = new Instruction(0, OpCode.Move, source, other) { AggregateStoreSize = 24 };
        var query = new Instruction(2, OpCode.Nop);
        var unknown = effect == OpCode.WriteMemory ? new Instruction(1, effect, _app.SystemTypes.SystemInt64Type, new Immediate(1), new Immediate(2))
            : effect == OpCode.IndirectCall ? new Instruction(1, effect, new Immediate(1234), other) : new Instruction(1, effect, new Immediate(0));
        method.ControlFlowGraph = new([store, unknown, query]); method.Locals = [source, other];
        Assert.That(StructRegionCopyRecovery.CurrentFrameValue(new AddressOf(source), 24, query, new MatchContext(method)), Is.Null);
        method.ControlFlowGraph = new([store, query]);
        Assert.That(StructRegionCopyRecovery.CurrentFrameValue(new AddressOf(source), 24, query, new MatchContext(method)), Is.SameAs(source));
    }

    [Test]
    public void HeapObjectReferenceStoredInAFrameSlotDoesNotPutItsFieldsOnTheFrame()
    {
        var holder = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "RegionTests", "HeapHolder", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var member = holder.InjectFieldContext("Value", _app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
        var local = Slot(-0x100, holder);
        Assert.That(StructRegionCopyRecovery.FrameAddress(new AddressOf(new FieldReference(member, local, 16))), Is.Null);
        Assert.That(StructRegionCopyRecovery.FrameAddress(new AddressOf(local)), Is.EqualTo(-0x100));
    }

    [TestCase("exact", true)] [TestCase("different-size", false)] [TestCase("different-frame", false)]
    [TestCase("intervening-read", false)] [TestCase("returned-address-used", false)]
    public void ZeroInitializationUsesTheImmediateConstructorLifetimeWithoutRetypingAnOlderFrameValue(string mode, bool recovered)
    {
        var type = Struct("CtorLifetime", _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type);
        var owner = (InjectedTypeAnalysisContext)type.GenericType;
        var method = owner.InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var ctor = new InjectedMethodAnalysisContext(type, ".ctor", _app.SystemTypes.SystemVoidType, MethodAttributes.Public, []);
        var old = Slot(-0x100, _app.SystemTypes.SystemInt64Type);
        var fresh = Slot(mode == "different-frame" ? -0x200 : -0x100, type, 1);
        var returned = new LocalVariable("pointer", new Register(null, "RETURNED"));
        var clear = new Instruction(0, OpCode.Call, new Immediate(0), returned, new AddressOf(old), new Immediate(0),
            new Immediate(mode == "different-size" ? 16 : 24)) { NativePrototype = NativeCallPrototype.Find("memset") };
        var construct = new Instruction(2, OpCode.CallVoid, ctor, new AddressOf(fresh));
        var code = new List<Instruction> { clear };
        if (mode == "intervening-read") code.Add(new(1, OpCode.Move, new LocalVariable("read", new Register(null, "READ")), old));
        else code.Add(new(1, OpCode.Nop));
        code.Add(construct);
        code.Add(mode == "returned-address-used" ? new(3, OpCode.Return, returned) : new(3, OpCode.Return));
        method.ControlFlowGraph = new(code); method.Locals = [old, fresh, returned];
        MemoryCopyRecovery.Run(method, true);
        Assert.That(clear.OpCode, Is.EqualTo(recovered ? OpCode.Move : OpCode.Call));
        Assert.That(old.Type, Is.SameAs(_app.SystemTypes.SystemInt64Type));
        if (!recovered) return;
        Assert.That(clear.Operands[0], Is.Not.SameAs(old));
        Assert.That(clear.Operands[0], Is.SameAs(fresh), "zero and constructor must operate on exactly the same managed storage");
        Assert.That(((LocalVariable)clear.Operands[0]).Type, Is.SameAs(type));
        Assert.That(FrameSlots.OffsetOf((LocalVariable)clear.Operands[0]), Is.EqualTo(-0x100));
        Assert.That(clear.MemoryAccessSize, Is.EqualTo(24));
    }

    [Test]
    public void ZeroInitializationIsObservedByAConstructorThatReadsAndPreservesOtherFields()
    {
        var type = Struct("ObservedZero", _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type);
        var method = ((InjectedTypeAnalysisContext)type.GenericType).InjectMethodContext("Run", type, MethodAttributes.Static, type);
        var ctor = new InjectedMethodAnalysisContext(type, ".ctor", _app.SystemTypes.SystemVoidType, MethodAttributes.Public, []);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "ARG"), type) { ParameterIndex = 0 };
        var old = Slot(-0x100, _app.SystemTypes.SystemInt64Type); var storage = Slot(-0x100, type, 1);
        var clear = new Instruction(1, OpCode.CallVoid, new Immediate(0), new AddressOf(old), new Immediate(0), new Immediate(24))
        { NativePrototype = NativeCallPrototype.Find("memset") };
        var construct = new Instruction(2, OpCode.CallVoid, ctor, new AddressOf(storage));
        method.ControlFlowGraph = new([new(0, OpCode.Move, storage, input) { AggregateStoreSize = 24 }, clear, construct, new(3, OpCode.Return, storage)]);
        method.Locals = [input, old, storage]; method.ParameterLocals = [input]; method.AnalysisWarnings = [];
        MemoryCopyRecovery.Run(method, true);
        Assert.That(clear.Operands[0], Is.SameAs(storage));
        var harness = new AggregateExecutionHarness(_app);
        var definition = harness.Method(ctor);
        definition.Attributes |= AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.SpecialName
            | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.RuntimeSpecialName;
        definition.CilMethodBody = new CilMethodBody();
        var il = definition.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_0);
        il.Add(CilOpCodes.Ldfld, definition.DeclaringType!.Fields.Single(f => f.Name == "Part1"));
        il.Add(CilOpCodes.Ldc_I8, 7L); il.Add(CilOpCodes.Add);
        il.Add(CilOpCodes.Stfld, definition.DeclaringType.Fields.Single(f => f.Name == "Part0")); il.Add(CilOpCodes.Ret);
        var run = harness.Emit(method).GetMethod("Run")!;
        var index = 0; var before = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType, [11L, 23L, 37L], ref index);
        Assert.That(AggregateExecutionHarness.Flatten(run.Invoke(null, [before])!).ToArray(), Is.EqualTo(new object[] { 7L, 0L, 0L }));
    }
}
