using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class AggregateLaneStoreRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    [Test, Combinatorial]
    public void WholeCopyToManagedRefPreservesEveryField([Values] bool fields, [Values] bool reverse, [Values] bool referenceField, [Values] bool arrayInput)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "RefCopy" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("First", t.SystemInt64Type, FieldAttributes.Public);
        owner.InjectFieldContext("Second", t.SystemInt64Type, FieldAttributes.Public);
        owner.InjectFieldContext("Last", referenceField ? t.SystemObjectType : t.SystemInt64Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var byref = new ByRefTypeAnalysisContext(type);
        TypeAnalysisContext parameterType = arrayInput ? new SzArrayTypeAnalysisContext(type) : type;
        var method = owner.InjectMethodContext("Copy", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, parameterType, byref);
        var input = L(method.Parameters[0].ParameterName, parameterType); var target = L(method.Parameters[1].ParameterName, byref);
        var snapshot = L("snapshot", type);
        List<Instruction> instructions = [new(0, OpCode.Move, snapshot, arrayInput ? new ArrayAccess(input, new Immediate(0)) : input) { AggregateStoreSize = 24 }];
        List<Instruction> stores = [];
        foreach (var part in GenericInstanceFieldLayout.Layout(type, 8))
        {
            var lane = L("lane" + part.Offset, part.Type);
            instructions.Add(new(-1, OpCode.Move, lane, new FieldReference(part.Field, snapshot, (int)part.Offset)) { MemoryAccessSize = 8 });
            stores.Add(new(-1, OpCode.Move, fields ? new FieldReference(part.Field, target, (int)part.Offset)
                : new MemoryOperand(target, addend: part.Offset), lane) { MemoryAccessSize = 8 });
        }
        if (reverse) stores.Reverse();
        instructions.AddRange(stores); instructions.Add(new(-1, OpCode.Return));
        method.ControlFlowGraph = new(instructions); method.ParameterLocals = [input, target]; method.AnalysisWarnings = [];
        method.Locals = instructions.SelectMany(i => MatchContext.ReadLocals(i).Concat(i.Destination is LocalVariable l ? [l] : [])).Distinct().ToList();
        Assert.That(AggregateLaneStoreRecovery.Run(method), Is.True);
        Assert.That(WholeValueMemoryAccess.IsStore(stores[^1], 8), Is.True);
        Simplifier.Simplify(method);
        MetadataResolver.ResolveAll(method);
        Assert.That(stores[^1].Operands[0], Is.TypeOf<MemoryOperand>());
        Assert.That(stores[^1].AggregateStoreSize, Is.EqualTo(24));
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Copy")!;
        var runtimeType = run.GetParameters()[1].ParameterType.GetElementType()!; var random = new Random(911);
        for (var n = 0; n < 128; n++)
        {
            var instance = Activator.CreateInstance(runtimeType)!;
            var first = random.NextInt64(); var second = random.NextInt64();
            object last = referenceField ? new object() : random.NextInt64();
            runtimeType.GetField("First")!.SetValue(instance, first);
            runtimeType.GetField("Second")!.SetValue(instance, second);
            runtimeType.GetField("Last")!.SetValue(instance, last);
            object?[] args = [instance, Activator.CreateInstance(runtimeType)];
            if (arrayInput) { var array = Array.CreateInstance(runtimeType, 1); array.SetValue(instance, 0); args[0] = array; }
            run.Invoke(null, args);
            Assert.That(runtimeType.GetField("First")!.GetValue(args[1]), Is.EqualTo(first));
            Assert.That(runtimeType.GetField("Second")!.GetValue(args[1]), Is.EqualTo(second));
            Assert.That(runtimeType.GetField("Last")!.GetValue(args[1]), referenceField ? Is.SameAs(last) : Is.EqualTo(last));
        }
    }
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private sealed record Flow(MethodAnalysisContext Method, LocalVariable Value, Instruction Define, Block Body,
        List<Instruction> Loads, List<Instruction> Stores, Instruction Compare, Instruction Scale);

    private Flow Build(int size, bool reverse = false, bool padding = false, bool frameDestination = false)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Snapshot" + size + padding,
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        if (padding)
        {
            for (var i = 0; i < 3; i++) owner.InjectFieldContext("Part" + i, _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
            owner.InjectFieldContext("Last", _app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
        }
        else for (var i = 0; i < size / 8; i++) owner.InjectFieldContext("Part" + i, _app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);var arrayType = new SzArrayTypeAnalysisContext(type);
        var array = L("array", arrayType);var index = L("index", _app.SystemTypes.SystemInt32Type);var input = L("input", type);
        var value = L("value", type);var length = L("length", index.Type);var flag = L("flag", _app.SystemTypes.SystemBooleanType);
        var frameCopy = L("copy", type);
        var bytes = L("bytes", _app.SystemTypes.SystemInt64Type);var pointer = L("pointer");
        var method = owner.InjectMethodContext("Store", arrayType, MethodAttributes.Public | MethodAttributes.Static, arrayType, index.Type!, type);
        var define = new Instruction(0, OpCode.Move, value, input) { AggregateStoreSize = size };
        var compare = new Instruction(2, OpCode.CheckLessUnsigned, flag, index, length) { IntegerComparisonWidth = 32 };
        var guard = new Block { Instructions = [define, new(1, OpCode.Move, length, new ArrayLength(array)), compare] };
        var scale = new Instruction(4, OpCode.Multiply, bytes, index, new Immediate(size)) { IntegerArithmeticWidth = 64 };
        var body = new Block { Instructions = [scale, new(5, OpCode.Add, pointer, array, bytes) { IntegerArithmeticWidth = 64 }] };
        List<Instruction> loads = [];List<Instruction> stores = [];List<LocalVariable> lanes = [];
        var layout = GenericInstanceFieldLayout.Layout(type, 8).ToArray();
        for (var offset = 0; offset < size; offset += 8)
        {
            IOperand from = offset == 0 ? value : new FieldReference(layout.Single(f => f.Offset == offset).Field, value, offset);
            var lane = L("lane" + offset, offset == 0 ? type : ((FieldReference)from).Field.FieldType);lanes.Add(lane);
            loads.Add(new(10 + offset, OpCode.Move, lane, from) { MemoryAccessSize = 8 });
            IOperand target = !frameDestination ? new MemoryOperand(pointer, addend: 32 + offset)
                : offset == 0 ? frameCopy : new FieldReference(layout.Single(f => f.Offset == offset).Field, frameCopy, offset);
            stores.Add(new(100 + offset, OpCode.Move, target, lane) { MemoryAccessSize = 8 });
        }
        if (reverse) { loads.Reverse();stores.Reverse(); }
        body.Instructions.AddRange(loads);body.Instructions.AddRange(stores);
        if (frameDestination) body.Instructions.Add(new(190, OpCode.Move, new ArrayAccess(array, index), frameCopy));
        body.Instructions.Add(new(200, OpCode.Return, array));
        var failure = new Block { Instructions = [new(201, OpCode.Return, array)] };
        guard.Instructions.Add(new(3, OpCode.ConditionalJump, body, flag));
        var cfg = new ISILControlFlowGraph([]);cfg.EntryBlock.Successors.Clear();cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, guard, body, failure, cfg.ExitBlock];
        for (var i = 0; i < cfg.Blocks.Count; i++) cfg.Blocks[i].ID = i;
        void Link(Block a, Block b) { a.Successors.Add(b);b.Predecessors.Add(a); }
        Link(cfg.EntryBlock, guard);Link(guard, body);Link(guard, failure);Link(body, cfg.ExitBlock);Link(failure, cfg.ExitBlock);
        method.ControlFlowGraph = cfg;method.Locals = [array, index, input, value, length, flag, bytes, pointer, frameCopy, ..lanes];
        method.ParameterLocals = [array, index, input];method.AnalysisWarnings = [];
        for (var i = 0; i < method.ParameterLocals.Count; i++) method.ParameterLocals[i].Name = method.Parameters[i].ParameterName;
        return new(method, value, define, body, loads, stores, compare, scale);
    }

    [TestCase(24, false, false, false)] [TestCase(32, false, false, false)] [TestCase(40, true, false, false)] [TestCase(24, true, true, false)]
    [TestCase(8, false, false, false)] [TestCase(16, false, false, false)] [TestCase(16, true, false, true)]
    [TestCase(24, true, true, true)] [TestCase(40, false, false, true)]
    public void ExecutedArrayAssignmentPreservesCompleteValuesIncludingPaddingAndReorderedLanes(int size, bool reverse, bool padding, bool frameDestination)
    {
        var flow = Build(size, reverse, padding, frameDestination);
        Assert.That(AggregateLaneStoreRecovery.Run(flow.Method), Is.True);
        Assert.That(flow.Stores[^1].Destination, frameDestination ? Is.TypeOf<LocalVariable>() : Is.TypeOf<ArrayAccess>());
        Assert.That(AggregateLaneStoreRecovery.Run(flow.Method), Is.False);
        DeadCodeEliminator.Run(flow.Method);LocalVariables.RemoveUnused(flow.Method);
        var run = new AggregateExecutionHarness(_app).Emit(flow.Method).GetMethod("Store")!;
        var type = run.GetParameters()[2].ParameterType;var fields = type.GetFields();var random = new Random(267);
        object[] Values() => fields.Select(f => f.FieldType == typeof(int) ? (object)(int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1) : random.NextInt64(long.MinValue, long.MaxValue)).ToArray();
        for (var trial = 0; trial < 3000; trial++)
        {
            var array = Array.CreateInstance(type, 5);var expected = new List<object[]>();
            for (var i = 0; i < 5; i++) { var values = Values();expected.Add(values);var at = 0;array.SetValue(AggregateExecutionHarness.Make(type, values, ref at), i); }
            var incoming = Values();var pos = 0;var input = AggregateExecutionHarness.Make(type, incoming, ref pos);
            var index = trial % 8 - 2;if ((uint)index < 5) expected[index] = incoming;
            Assert.That(run.Invoke(null, [array, index, input]), Is.SameAs(array));
            for (var i = 0; i < 5; i++) Assert.That(AggregateExecutionHarness.Flatten(array.GetValue(i)!), Is.EqualTo(expected[i]));
            Assert.That(AggregateExecutionHarness.Flatten(input), Is.EqualTo(incoming));
        }
    }

    [TestCase("partial")] [TestCase("duplicate")] [TestCase("wrong_source")] [TestCase("late_load")]
    [TestCase("late_owner")] [TestCase("field_write")] [TestCase("address_escape")] [TestCase("field_escape")]
    [TestCase("ordered_load")] [TestCase("ordered_store")] [TestCase("read_width")]
    [TestCase("unknown_store_width")] [TestCase("memory_observer")] [TestCase("call")]
    [TestCase("pointer_change")] [TestCase("unknown_stride_width")] [TestCase("signed_guard")]
    [TestCase("unknown_value_extent")] [TestCase("scalar_padding")]
    public void UnprovedSnapshotsAndDestinationsKeepEveryNativeStore(string kind)
    {
        var flow = Build(24, padding: kind == "scalar_padding");var first = flow.Body.Instructions.IndexOf(flow.Stores[0]);
        switch (kind)
        {
            case "partial":flow.Body.Instructions.Remove(flow.Stores[^1]);break;
            case "duplicate":flow.Stores[1].SetOperands(flow.Stores[0].Operands[0], flow.Stores[0].Operands[1]);break;
            case "wrong_source":flow.Loads[1].SetOperand(1, L("other", flow.Value.Type));break;
            case "late_load":flow.Body.Instructions.Remove(flow.Loads[^1]);flow.Body.Instructions.Insert(first + 1, flow.Loads[^1]);break;
            case "late_owner":flow.Method.ControlFlowGraph!.Blocks[1].Instructions.Remove(flow.Define);flow.Body.Instructions.Insert(first, flow.Define);break;
            case "field_write":flow.Body.Instructions.Insert(first, new(90, OpCode.Move, flow.Loads[1].Operands[1], new Immediate(1)));break;
            case "address_escape":flow.Body.Instructions.Insert(first, new(90, OpCode.CallVoid, new Immediate(99), new AddressOf(flow.Value)));break;
            case "field_escape":flow.Body.Instructions.Insert(first, new(90, OpCode.CallVoid, new Immediate(99), new AddressOf(flow.Loads[1].Operands[1])));break;
            case "ordered_load":flow.Loads[1].NativeMemoryAccess = new(8, 64, false, false, true);break;
            case "ordered_store":flow.Stores[1].NativeMemoryAccess = new(8, 64, false, false, true);break;
            case "read_width":flow.Loads[1].MemoryAccessSize = 4;break;
            case "unknown_store_width":flow.Stores[1].MemoryAccessSize = 0;break;
            case "memory_observer":flow.Body.Instructions.Insert(first + 1, new(90, OpCode.Move, L("read"), flow.Stores[0].Operands[0]));break;
            case "call":flow.Body.Instructions.Insert(first + 1, new(90, OpCode.CallVoid, new Immediate(99)));break;
            case "pointer_change":flow.Stores[1].SetOperand(0, new MemoryOperand(L("different"), addend: 40));break;
            case "unknown_stride_width":flow.Scale.IntegerArithmeticWidth = 0;break;
            case "signed_guard":flow.Compare.OpCode = OpCode.CheckLess;flow.Compare.IntegerComparisonWidth = 32;break;
            case "unknown_value_extent":flow.Define.AggregateStoreSize = 0;break;
            case "scalar_padding":flow.Loads[1].MemoryAccessSize = 0;break;
        }
        var before = flow.Stores.Select(i => i.ToString()).ToArray();
        Assert.That(AggregateLaneStoreRecovery.Run(flow.Method), Is.False);
        Assert.That(flow.Stores.Select(i => i.ToString()), Is.EqualTo(before));
    }

    [TestCase(false)] [TestCase(true)]
    public void TypedDestinationMustHaveTheMatchingMetadataField(bool wrongOffset)
    {
        var flow = Build(24, frameDestination: true);
        var field = (FieldReference)flow.Stores[1].Operands[0];
        var other = (FieldReference)flow.Stores[2].Operands[0];
        flow.Stores[1].SetOperand(0, new FieldReference(other.Field, field.Local, wrongOffset ? 12 : field.Offset));
        var before = flow.Stores.Select(i => i.ToString()).ToArray();
        Assert.That(AggregateLaneStoreRecovery.Run(flow.Method), Is.False);
        Assert.That(flow.Stores.Select(i => i.ToString()), Is.EqualTo(before));
    }

    [TestCase(24, false)] [TestCase(40, true)]
    [TestCase(24, false, true)] [TestCase(40, true, true)]
    [NonParallelizable]
    public void CompleteHiddenReturnStorageCopyExecutesEveryField(int size, bool reverse, bool fieldDestination = false)
    {
        var previous = _app.InstructionSet;
        try
        {
            _app.InstructionSet = new NewArmV8InstructionSet();
            var flow = Build(size, reverse); flow.Method.ReturnType = flow.Value.Type!;
            var buffer = L("returnBuffer", flow.Value.Type); buffer.Register = new Register(null, "RETURN_BUFFER_STORAGE");
            flow.Method.Locals.Add(buffer);
            foreach (var store in flow.Stores)
            {
                var native = (MemoryOperand)store.Operands[0];
                var offset = native.Addend - 32;
                store.SetOperand(0, fieldDestination ? new FieldReference(
                    GenericInstanceFieldLayout.Layout(flow.Value.Type!, 8).Single(f => f.Offset == offset).Field, buffer, checked((int)offset))
                    : new MemoryOperand(buffer, addend: offset));
            }
            // Native RET can carry unrelated scratch data in X0; hidden storage is an
            // implicit use until the whole-copy recovery makes it explicit.
            foreach (var ret in flow.Method.ControlFlowGraph!.Instructions.Where(i => i.OpCode == OpCode.Return)) ret.SetOperands(new Immediate(99));
            Assert.That(AggregateLaneStoreRecovery.Run(flow.Method), Is.True);
            Assert.That(flow.Stores[^1].Operands[0], Is.SameAs(buffer));
            Assert.That(flow.Method.ControlFlowGraph.Instructions.Where(i => i.OpCode == OpCode.Return).All(i => ReferenceEquals(i.Operands[0], buffer)), Is.True);
            DeadCodeEliminator.Run(flow.Method); LocalVariables.RemoveUnused(flow.Method);
            var run = new AggregateExecutionHarness(_app).Emit(flow.Method).GetMethod("Store")!;
            var type = run.GetParameters()[2].ParameterType;
            var random = new Random(9701);
            for (var trial = 0; trial < 400; trial++)
            {
                var values = Enumerable.Range(0, size / 8).Select(_ => (object)random.NextInt64(long.MinValue, long.MaxValue)).ToArray();
                var at = 0; var input = AggregateExecutionHarness.Make(type, values, ref at);
                var array = Array.CreateInstance(type, 3);
                var result = run.Invoke(null, [array, 1, input]);
                Assert.That(AggregateExecutionHarness.Flatten(result!), Is.EqualTo(values));
                Assert.That(AggregateExecutionHarness.Flatten(input), Is.EqualTo(values));
            }
        }
        finally { _app.InstructionSet = previous; }
    }
}
