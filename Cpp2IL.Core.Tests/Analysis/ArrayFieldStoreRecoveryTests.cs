using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ArrayFieldStoreRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private sealed record Flow(MethodAnalysisContext Method, Block Body, List<Instruction> Loads, List<Instruction> Stores,
        Instruction Compare, Instruction Scale, LocalVariable Source, LocalVariable Index, LocalVariable Pointer,
        TypeAnalysisContext Element, List<FieldReference> SourceLeaves);

    private Flow Build(string primitive = "int", bool nestedTarget = false, bool nestedSource = false, bool sourceValue = false,
        bool partial = false, bool reverse = false, bool zero = false, bool mutate = false, bool wideIndex = false)
    {
        var types = _app.SystemTypes;
        var scalar = primitive switch { "uint" => types.SystemUInt32Type, "long" => types.SystemInt64Type, "ulong" => types.SystemUInt64Type, "float" => types.SystemSingleType, "double" => types.SystemDoubleType, _ => types.SystemInt32Type };
        GenericInstanceTypeAnalysisContext Shape(string name, bool value, params (string, TypeAnalysisContext)[] fields)
        {
            var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", name,
                value ? types.SystemValueTypeType : types.SystemObjectType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            foreach (var (field, type) in fields) definition.InjectFieldContext(field, type, FieldAttributes.Public);
            return new(definition, []);
        }
        var pair = Shape("CounterPair", true, ("A", scalar), ("B", scalar));
        var element = nestedTarget
            ? Shape("ArrayRecord", true, ("Tag", types.SystemStringType), ("First", pair), ("Second", pair), ("Unused", types.SystemInt32Type), ("Last", scalar))
            : Shape("ArrayRecord", true, ("Tag", types.SystemStringType), ("Unused", types.SystemInt32Type), ("A", scalar), ("B", scalar), ("C", scalar), ("D", scalar), ("Last", scalar));
        var sourceType = nestedSource
            ? Shape("SourceRecord", sourceValue, ("First", pair), ("Second", pair), ("Last", scalar))
            : Shape("SourceRecord", sourceValue, ("A", scalar), ("B", scalar), ("C", scalar), ("D", scalar), ("Last", scalar));
        TypeAnalysisContext sourceParameter = sourceValue ? new ByRefTypeAnalysisContext(sourceType) : sourceType;
        var arrayType = new SzArrayTypeAnalysisContext(element);
        var array = L("array", arrayType); var index = L("index", wideIndex ? types.SystemInt64Type : types.SystemInt32Type);
        var source = L("source", sourceParameter); var tag = L("tag", types.SystemStringType); var unused = L("unused", types.SystemInt32Type);
        var replacement = L("replacement", scalar); var length = L("length", types.SystemInt32Type); var flag = L("flag", types.SystemBooleanType);
        var bytes = L("bytes", types.SystemInt64Type); var pointer = L("pointer");
        var method = ((InjectedTypeAnalysisContext)element.GenericType).InjectMethodContext("Store", arrayType,
            MethodAttributes.Public | MethodAttributes.Static, arrayType, index.Type!, sourceParameter, tag.Type!, unused.Type!, scalar);
        var compare = new Instruction(2, OpCode.CheckLessUnsigned, flag, index, length) { IntegerComparisonWidth = wideIndex ? 64 : 32 };
        var guard = new Block { Instructions = [new(1, OpCode.Move, length, new ArrayLength(array)), compare] };
        var scale = new Instruction(4, OpCode.Multiply, bytes, index, new Immediate(32)) { IntegerArithmeticWidth = 64 };
        var body = new Block { Instructions = [scale, new(5, OpCode.Add, pointer, array, bytes) { IntegerArithmeticWidth = 64 }] };
        var sourceLayout = GenericInstanceFieldLayout.Layout(sourceType, 8).ToArray();
        var sourceLeaves = sourceLayout.Select(f => new FieldReference(f.Field, source, (int)f.Offset)).ToList();
        List<Instruction> loads = []; List<LocalVariable> lanes = [];
        for (var i = 0; i < 3; i++)
        {
            var f = sourceLayout[nestedSource ? i : i * 2];
            var lane = L("lane" + i, scalar); lanes.Add(lane);
            loads.Add(new(10 + i, OpCode.Move, lane, new FieldReference(f.Field, source, (int)f.Offset)) { MemoryAccessSize = i == 2 ? 4 : 8 });
        }
        body.Instructions.AddRange(loads);
        if (mutate) body.Instructions.Add(new(20, OpCode.Move, sourceLeaves[1], replacement));
        List<Instruction> stores = [
            new(30, OpCode.Move, new MemoryOperand(pointer, addend: 32), zero ? new Immediate(0) : tag) { MemoryAccessSize = 8 },
            new(31, OpCode.Move, new MemoryOperand(pointer, addend: nestedTarget ? 56 : 40), zero ? new Immediate(0) : unused) { MemoryAccessSize = 4 },
            new(32, OpCode.Move, new MemoryOperand(pointer, addend: nestedTarget ? 40 : 44), zero ? new Immediate(0) : lanes[0]) { MemoryAccessSize = 8 },
            new(33, OpCode.Move, new MemoryOperand(pointer, addend: nestedTarget ? 48 : 52), zero ? new Immediate(0) : lanes[1]) { MemoryAccessSize = 8 },
            new(34, OpCode.Move, new MemoryOperand(pointer, addend: 60), zero ? new Immediate(0) : lanes[2]) { MemoryAccessSize = 4 }];
        if (partial) stores = [stores[2]];
        if (reverse) stores.Reverse();
        body.Instructions.AddRange(stores); body.Instructions.Add(new(40, OpCode.Return, array));
        var failure = new Block { Instructions = [new(41, OpCode.Return, array)] };
        guard.Instructions.Add(new(3, OpCode.ConditionalJump, body, flag));
        var cfg = new ISILControlFlowGraph([]); cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, guard, body, failure, cfg.ExitBlock];
        for (var i = 0; i < cfg.Blocks.Count; i++) cfg.Blocks[i].ID = i;
        void Link(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        Link(cfg.EntryBlock, guard); Link(guard, body); Link(guard, failure); Link(body, cfg.ExitBlock); Link(failure, cfg.ExitBlock);
        method.ControlFlowGraph = cfg; method.Locals = [array, index, source, tag, unused, replacement, length, flag, bytes, pointer, ..lanes];
        method.ParameterLocals = [array, index, source, tag, unused, replacement]; method.AnalysisWarnings = [];
        for (var i = 0; i < method.ParameterLocals.Count; i++) method.ParameterLocals[i].Name = method.Parameters[i].ParameterName;
        return new(method, body, loads, stores, compare, scale, source, index, pointer, element, sourceLeaves);
    }

    private static bool Leaf(Type type) => type.IsPrimitive || type == typeof(string);

    [TestCase(false)] [TestCase(true)] [TestCase(false, true)]
    public void WideSnapshotsCanStartAtAValueOrCrossItsNestedFieldBoundary(bool nested, bool simdLane = false)
    {
        var f = Build(nestedSource: nested, sourceValue: true, partial: true, mutate: simdLane);
        var read = f.Loads[0];
        if (nested)
        {
            var first = f.SourceLeaves[0];
            var member = GenericInstanceFieldLayout.Layout(first.Field.FieldType, 8).Single(x => x.Field.Name == "B");
            var pointer = L("nestedAddress", new ByRefTypeAnalysisContext(first.Field.FieldType)); f.Method.Locals.Add(pointer);
            f.Body.Instructions.Insert(f.Body.Instructions.IndexOf(read), new(-1, OpCode.Move, pointer, new AddressOf(first)));
            read.SetOperand(1, new FieldReference(member.Field, pointer, (int)member.Offset));
        }
        else
        {
            var type = ((ByRefTypeAnalysisContext)f.Source.Type!).ElementType;
            f.Source.Type = type; f.Method.Parameters[2].ParameterType = type;
            read.SetOperand(1, f.Source);
        }
        read.NativeMemoryAccess = new(8, 64, false, false, false);
        if (simdLane)
        {
            read.NativeMemoryAccess = null;
            read.NativeMemoryLane = new(16, 8, 8, false);
            f.Stores[0].NativeMemoryLane = new(16, 8, 8, false);
            Assert.That(PackedIntegralLoadRecovery.Run(f.Method), Is.True);
            Assert.That(PackedIntegralLoadRecovery.Run(f.Method), Is.False);
        }
        Assert.That(ArrayFieldStoreRecovery.Run(f.Method), Is.True);
        for (var i = 0; i < 3; i++) DeadCodeEliminator.Run(f.Method);
        LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Store")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        var sourceType = run.GetParameters()[2].ParameterType;
        if (sourceType.IsByRef) sourceType = sourceType.GetElementType()!;
        for (var trial = 0; trial < 30; trial++)
        {
            var values = Array.CreateInstance(element, 3); var pos = 0;
            var original = new object?[] { "keep", 7, 11, 22, 33, 44, 55 };
            for (var i = 0; i < 3; i++) { pos = 0; values.SetValue(Make(element, original, ref pos), i); }
            pos = 0;
            var source = Make(sourceType, new object?[] { 100 + trial, -20 - trial, 300 + trial, 40, 50 }, ref pos);
            run.Invoke(null, [values, 1, source, null, 0, 0]);
            for (var i = 0; i < 3; i++)
            {
                var expected = original.ToArray();
                if (i == 1) { expected[2] = nested ? -20 - trial : 100 + trial; expected[3] = nested ? 300 + trial : -20 - trial; }
                Assert.That(Leaves(values.GetValue(i)), Is.EqualTo(expected));
            }
        }
    }

    [TestCase("ordered")] [TestCase("invalid_lane")] [TestCase("narrow_store")]
    [TestCase("aggregate_consumer")] [TestCase("unchecked")]
    public void ArrayConsumerCannotAuthorizeUnprovedVectorLaneConversion(string mutation)
    {
        var f = Build(sourceValue: true, partial: true);
        var type = ((ByRefTypeAnalysisContext)f.Source.Type!).ElementType;
        f.Source.Type = type; f.Method.Parameters[2].ParameterType = type;
        var read = f.Loads[0]; read.SetOperand(1, f.Source);
        read.NativeMemoryLane = new(16, 8, 8, false);
        var store = f.Stores[0];
        store.NativeMemoryLane = new(16, mutation == "invalid_lane" ? 12 : 8,
            mutation == "narrow_store" ? 4 : 8, mutation == "ordered");
        if (mutation == "narrow_store") store.MemoryAccessSize = 4;
        if (mutation == "unchecked") f.Compare.OpCode = OpCode.Nop;
        if (mutation == "aggregate_consumer")
        {
            var target = ((InjectedTypeAnalysisContext)((GenericInstanceTypeAnalysisContext)f.Element).GenericType).InjectMethodContext("Observe",
                _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, type);
            f.Body.Instructions.Insert(f.Body.Instructions.Count - 1, new(90, OpCode.CallVoid, target, read.Operands[0]));
        }
        var originalType = ((LocalVariable)read.Operands[0]).Type;
        var before = f.Body.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(PackedIntegralLoadRecovery.Run(f.Method), Is.False);
        Assert.That(((LocalVariable)read.Operands[0]).Type, Is.SameAs(originalType));
        Assert.That(f.Body.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }

    [TestCase(false)] [TestCase(true)]
    public void EnclosingRegionNeedsExactMetadataAndCannotOverrunTheParent(bool wrongOffset)
    {
        var f = Build(nestedSource: true, sourceValue: true, partial: true);
        var last = f.SourceLeaves[^1];
        f.Loads[0].SetOperand(1, wrongOffset
            ? new FieldReference(f.SourceLeaves[0].Field, f.Source, 4)
            : last);
        var before = f.Body.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(ArrayFieldStoreRecovery.Run(f.Method), Is.False);
        Assert.That(f.Body.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }

    [TestCase(false, false)] [TestCase(true, false)] [TestCase(false, true)] [TestCase(true, true)]
    public void ComputedIntegerLaneStoresBothFieldsOfACheckedArrayRegion(bool nested, bool unsigned)
    {
        var f = Build(nestedTarget: nested, partial: true);
        foreach (var read in f.Loads) f.Body.Instructions.Remove(read);
        var integer = unsigned ? _app.SystemTypes.SystemUInt64Type : _app.SystemTypes.SystemInt64Type;
        f.Method.Parameters[5].ParameterType = integer; f.Method.ParameterLocals[5].Type = integer;
        var store = f.Stores[0]; store.SetOperand(1, f.Method.ParameterLocals[5]);
        store.NativeMemoryAccess = new(8, 64, false, false, false);
        Assert.That(ArrayFieldStoreRecovery.Run(f.Method), Is.True);
        Assert.That(ArrayFieldStoreRecovery.Run(f.Method), Is.False);
        SsaSimplifier.Run(f.Method); DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Store")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        var random = new Random(6349);
        for (var trial = 0; trial < 1000; trial++)
        {
            var values = Array.CreateInstance(element, 3);
            var at = 0;
            var initial = nested ? new object?[] { "keep", 11, 22, 33, 44, 55, 66 }
                : new object?[] { "keep", 55, 11, 22, 33, 44, 66 };
            for (var n = 0; n < 3; n++) { at = 0; values.SetValue(Make(element, initial, ref at), n); }
            var lo = (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1);
            var hi = (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1);
            var bits = (ulong)(uint)lo | (ulong)(uint)hi << 32;
            var index = trial % 5 - 1; // invalid indices must keep the original guard behavior
            run.Invoke(null, [values, index, null, null, 0, unsigned ? (object)bits : unchecked((long)bits)]);
            for (var n = 0; n < 3; n++)
            {
                var expected = initial.ToArray();
                if (n == index) { expected[nested ? 1 : 2] = lo; expected[nested ? 2 : 3] = hi; }
                Assert.That(Leaves(values.GetValue(n)), Is.EqualTo(expected));
            }
        }
    }

    private Flow FloatingBitsFlow(bool wide, int width, long bits)
    {
        var f = Build(primitive: wide ? "double" : "float", partial: true);
        foreach (var read in f.Loads) f.Body.Instructions.Remove(read);
        var offset = GenericInstanceFieldLayout.Layout(f.Element, 8).Single(x => x.Field.Name == "A").Offset;
        f.Scale.SetOperand(2, new Immediate(Cpp2IL.Core.Utils.TypeSizes.UnboxedSize(f.Element, 8)));
        var packed = L("packed", _app.SystemTypes.SystemInt64Type);
        f.Method.Locals.Add(packed);
        var store = f.Stores[0];
        f.Body.Instructions.Insert(f.Body.Instructions.IndexOf(store),
            new(-1, OpCode.Move, packed, new Immediate(bits)) { IntegerMoveWidth = width * 8 });
        store.SetOperands(new MemoryOperand(f.Pointer, addend: 32 + offset), packed);
        store.MemoryAccessSize = width;
        store.NativeMemoryAccess = new(width, width * 8, false, false, false);
        return f;
    }

    [TestCase(false, 4)] [TestCase(false, 8)] [TestCase(true, 8)]
    [TestCase(false, 4, true)] [TestCase(false, 8, true)] [TestCase(true, 8, true)]
    public void GpConstantsIntoFloatingFieldsPreserveBitsAndNeighbouringElements(bool wide, int width, bool floatingRegister = false)
    {
        var patterns = wide
            ? new[] { 0x3FF0000000000000L, long.MinValue, 0x7FF8000000001234L, -1L }
            : new[] { 0x400000003F800000L, unchecked((long)0x8000000080000000UL), 0x7FC012347FC05678L, -1L };
        foreach (var bits in patterns)
        {
            var f = FloatingBitsFlow(wide, width, bits);
            if (floatingRegister)
            {
                var store = f.Stores[0];
                var source = (LocalVariable)store.Operands[1];
                source.Type = width == 8 ? _app.SystemTypes.SystemDoubleType : _app.SystemTypes.SystemSingleType;
                var move = f.Body.Instructions.Single(i => ReferenceEquals(i.Destination, source));
                move.IntegerMoveWidth = 0; move.FloatingMoveWidth = width * 8;
                move.SetOperand(1, width == 8 ? new DoubleLiteral(BitConverter.Int64BitsToDouble(bits))
                    : new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)bits))));
                store.NativeMemoryAccess = new(width, width * 8, false, true, false);
            }
            Assert.That(ArrayFieldStoreRecovery.Run(f.Method), Is.True);
            Assert.That(ArrayFieldStoreRecovery.Run(f.Method), Is.False);
            for (var pass = 0; pass < 3; pass++) DeadCodeEliminator.Run(f.Method);
            LocalVariables.RemoveUnused(f.Method);
            var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Store")!;
            var element = run.GetParameters()[0].ParameterType.GetElementType()!;
            object Number(int n) => wide ? (object)(double)n : (float)n;
            long Raw(object value) => value is double d ? BitConverter.DoubleToInt64Bits(d) : BitConverter.SingleToInt32Bits((float)value);
            for (var index = -1; index <= 3; index++)
            {
                var values = Array.CreateInstance(element, 3);
                for (var n = 0; n < 3; n++)
                {
                    var value = Activator.CreateInstance(element)!;
                    foreach (var name in new[] { "A", "B", "C" }) element.GetField(name)!.SetValue(value, Number(17 + n));
                    values.SetValue(value, n);
                }
                run.Invoke(null, [values, index, null, null, 0, Number(0)]);
                for (var n = 0; n < 3; n++)
                {
                    var value = values.GetValue(n)!;
                    Assert.That(Raw(element.GetField("A")!.GetValue(value)!), Is.EqualTo(n == index ? wide ? bits : unchecked((int)bits) : Raw(Number(17 + n))));
                    Assert.That(Raw(element.GetField("B")!.GetValue(value)!), Is.EqualTo(n == index && !wide && width == 8 ? unchecked((int)((ulong)bits >> 32)) : Raw(Number(17 + n))));
                    Assert.That(Raw(element.GetField("C")!.GetValue(value)!), Is.EqualTo(Raw(Number(17 + n))));
                }
            }
        }
    }

    [TestCase("numeric_conversion")] [TestCase("wrong_move_width")] [TestCase("integer_source")]
    [TestCase("ordered")] [TestCase("signed")] [TestCase("unknown_access")]
    [TestCase("wrong_source_type")] [TestCase("different_array_bound")]
    public void FpPackedConstantRequiresBitPreservingDefinitionAndStore(string kind)
    {
        var f = FloatingBitsFlow(false, 8, 0);
        var store = f.Stores[0]; var source = (LocalVariable)store.Operands[1];
        source.Type = _app.SystemTypes.SystemDoubleType;
        var move = f.Body.Instructions.Single(i => ReferenceEquals(i.Destination, source));
        move.IntegerMoveWidth = 0; move.FloatingMoveWidth = 64;
        move.SetOperand(1, new DoubleLiteral(BitConverter.Int64BitsToDouble(0x400000003F800000L)));
        store.NativeMemoryAccess = new(8, 64, false, true, false);
        switch (kind)
        {
            case "numeric_conversion": move.OpCode = OpCode.Convert; move.SetOperands(source, source.Type!, new Immediate(123)); break;
            case "wrong_move_width": move.FloatingMoveWidth = 32; break;
            case "integer_source": move.SetOperand(1, new Immediate(0x400000003F800000L)); break;
            case "ordered": store.NativeMemoryAccess = new(8, 64, false, true, true); break;
            case "signed": store.NativeMemoryAccess = new(8, 64, true, true, false); break;
            case "unknown_access": store.NativeMemoryAccess = null; break;
            case "wrong_source_type": source.Type = _app.SystemTypes.SystemSingleType; break;
            case "different_array_bound": f.Compare.SetOperand(1, new Immediate(1)); break;
        }
        Assert.That(ArrayFieldStoreRecovery.Run(f.Method), Is.False);
        Assert.That(store.Operands[0], Is.TypeOf<MemoryOperand>());
    }

    [TestCase("unknown")] [TestCase("floating")] [TestCase("signed")] [TestCase("ordered")]
    [TestCase("wrong_register")] [TestCase("partial")] [TestCase("wrong_bound")]
    public void FloatingConstantStoresRequireExactGpAndRangeEvidence(string kind)
    {
        var f = FloatingBitsFlow(false, 4, 0x3F800000);
        var store = f.Stores[0];
        store.NativeMemoryAccess = kind switch
        {
            "unknown" => null, "floating" => new(4, 32, false, true, false),
            "signed" => new(4, 32, true, false, false), "ordered" => new(4, 32, false, false, true),
            "wrong_register" => new(4, 64, false, false, false), _ => store.NativeMemoryAccess
        };
        if (kind == "partial") { store.MemoryAccessSize = 2; store.NativeMemoryAccess = new(2, 32, false, false, false); }
        if (kind == "wrong_bound") f.Compare.SetOperand(1, new Immediate(1));
        Assert.That(ArrayFieldStoreRecovery.Run(f.Method), Is.False);
        Assert.That(store.Operands[0], Is.TypeOf<MemoryOperand>());
    }

    [TestCase(1, 32, 0x0000000100000001L)]
    [TestCase(5, 64, unchecked((long)0x800000007FFFFFFFUL))]
    [TestCase(2, 32, -1L)]
    [TestCase(3, 0, 0x0000000B00000007L)]
    public void ConstantByteAddressesAndPackedStoresPreserveEveryField(int elementIndex, int addressWidth, long bits)
    {
        var f = Build(partial: true);
        foreach (var read in f.Loads) f.Body.Instructions.Remove(read);
        var array = f.Method.ParameterLocals[0];
        var field = GenericInstanceFieldLayout.Layout(f.Element, 8).Single(x => x.Field.Name == "A");
        var size = Cpp2IL.Core.Utils.TypeSizes.UnboxedSize(f.Element, 8);
        var address = L("byteDisplacement"); var packed = L("packed");
        f.Method.Locals.AddRange([address, packed]);
        f.Compare.SetOperand(1, new Immediate(elementIndex));
        f.Body.Instructions.InsertRange(0, [
            new(-1, OpCode.Move, address, new Immediate(32 + size * elementIndex + field.Offset)) { IntegerMoveWidth = addressWidth },
            new(-1, OpCode.Move, packed, new Immediate(bits)) { IntegerMoveWidth = 64 }]);
        var store = f.Stores[0]; store.SetOperands(new MemoryOperand(array, address, 0, 1), packed);
        store.MemoryAccessSize = 8; store.NativeMemoryAccess = new(8, 64, false, true, false);
        // Legacy array recovery must not truncate a raw lane just because its register is untyped.
        ArrayRecovery.Run(f.Method);
        Assert.That(store.Operands[0], Is.TypeOf<MemoryOperand>());
        Assert.That(ArrayFieldStoreRecovery.Run(f.Method), Is.True);
        for (var i = 0; i < 3; i++) DeadCodeEliminator.Run(f.Method);
        LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Store")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        foreach (var length in new[] { elementIndex, elementIndex + 1, elementIndex + 3 })
        {
            var values = Array.CreateInstance(element, length);
            for (var n = 0; n < length; n++)
            {
                var value = Activator.CreateInstance(element)!;
                element.GetField("A")!.SetValue(value, 31); element.GetField("B")!.SetValue(value, 47);
                element.GetField("C")!.SetValue(value, 59); values.SetValue(value, n);
            }
            run.Invoke(null, [values, 0, null, null, 0, 0]);
            for (var n = 0; n < length; n++)
            {
                Assert.That(element.GetField("A")!.GetValue(values.GetValue(n)), Is.EqualTo(n == elementIndex ? unchecked((int)bits) : 31));
                Assert.That(element.GetField("B")!.GetValue(values.GetValue(n)), Is.EqualTo(n == elementIndex ? unchecked((int)((ulong)bits >> 32)) : 47));
                Assert.That(element.GetField("C")!.GetValue(values.GetValue(n)), Is.EqualTo(59));
            }
        }
    }

    [TestCase("wrong_bound")] [TestCase("changed_offset")] [TestCase("ordered")]
    [TestCase("reference_bits")]
    public void ConstantStoresRequireRangeAndRepresentationEvidence(string kind)
    {
        var f = Build(partial: true);
        var array = f.Method.ParameterLocals[0]; var displacement = L("displacement");
        var fieldOffset = kind == "reference_bits" ? 0 : 12;
        f.Method.Locals.Add(displacement);
        f.Compare.SetOperand(1, new Immediate(kind == "wrong_bound" ? 1 : 2));
        f.Body.Instructions.Insert(0, new(-1, OpCode.Move, displacement, new Immediate(32 + 2 * 32 + fieldOffset)) { IntegerMoveWidth = 32 });
        var store = f.Stores[0]; store.SetOperands(new MemoryOperand(array, displacement, 0, 1), new Immediate(0x100000001));
        store.NativeMemoryAccess = new(8, 64, false, false, kind == "ordered");
        if (kind == "changed_offset") f.Body.Instructions.Insert(f.Body.Instructions.IndexOf(store), new(-1, OpCode.Move, displacement, new Immediate(0)) { IntegerMoveWidth = 32 });
        Assert.That(ArrayFieldStoreRecovery.Run(f.Method), Is.False);
        Assert.That(store.Operands[0], Is.TypeOf<MemoryOperand>());
    }
    private static object? Make(Type type, object?[] values, ref int at)
    {
        if (Leaf(type)) return values[at++];
        var instance = Activator.CreateInstance(type)!;
        foreach (var field in type.GetFields()) field.SetValue(instance, Make(field.FieldType, values, ref at));
        return instance;
    }
    private static IEnumerable<object?> Leaves(object? value) => value == null || Leaf(value.GetType()) ? [value]
        : value.GetType().GetFields().SelectMany(f => Leaves(f.GetValue(value)));
    private static object? Bits(object? value) => value is float f ? BitConverter.SingleToInt32Bits(f) : value;

    private Flow IntegerBitsFlow(bool wide, bool unsignedTarget, bool nested)
    {
        var flow=Build(wide?unsignedTarget?"ulong":"long":unsignedTarget?"uint":"int",nestedTarget:nested);
        var t=_app.SystemTypes;var sourceType=wide?unsignedTarget?t.SystemInt64Type:t.SystemUInt64Type:unsignedTarget?t.SystemInt32Type:t.SystemUInt32Type;
        flow.Method.Parameters[5].ParameterType=sourceType;flow.Method.ParameterLocals[5].Type=sourceType;
        var store=flow.Stores[^1];foreach(var instruction in flow.Loads.Concat(flow.Stores.Take(flow.Stores.Count-1)))flow.Body.Instructions.Remove(instruction);
        flow.Stores.Clear();flow.Stores.Add(store);flow.Loads.Clear();
        var layout=GenericInstanceFieldLayout.Layout(flow.Element,8).ToArray();var last=layout.Single(f=>f.Field.Name=="Last");
        flow.Scale.SetOperand(2,new Immediate(Cpp2IL.Core.Utils.TypeSizes.UnboxedSize(flow.Element,8)));
        store.SetOperands(new MemoryOperand(flow.Pointer,addend:32+last.Offset),flow.Method.ParameterLocals[5]);
        store.MemoryAccessSize=wide?8:4;store.NativeMemoryAccess=new(wide?8:4,wide?64:32,false,false,false);
        return flow;
    }

    [Test,Combinatorial]
    public void ExactSignedUnsignedFieldStoresPreserveAllBitsAndOtherElements([Values]bool wide,[Values]bool unsignedTarget,[Values]bool nested)
    {
        var flow=IntegerBitsFlow(wide,unsignedTarget,nested);Assert.That(ArrayFieldStoreRecovery.Run(flow.Method),Is.True);
        Assert.That(flow.Stores[0].Operands[0],Is.TypeOf<FieldReference>());Assert.That(ArrayFieldStoreRecovery.Run(flow.Method),Is.False);
        DeadCodeEliminator.Run(flow.Method);LocalVariables.RemoveUnused(flow.Method);
        var run=new AggregateExecutionHarness(_app).Emit(flow.Method).GetMethod("Store")!;var element=run.GetParameters()[0].ParameterType.GetElementType()!;var last=element.GetField("Last")!;
        var random=new Random(396);var bytes=new byte[8];
        object Destination(ulong bits)=>wide?unsignedTarget?(object)bits:unchecked((long)bits):unsignedTarget?(object)(uint)bits:unchecked((int)bits);
        object Source(ulong bits)=>wide?unsignedTarget?(object)unchecked((long)bits):bits:unsignedTarget?(object)unchecked((int)bits):(uint)bits;
        for(var trial=0;trial<1000;trial++)
        {
            random.NextBytes(bytes);var bits=trial%17==0?ulong.MaxValue:BitConverter.ToUInt64(bytes);var index=trial%7-2;
            var array=Array.CreateInstance(element,3);var before=new object?[3][];
            for(var n=0;n<3;n++){var value=Activator.CreateInstance(element)!;last.SetValue(value,Destination((ulong)(n+111)));array.SetValue(value,n);before[n]=Leaves(value).ToArray();}
            Assert.That(run.Invoke(null,[array,index,null,null,13,Source(bits)]),Is.SameAs(array));
            for(var n=0;n<3;n++){if(n==index)before[n][^1]=Destination(bits);Assert.That(Leaves(array.GetValue(n)),Is.EqualTo(before[n]),$"{wide}/{unsignedTarget}/{nested}/{trial}/{n}");}
        }
    }

    [TestCase("unknown_native")] [TestCase("wrong_width")] [TestCase("wrong_register")] [TestCase("floating")]
    [TestCase("ordered")] [TestCase("signed")] [TestCase("partial")]
    public void SignedUnsignedFieldsRequireAnExactOrdinaryGpStore(string kind)
    {
        var flow=IntegerBitsFlow(false,false,false);var store=flow.Stores[0];
        store.NativeMemoryAccess=kind switch{"unknown_native"=>null,"wrong_width"=>new(8,64,false,false,false),"wrong_register"=>new(4,64,false,false,false),"floating"=>new(4,32,false,true,false),"ordered"=>new(4,32,false,false,true),"signed"=>new(4,32,true,false,false),_=>store.NativeMemoryAccess};
        if(kind=="partial")store.MemoryAccessSize=2;
        var before=flow.Method.ControlFlowGraph!.Instructions.Select(i=>i.ToString()).ToArray();var locals=flow.Method.Locals.ToArray();
        Assert.That(ArrayFieldStoreRecovery.Run(flow.Method),Is.False);Assert.That(flow.Method.ControlFlowGraph.Instructions.Select(i=>i.ToString()),Is.EqualTo(before));Assert.That(flow.Method.Locals,Is.EqualTo(locals));
    }

    [TestCase("int", false, false, false, false, false, false, false)]
    [TestCase("uint", false, false, false, false, true, false, false)]
    [TestCase("float", false, false, false, false, false, false, false)]
    [TestCase("int", true, false, false, false, true, false, false)]
    [TestCase("int", false, true, false, false, false, false, false)]
    [TestCase("int", true, true, false, false, false, false, false)]
    [TestCase("int", false, false, true, false, false, false, false)]
    [TestCase("int", false, false, false, true, false, false, false)]
    [TestCase("float", true, true, false, true, false, false, false)]
    [TestCase("int", false, false, false, false, false, true, false)]
    [TestCase("float", true, false, false, false, false, true, false)]
    [TestCase("int", false, false, false, false, false, false, true)]
    public void ExecutedFieldRegionsPreserveBitsSnapshotsAndUntouchedStorage(string primitive, bool nestedTarget, bool nestedSource,
        bool sourceValue, bool partial, bool reverse, bool zero, bool wideIndex)
    {
        var flow = Build(primitive, nestedTarget, nestedSource, sourceValue, partial, reverse, zero, mutate: !nestedSource, wideIndex: wideIndex);
        Assert.That(ArrayFieldStoreRecovery.Run(flow.Method), Is.True);
        Assert.That(flow.Stores.All(s => s.Operands[0] is FieldReference && s.MemoryAccessSize == 0), Is.True);
        Assert.That(ArrayFieldStoreRecovery.Run(flow.Method), Is.False);
        DeadCodeEliminator.Run(flow.Method); LocalVariables.RemoveUnused(flow.Method);
        var run = new AggregateExecutionHarness(_app).Emit(flow.Method).GetMethod("Store")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        var sourceType = run.GetParameters()[2].ParameterType; if (sourceType.IsByRef) sourceType = sourceType.GetElementType()!;
        var random = new Random(317);
        object Number(int iteration)
        {
            var bits = (iteration % 13) switch { 0 => int.MinValue, 1 => int.MaxValue, 2 => -1, 3 => 0x7FC00001, _ => (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1) };
            return primitive switch { "float" => (object)BitConverter.Int32BitsToSingle(bits), "uint" => (uint)bits, _ => bits };
        }
        object?[] Ordered(object?[] values) => nestedTarget ? [values[0], values[2], values[3], values[4], values[5], values[1], values[6]] : values;
        for (var trial = 0; trial < 1000; trial++)
        {
            var array = Array.CreateInstance(element, 4); var expected = new List<object?[]>();
            for (var i = 0; i < 4; i++)
            {
                object?[] values = Ordered([new string('o', i + 1), 100 + i, ..Enumerable.Range(0, 5).Select(n => Number(trial + n))]); expected.Add(values);
                var at = 0; array.SetValue(Make(element, values, ref at), i);
            }
            var incoming = Enumerable.Range(0, 5).Select(n => (object?)Number(trial + n)).ToArray(); var pos = 0;
            var source = Make(sourceType, incoming, ref pos); var replacement = Number(trial + 5); var tag = trial % 5 == 0 ? null : new string('t', trial % 9 + 1);
            long index = trial % 9 - 2; if (wideIndex && trial % 7 == 0) index += 1L << 32;
            if ((ulong)index < 4)
            {
                object? scalarZero = primitive switch { "float" => (object)0f, "uint" => 0u, _ => 0 };
                var next = Ordered(zero ? new object?[] { null, 0, scalarZero, scalarZero, scalarZero, scalarZero, scalarZero } : [tag, trial, ..incoming]);
                var firstCounter = nestedTarget ? 1 : 2;
                if (partial) { expected[(int)index][firstCounter] = next[firstCounter]; expected[(int)index][firstCounter + 1] = next[firstCounter + 1]; }
                else expected[(int)index] = next;
            }
            object indexArgument = wideIndex ? (object)index : (int)index;
            object?[] arguments = [array, indexArgument, source, tag, trial, replacement];
            Assert.That(run.Invoke(null, arguments), Is.SameAs(array));
            for (var i = 0; i < 4; i++)
            {
                var actual = Leaves(array.GetValue(i)).ToArray();
                Assert.That(actual.Select(Bits), Is.EqualTo(expected[i].Select(Bits)));
                Assert.That(actual[0], Is.SameAs(expected[i][0]));
            }
            if (!nestedSource && (ulong)index < 4) incoming[1] = replacement;
            Assert.That(Leaves(arguments[2]).Select(Bits), Is.EqualTo(incoming.Select(Bits)));
        }
        if (!zero && !sourceValue)
        {
            var array = Array.CreateInstance(element, 4); object Index(int n) => wideIndex ? (object)(long)n : n;
            object zeroArg = primitive switch { "float" => (object)0f, "uint" => 0u, _ => 0 };
            Assert.That(run.Invoke(null, [array, Index(-1), null, null, 0, zeroArg]), Is.SameAs(array));
            Assert.That(() => run.Invoke(null, [array, Index(0), null, null, 0, zeroArg]),
                Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
            Assert.That(() => run.Invoke(null, [null, Index(-1), null, null, 0, zeroArg]),
                Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
        }
    }

    [TestCase("ordered_load")] [TestCase("ordered_store")] [TestCase("read_width")] [TestCase("unknown_read_width")]
    [TestCase("unknown_store_width")] [TestCase("descriptor_width")] [TestCase("source_layout")] [TestCase("wrong_field")]
    [TestCase("wrong_type")] [TestCase("partial_field")] [TestCase("padding")] [TestCase("explicit_layout")]
    [TestCase("wrong_stride")] [TestCase("unknown_stride")] [TestCase("signed_guard")] [TestCase("unknown_guard")]
    [TestCase("wide_index_narrow_guard")] [TestCase("different_array")] [TestCase("late_read")] [TestCase("multiple_definitions")]
    [TestCase("escaped_lane")] [TestCase("unknown_source")] [TestCase("nonzero_immediate")]
    public void AmbiguousRegionsRemainUnchangedWithoutAddingCaptures(string kind)
    {
        var flow = Build(partial: true, wideIndex: kind == "wide_index_narrow_guard"); var store = flow.Stores[0]; var load = flow.Loads[0];
        var first = flow.Body.Instructions.IndexOf(store); var memory = (MemoryOperand)store.Operands[0];
        switch (kind)
        {
            case "ordered_load": load.NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "ordered_store": store.NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "read_width": load.MemoryAccessSize = 4; break;
            case "unknown_read_width": load.MemoryAccessSize = 0; break;
            case "unknown_store_width": store.MemoryAccessSize = 0; break;
            case "descriptor_width": load.NativeMemoryAccess = new(4, 32, false, false, false); break;
            case "source_layout":
                ((GenericInstanceTypeAnalysisContext)flow.Source.Type!).GenericType.Fields[1].FieldType = _app.SystemTypes.SystemInt64Type;
                // Build queried the original layout before this test changes the metadata definition.
                Cpp2IL.Core.Model.TypeMemoryLayoutIndex.GetOrCreate(_app).Clear();
                break;
            case "wrong_field": load.SetOperand(1, new FieldReference(flow.SourceLeaves[1].Field, flow.Source, flow.SourceLeaves[0].Offset)); break;
            case "wrong_type": ((GenericInstanceTypeAnalysisContext)flow.Element).GenericType.Fields[3].FieldType = _app.SystemTypes.SystemSingleType; break;
            case "partial_field": memory.Addend++; store.SetOperand(0, memory); break;
            case "padding": ((GenericInstanceTypeAnalysisContext)flow.Element).GenericType.Fields[3].FieldType = _app.SystemTypes.SystemInt64Type; break;
            case "explicit_layout": ((GenericInstanceTypeAnalysisContext)flow.Element).GenericType.Attributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout; break;
            case "wrong_stride": flow.Scale.SetOperand(2, new Immediate(24)); break;
            case "unknown_stride": flow.Scale.IntegerArithmeticWidth = 0; break;
            case "signed_guard": flow.Compare.OpCode = OpCode.CheckLess; break;
            case "unknown_guard": flow.Compare.IntegerComparisonWidth = 0; break;
            case "wide_index_narrow_guard": flow.Compare.IntegerComparisonWidth = 32; break;
            case "different_array": flow.Method.ControlFlowGraph!.Blocks[1].Instructions[0].SetOperand(1, new ArrayLength(L("other", flow.Method.ParameterLocals[0].Type))); break;
            case "late_read": flow.Body.Instructions.Remove(load); flow.Body.Instructions.Insert(first, load); break;
            case "multiple_definitions": flow.Body.Instructions.Insert(first, new(25, OpCode.Move, load.Operands[0], new Immediate(0))); break;
            case "escaped_lane": flow.Body.Instructions.Insert(first, new(25, OpCode.CallVoid, new Immediate(9), new AddressOf(load.Operands[0]))); break;
            case "unknown_source": flow.Source.Type = null; break;
            case "nonzero_immediate":
                // Integer bit patterns are now recoverable, but nonzero reference bits are not.
                store.SetOperands(new MemoryOperand(flow.Pointer, addend: 32), new Immediate(1)); break;
        }
        var before = flow.Method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray(); var locals = flow.Method.Locals.ToArray();
        Assert.That(ArrayFieldStoreRecovery.Run(flow.Method), Is.False);
        Assert.That(flow.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
        Assert.That(flow.Method.Locals, Is.EqualTo(locals));
    }

    [Test]
    public void ZeroingNestedStorageDoesNotGuessPaddingCoverage()
    {
        var flow = Build(nestedTarget: true, partial: true, zero: true);
        var definition = ((GenericInstanceTypeAnalysisContext)flow.Element).GenericType;
        var pair = (GenericInstanceTypeAnalysisContext)definition.Fields[1].FieldType;
        pair.GenericType.Fields[1].FieldType = _app.SystemTypes.SystemInt16Type; // 4 + 2 bytes, rounded to 8: two bytes unaccounted for.
        var before = flow.Stores[0].ToString(); var locals = flow.Method.Locals.Count;
        Assert.That(ArrayFieldStoreRecovery.Run(flow.Method), Is.False);
        Assert.That(flow.Stores[0].ToString(), Is.EqualTo(before));
        Assert.That(flow.Method.Locals.Count, Is.EqualTo(locals));
    }

    [Test]
    public void NativePointerFieldsAreNotTreatedAsManagedReferences()
    {
        var flow = Build(zero: true);
        foreach (var instruction in flow.Stores.Skip(1)) flow.Body.Instructions.Remove(instruction);
        ((GenericInstanceTypeAnalysisContext)flow.Element).GenericType.Fields[0].FieldType = new PointerTypeAnalysisContext(_app.SystemTypes.SystemInt32Type);
        var before = flow.Stores[0].ToString();
        Assert.That(ArrayFieldStoreRecovery.Run(flow.Method), Is.False);
        Assert.That(flow.Stores[0].ToString(), Is.EqualTo(before));
    }
}
