using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class LocalValueDeadStoreTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private sealed record Flow(MethodAnalysisContext Method, LocalVariable First, LocalVariable Second,
        Instruction FirstWrite, Instruction SecondWrite, Instruction Return);

    private Flow Build(bool observed, bool frame)
    {
        var t = _app.SystemTypes;
        GenericInstanceTypeAnalysisContext Shape(string name, params (string, TypeAnalysisContext)[] fields)
        {
            var d = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", name + Guid.NewGuid().ToString("N"),
                t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            foreach (var (n, type) in fields) d.InjectFieldContext(n, type, FieldAttributes.Public);
            return new(d, []);
        }
        var pair = Shape("Pair", ("A", t.SystemInt32Type), ("B", t.SystemInt32Type));
        var record = Shape("Record", ("First", pair), ("Second", pair), ("Last", t.SystemInt32Type));
        var method = ((InjectedTypeAnalysisContext)record.GenericType).InjectMethodContext("Run", record,
            MethodAttributes.Public | MethodAttributes.Static, record, t.SystemInt32Type, t.SystemInt32Type);
        var p = method.Parameters.Select((x, i) => new LocalVariable(x.ParameterName, new(null, "P" + i), x.ParameterType) { ParameterIndex = i }).ToArray();
        var first = new LocalVariable("first", new(null, frame ? "stack_-80_v1" : "FIRST"), record);
        var second = new LocalVariable("second", new(null, frame ? "stack_-40_v1" : "SECOND"), record);
        var a = new LocalVariable("a", new(null, "A"), new ByRefTypeAnalysisContext(pair));
        var b = new LocalVariable("b", new(null, "B"), new ByRefTypeAnalysisContext(pair));
        FieldReference F(TypeAnalysisContext owner, LocalVariable local, string name)
        { var f = GenericInstanceFieldLayout.Layout(owner, 8).Single(x => x.Field.Name == name); return new(f.Field, local, (int)f.Offset); }
        var firstWrite = new Instruction(2, OpCode.Move, F(pair, a, "B"), p[1]);
        var secondWrite = new Instruction(5, OpCode.Move, F(pair, b, "B"), p[2]);
        var ret = new Instruction(6, OpCode.Return, observed ? second : p[0]);
        method.ControlFlowGraph = new([
            new(0, OpCode.Move, first, p[0]), new(1, OpCode.Move, a, new AddressOf(F(record, first, "First"))), firstWrite,
            new(3, OpCode.Move, second, first), new(4, OpCode.Move, b, new AddressOf(F(record, second, "Second"))), secondWrite, ret]);
        method.ParameterLocals = [..p]; method.Locals = [..p, first, second, a, b]; method.AnalysisWarnings = [];
        return new(method, first, second, firstWrite, secondWrite, ret);
    }

    [Test, Combinatorial]
    public void ValueCopyChainsAreRetiredOnlyWhenUnobserved([Values] bool observed, [Values] bool frame)
    {
        var f = Build(observed, frame);
        var instructions = f.Method.ControlFlowGraph!.Instructions.ToArray();
        var before = instructions.Select(i => i.ToString()).ToArray();
        Assert.That(new LocalValueFieldStoreDetector(f.Method).Probe().Count, Is.EqualTo(2));
        Assert.That(instructions.Select(i => i.ToString()), Is.EqualTo(before), "The detector is read-only.");
        DeadCodeEliminator.RunWithLocalStores(f.Method);
        Assert.That(f.FirstWrite.OpCode, Is.EqualTo(observed ? OpCode.Move : OpCode.Nop));
        Assert.That(f.SecondWrite.OpCode, Is.EqualTo(observed ? OpCode.Move : OpCode.Nop));
        Assert.That(f.Method.ControlFlowGraph.Instructions.ToArray(), Is.EqualTo(instructions), "Keep instruction identities; retire through Nop.");
        LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        for (var n = -3; n <= 3; n++)
        {
            var at = 0; var input = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType, new object[] { 11, 12, 21, 22, 31 }, ref at);
            var actual = run.Invoke(null, [input, n, ~n])!;
            Assert.That(AggregateExecutionHarness.Flatten(actual), Is.EqualTo(observed ? new object[] { 11, n, 21, ~n, 31 } : new object[] { 11, 12, 21, 22, 31 }));
            Assert.That(AggregateExecutionHarness.Flatten(input), Is.EqualTo(new object[] { 11, 12, 21, 22, 31 }));
        }
    }

    [Test, Combinatorial]
    public void LocalFieldToFieldCopiesPreserveObservedValuesAndRetireDeadCopies([Values] bool observed, [Values] bool frame)
    {
        var f = Build(observed, frame);
        f.SecondWrite.SetOperand(1, f.FirstWrite.Operands[0]);
        var instructions = f.Method.ControlFlowGraph!.Instructions.ToArray();
        Assert.That(new LocalValueFieldStoreDetector(f.Method).Probe().ContainsKey(f.SecondWrite), Is.True);
        DeadCodeEliminator.RunWithLocalStores(f.Method);
        Assert.That(f.SecondWrite.OpCode, Is.EqualTo(observed ? OpCode.Move : OpCode.Nop));
        Assert.That(f.Method.ControlFlowGraph.Instructions.ToArray(), Is.EqualTo(instructions));
        LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        foreach (var n in new[] { int.MinValue, -3, 0, 255, 123456, int.MaxValue })
        {
            var at = 0; var input = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType, new object[] { 11, 12, 21, 22, 31 }, ref at);
            var actual = run.Invoke(null, [input, n, ~n])!;
            Assert.That(AggregateExecutionHarness.Flatten(actual), Is.EqualTo(observed ? new object[] { 11, n, 21, n, 31 } : new object[] { 11, 12, 21, 22, 31 }));
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void LaterStackInitializationDoesNotObserveAnOlderValueWhenAllBytesAreOverwritten(bool complete)
    {
        var f = Build(false, true);
        var pair = GenericInstanceFieldLayout.Layout(f.First.Type!, 8).Single(x => x.Field.Name == "First").Type;
        var target = new InjectedMethodAnalysisContext(pair, ".ctor", _app.SystemTypes.SystemVoidType, MethodAttributes.Public,
            [_app.SystemTypes.SystemInt32Type, _app.SystemTypes.SystemInt32Type]);
        var later = new LocalVariable("later", new(null, "stack_-80", 99), pair); f.Method.Locals.Add(later);
        var call = new Instruction(-1, OpCode.CallVoid, target, new AddressOf(later), new Immediate(17), new Immediate(29));
        var block = f.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(f.Return));
        block.Instructions.Insert(block.Instructions.IndexOf(f.Return), call);
        var x0 = new Register(0, "X0"); var x1 = new Register(1, "X1"); var x2 = new Register(2, "X2");
        var body = new System.Collections.Generic.List<Instruction>
        { new(-1, OpCode.Move, new MemoryOperand(x0), x1) { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) } };
        if (complete) body.Add(new(-1, OpCode.Move, new MemoryOperand(x0, addend: 4), x2) { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) });
        body.Add(new(-1, OpCode.Return));
        var before = f.Method.ControlFlowGraph.Instructions.ToArray();
        DeadCodeEliminator.RunWithLocalStores(f.Method, method => ReceiverOnlyCallSummary.Read(method, body, [x0, x1, x2], true));
        Assert.That(f.FirstWrite.OpCode, Is.EqualTo(complete ? OpCode.Nop : OpCode.Move));
        Assert.That(call.OpCode, Is.EqualTo(OpCode.CallVoid));
        Assert.That(f.Method.ControlFlowGraph.Instructions.ToArray(), Is.EqualTo(before));
    }

    [TestCase(false)] [TestCase(true)]
    public void RetiredAddressAliasesNoLongerKeepUnobservedFrameCopiesAlive(bool observed)
    {
        var f = Build(false, true);
        var pointer = new LocalVariable("pointer", new(null, "POINTER"), new ByRefTypeAnalysisContext(f.First.Type!));
        f.Method.Locals.Add(pointer);
        var block = f.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(f.Return));
        var at = block.Instructions.IndexOf(f.Return);
        block.Instructions.Insert(at++, new(-1, OpCode.Move, pointer, new AddressOf(f.First)));
        if (observed)
        {
            var sink = new InjectedMethodAnalysisContext(f.Method.DeclaringType!, "Observe", _app.SystemTypes.SystemVoidType,
                MethodAttributes.Public | MethodAttributes.Static, [pointer.Type!]);
            block.Instructions.Insert(at, new(-1, OpCode.CallVoid, sink, pointer));
        }
        var instructions = f.Method.ControlFlowGraph.Instructions.ToArray();
        DeadCodeEliminator.RunWithLocalStores(f.Method);
        Assert.That(f.FirstWrite.OpCode, Is.EqualTo(observed ? OpCode.Move : OpCode.Nop));
        Assert.That(f.Method.ControlFlowGraph.Instructions.ToArray(), Is.EqualTo(instructions));
    }

    [TestCase(false)] [TestCase(true)]
    public void FieldCopyFromExternalOrUnprovedStorageIsNotALocalDeadStore(bool badOffset)
    {
        var f = Build(false, false);
        var source = (FieldReference)f.FirstWrite.Operands[0];
        if (badOffset) source = new FieldReference(source.Field, source.Local, 3);
        else
        {
            var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "HeapSource" + Guid.NewGuid().ToString("N"), _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
            var field = owner.InjectFieldContext("Value", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
            source = new FieldReference(field, new LocalVariable("heap", new(null, "HEAP"), owner), 16);
        }
        f.SecondWrite.SetOperand(1, source);
        Assert.That(new LocalValueFieldStoreDetector(f.Method).Probe().ContainsKey(f.SecondWrite), Is.False);
        DeadCodeEliminator.RunWithLocalStores(f.Method);
        Assert.That(f.SecondWrite.OpCode, Is.EqualTo(OpCode.Move));
    }

    [TestCase("parameter")] [TestCase("ordered")] [TestCase("wrong_offset")] [TestCase("crosses_end")]
    [TestCase("interior_frame")] [TestCase("escaped_address")] [TestCase("implicit_storage")]
    public void UnprovedOrEscapedStorageWritesRemain(string kind)
    {
        var f = Build(false, true);
        var cfg = f.Method.ControlFlowGraph!; var block = cfg.Blocks.Single(b => b.Instructions.Contains(f.FirstWrite));
        if (kind == "parameter") f.Method.ParameterLocals.Add(f.First);
        if (kind == "ordered") f.FirstWrite.NativeMemoryAccess = new(4, 32, false, false, true);
        if (kind == "wrong_offset")
        {
            var field = (FieldReference)f.FirstWrite.Operands[0];
            f.FirstWrite.SetOperand(0, new FieldReference(field.Field, field.Local, 3));
        }
        if (kind == "crosses_end") f.FirstWrite.MemoryAccessSize = 32;
        if (kind == "implicit_storage") block.Instructions.RemoveAll(i => ReferenceEquals(i.Destination, f.First));
        if (kind == "interior_frame")
        {
            var cell = new LocalVariable("cell", new(null, "stack_-7C_v1"), _app.SystemTypes.SystemInt32Type);
            f.Method.Locals.Add(cell); f.Return.SetOperand(0, cell);
        }
        if (kind == "escaped_address")
        {
            var sink = ((InjectedTypeAnalysisContext)((GenericInstanceTypeAnalysisContext)f.First.Type!).GenericType)
                .InjectMethodContext("Observe", _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, new ByRefTypeAnalysisContext(f.First.Type));
            block.Instructions.Insert(block.Instructions.IndexOf(f.Return), new(-1, OpCode.CallVoid, sink, new AddressOf(f.First)));
        }
        DeadCodeEliminator.RunWithLocalStores(f.Method);
        Assert.That(f.FirstWrite.OpCode, Is.EqualTo(OpCode.Move));
    }

    [TestCase(false)] [TestCase(true)]
    public void AValuePassedToACallKeepsItsFieldWrites(bool byRef)
    {
        var f = Build(false, false);
        var definition = (InjectedTypeAnalysisContext)((GenericInstanceTypeAnalysisContext)f.First.Type!).GenericType;
        var sink = definition.InjectMethodContext("Observe", _app.SystemTypes.SystemVoidType, MethodAttributes.Static,
            byRef ? new ByRefTypeAnalysisContext(f.Second.Type!) : f.Second.Type!);
        var block = f.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(f.Return));
        block.Instructions.Insert(block.Instructions.IndexOf(f.Return), new(-1, OpCode.CallVoid, sink, byRef ? new AddressOf(f.Second) : f.Second));
        DeadCodeEliminator.RunWithLocalStores(f.Method);
        Assert.That(f.FirstWrite.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(f.SecondWrite.OpCode, Is.EqualTo(OpCode.Move));
    }

    [TestCase("array")] [TestCase("heap")] [TestCase("ref_parameter")]
    public void ExternalFieldWritesKeepTheirObservableEffect(string kind)
    {
        var f = Build(false, false); var type = f.First.Type!; var t = _app.SystemTypes;
        var owner = (InjectedTypeAnalysisContext)((GenericInstanceTypeAnalysisContext)type).GenericType;
        var boxDefinition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Box" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        boxDefinition.InjectFieldContext("Value", type, FieldAttributes.Public);
        var box = new GenericInstanceTypeAnalysisContext(boxDefinition, []);
        TypeAnalysisContext parameter = kind == "array" ? new SzArrayTypeAnalysisContext(type) : kind == "heap" ? box : new ByRefTypeAnalysisContext(type);
        var method = owner.InjectMethodContext("Set", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, parameter, t.SystemInt32Type);
        var p = method.Parameters.Select((x, i) => new LocalVariable(x.ParameterName, new(null, "P" + i), x.ParameterType) { ParameterIndex = i }).ToArray();
        var address = new LocalVariable("address", new(null, "ADDRESS"), new ByRefTypeAnalysisContext(type));
        var last = GenericInstanceFieldLayout.Layout(type, 8).Single(x => x.Field.Name == "Last");
        var heap = GenericInstanceFieldLayout.Layout(box, 8).Single();
        IOperand source = kind == "array" ? new AddressOf(new ArrayAccess(p[0], new Immediate(0)))
            : kind == "heap" ? new AddressOf(new FieldReference(heap.Field, p[0], (int)heap.Offset)) : p[0];
        var store = new Instruction(1, OpCode.Move, new FieldReference(last.Field, address, (int)last.Offset), p[1]);
        method.ControlFlowGraph = new([new(0, OpCode.Move, address, source), store, new(2, OpCode.Return)]);
        method.ParameterLocals = [..p]; method.Locals = [..p, address]; method.AnalysisWarnings = [];
        Assert.That(new LocalValueFieldStoreDetector(method).Probe(), Is.Empty);
        DeadCodeEliminator.RunWithLocalStores(method); Assert.That(store.OpCode, Is.EqualTo(OpCode.Move));
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Set")!;
        var clr = run.GetParameters()[0].ParameterType;
        object container;
        if (kind == "array") container = Array.CreateInstance(clr.GetElementType()!, 1);
        else container = Activator.CreateInstance(kind == "ref_parameter" ? clr.GetElementType()! : clr)!;
        object?[] args = [container, 12345]; run.Invoke(null, args);
        var value = kind == "array" ? ((Array)container).GetValue(0)!
            : kind == "heap" ? clr.GetField("Value")!.GetValue(container)! : args[0]!;
        Assert.That(value.GetType().GetField("Last")!.GetValue(value), Is.EqualTo(12345));
    }

    [TestCase(false)] [TestCase(true)]
    public void ExactConstructorStorageDoesNotPinUnrelatedNeighbouringSlots(bool unknownBufferConsumer)
    {
        var f = Build(false, true);
        var owner = (InjectedTypeAnalysisContext)((GenericInstanceTypeAnalysisContext)f.First.Type!).GenericType;
        var target = unknownBufferConsumer
            ? owner.InjectMethodContext("ConsumeBuffer", _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static,
                new ByRefTypeAnalysisContext(f.First.Type!))
            : new InjectedMethodAnalysisContext(f.First.Type!, ".ctor", _app.SystemTypes.SystemVoidType, MethodAttributes.Public, []);
        var call = new Instruction(-1, OpCode.CallVoid, target, new AddressOf(f.First));
        var block = f.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(f.Return));
        block.Instructions.Insert(block.Instructions.IndexOf(f.FirstWrite) + 1, call);
        Assert.That(FrameEscapeRange.Size(f.Method, call, 1, f.First), Is.EqualTo(unknownBufferConsumer ? (long?)null : 20));
        DeadCodeEliminator.RunWithLocalStores(f.Method);
        Assert.That(f.FirstWrite.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(f.SecondWrite.OpCode, Is.EqualTo(unknownBufferConsumer ? OpCode.Move : OpCode.Nop));
        Assert.That(call.OpCode, Is.EqualTo(OpCode.CallVoid));
    }
}
