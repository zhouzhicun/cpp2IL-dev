using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public partial class ArrayInductionAddressRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private sealed record Flow(MethodAnalysisContext Method, Block Pre, Block Header, Block Guard, Block Body,
        Instruction PointerPhi, Instruction IndexPhi, Instruction PointerStep, Instruction IndexStep,
        Instruction Initial, Instruction Compare, Instruction Load, Instruction Zero, Instruction Store,
        LocalVariable Index, LocalVariable Array);

    private Flow Build(int start = 0, bool descending = false, int bias = 8, bool subtract = false,
        bool reverse = false, bool rawSource = false, bool mutate = false)
    {
        var types = _app.SystemTypes;
        GenericInstanceTypeAnalysisContext Shape(string name, int fields)
        {
            var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", name,
                types.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            for (var i = 0; i < fields; i++) definition.InjectFieldContext("Part" + i, types.SystemSingleType, FieldAttributes.Public);
            return new(definition, []);
        }
        var pair = Shape("Pair", 2); var triple = Shape("Triple", 3);
        var outputType = new SzArrayTypeAnalysisContext(triple); var inputType = new SzArrayTypeAnalysisContext(pair);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Functions", types.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Copy", outputType, MethodAttributes.Public | MethodAttributes.Static, outputType, inputType, types.SystemInt32Type, pair);
        LocalVariable P(int i) => new(method.Parameters[i].ParameterName, new Register(null, "ARG" + i), method.Parameters[i].ParameterType);
        LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
        var array = P(0); var input = P(1); var count = P(2); var replacement = P(3);
        var initial = L("initial"); var pointer = L("pointer"); var next = L("next");
        var index = L("index"); var indexNext = L("indexNext"); var n = L("n", types.SystemInt32Type); var nNext = L("nNext", types.SystemInt32Type);
        var length = L("length", types.SystemInt32Type); var inputLength = L("inputLength", types.SystemInt32Type);
        var done = L("done", types.SystemBooleanType); var bounds = L("bounds", types.SystemBooleanType); var inputBounds = L("inputBounds", types.SystemBooleanType);
        var value = L("value", pair); var sign = descending ? -1 : 1;
        var pre = new Block(); var header = new Block(); var guard = new Block(); var sourceGuard = new Block(); var body = new Block(); var exit = new Block();
        var initialInstruction = new Instruction(1, OpCode.Add, initial, array, new Immediate(32 + start * 12 + bias)) { IntegerArithmeticWidth = 64 };
        pre.Instructions = [initialInstruction, new(2, OpCode.Jump, header)];
        var pointerPhi = new Instruction(3, OpCode.Phi, pointer, reverse ? next : initial, reverse ? initial : next);
        var indexPhi = new Instruction(4, OpCode.Phi, index, reverse ? indexNext : new Immediate(start), reverse ? new Immediate(start) : indexNext);
        header.Instructions = [pointerPhi, indexPhi, new(5, OpCode.Phi, n, reverse ? nNext : new Immediate(0), reverse ? new Immediate(0) : nNext),
            new(6, OpCode.CheckGreaterOrEqual, done, n, count) { IntegerComparisonWidth = 32 }, new(7, OpCode.ConditionalJump, exit, done)];
        var compare = new Instruction(9, OpCode.CheckGreaterOrEqualUnsigned, bounds, index, length) { IntegerComparisonWidth = 64 };
        guard.Instructions = [new(8, OpCode.Move, length, new ArrayLength(array)), compare, new(10, OpCode.ConditionalJump, exit, bounds)];
        sourceGuard.Instructions = [new(11, OpCode.Move, inputLength, new ArrayLength(input)),
            new(12, OpCode.CheckGreaterOrEqualUnsigned, inputBounds, index, inputLength) { IntegerComparisonWidth = 64 }, new(13, OpCode.ConditionalJump, exit, inputBounds)];
        var load = new Instruction(14, OpCode.Move, value, rawSource ? new MemoryOperand(input, index, 32, 8) : new ArrayAccess(input, index)) { MemoryAccessSize = 8 };
        var indexStep = new Instruction(15, subtract ? OpCode.Subtract : OpCode.Add, indexNext, index, new Immediate(sign * (subtract ? -1 : 1))) { IntegerArithmeticWidth = 64 };
        var zero = new Instruction(16, OpCode.Move, new MemoryOperand(pointer, addend: 8 - bias), new Immediate(0)) { MemoryAccessSize = 4 };
        var store = new Instruction(17, OpCode.Move, new MemoryOperand(pointer, addend: -bias), value) { MemoryAccessSize = 8 };
        var pointerStep = new Instruction(18, subtract ? OpCode.Subtract : OpCode.Add, next, pointer, new Immediate(sign * 12 * (subtract ? -1 : 1))) { IntegerArithmeticWidth = 64 };
        body.Instructions = [load, indexStep];
        if (mutate) body.Instructions.Add(new(22, OpCode.Move, new ArrayAccess(input, index), replacement));
        body.Instructions.AddRange([zero, store, pointerStep, new(19, OpCode.Add, nNext, n, new Immediate(1)), new(20, OpCode.Jump, header)]);
        exit.Instructions = [new(21, OpCode.Return, array)];
        var cfg = new ISILControlFlowGraph([]); cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, pre, header, guard, sourceGuard, body, exit, cfg.ExitBlock];
        for (var i = 0; i < cfg.Blocks.Count; i++) cfg.Blocks[i].ID = i;
        void Edge(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }
        Edge(cfg.EntryBlock, pre);
        if (reverse) { Edge(body, header); Edge(pre, header); } else { Edge(pre, header); Edge(body, header); }
        Edge(header, guard); Edge(header, exit); Edge(guard, sourceGuard); Edge(guard, exit); Edge(sourceGuard, body); Edge(sourceGuard, exit); Edge(exit, cfg.ExitBlock);
        method.ControlFlowGraph = cfg; method.ParameterLocals = [array, input, count, replacement];
        method.Locals = [array, input, count, replacement, initial, pointer, next, index, indexNext, n, nNext, length, inputLength, done, bounds, inputBounds, value];
        method.AnalysisWarnings = [];
        return new(method, pre, header, guard, body, pointerPhi, indexPhi, pointerStep, indexStep, initialInstruction, compare, load, zero, store, index, array);
    }

    private Flow ByteOffsetFlow()
    {
        var flow = Build(bias: 0);
        var byteOffset = (LocalVariable)flow.PointerPhi.Operands[0];
        flow.Initial.OpCode = OpCode.Move;
        flow.Initial.SetOperands(flow.Initial.Operands[0], new Immediate(32));
        flow.Initial.IntegerMoveWidth = 32;
        var address = new LocalVariable("elementPointer", new Register(null, "ELEMENT_POINTER"));
        flow.Method.Locals.Add(address);
        flow.Body.Instructions.Insert(1, new(-1, OpCode.Add, address, flow.Array, byteOffset) { IntegerArithmeticWidth = 64 });
        foreach (var store in new[] { flow.Zero, flow.Store })
        {
            var old = (MemoryOperand)store.Operands[0];
            store.SetOperand(0, new MemoryOperand(address, null, old.Addend));
        }
        return flow;
    }

    [Test] public void ByteOffsetRecurrenceKeepsArrayAndCheckedIndexSeparate()
    {
        var flow = ByteOffsetFlow();
        flow.Index.Type = _app.SystemTypes.SystemInt32Type; // narrowed from a W constant initializer
        Assert.That(ArrayByteOffsetInductionRecovery.Run(flow.Method), Is.True);
        Assert.That(((MemoryOperand)flow.Store.Operands[0]).Base, Is.SameAs(flow.Array));
        Assert.That(((MemoryOperand)flow.Store.Operands[0]).Index, Is.SameAs(flow.Index));
        Assert.That(((MemoryOperand)flow.Store.Operands[0]).Scale, Is.EqualTo(12));
        Assert.That(((MemoryOperand)flow.Zero.Operands[0]).Addend, Is.EqualTo(40));
        Assert.That(flow.Index.Type, Is.SameAs(_app.SystemTypes.SystemInt64Type));
        Assert.That(ArrayByteOffsetInductionRecovery.Run(flow.Method), Is.False);
        Assert.That(ArrayFieldStoreRecovery.Run(flow.Method), Is.True);
        ArrayRecovery.Run(flow.Method);
        SsaForm.Remove(flow.Method); CopyCoalescer.Run(flow.Method); Simplifier.Simplify(flow.Method); DeadCodeEliminator.Run(flow.Method); LocalVariables.RemoveUnused(flow.Method);
        var run = new AggregateExecutionHarness(_app).Emit(flow.Method).GetMethod("Copy")!;
        var destinationType = run.GetParameters()[0].ParameterType.GetElementType()!;
        var sourceType = run.GetParameters()[1].ParameterType.GetElementType()!;
        var destination = Array.CreateInstance(destinationType, 3); var source = Array.CreateInstance(sourceType, 3);
        for (var i = 0; i < 3; i++)
        {
            var n = 0; source.SetValue(AggregateExecutionHarness.Make(sourceType, [i + 1f, i + 7f], ref n), i);
        }
        run.Invoke(null, [destination, source, 3, Activator.CreateInstance(sourceType)]);
        for (var i = 0; i < 3; i++) Assert.That(AggregateExecutionHarness.Flatten(destination.GetValue(i)!), Is.EqualTo(new object[] { i + 1f, i + 7f, 0f }));
    }

    private Flow ReferenceByteOffsetFlow(bool biased)
    {
        var flow = biased ? BiasedByteOffsetFlow(out _) : ByteOffsetFlow();
        var arrayType = new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemObjectType);
        flow.Array.Type = flow.Method.Parameters[0].ParameterType = flow.Method.ReturnType = arrayType;
        flow.Body.Instructions.Remove(flow.Zero); flow.Body.Instructions.Remove(flow.Load);
        flow.Store.SetOperand(1, new Immediate(0));
        flow.Store.NativeMemoryAccess = new(8, 64, false, false, false);
        flow.PointerStep.SetOperand(2, new Immediate(8));
        return flow;
    }

    [TestCase(false)] [TestCase(true)]
    public void ReferenceByteOffsetLoopsClearOnlyTheCheckedSlots(bool biased)
    {
        var flow = ReferenceByteOffsetFlow(biased);
        Assert.That(ArrayByteOffsetInductionRecovery.Run(flow.Method), Is.True);
        Assert.That(ArrayByteOffsetInductionRecovery.Run(flow.Method), Is.False);
        Assert.That(((MemoryOperand)flow.Store.Operands[0]).Scale, Is.EqualTo(8));
        ArrayRecovery.Run(flow.Method);
        Assert.That(flow.Store.Operands[0], Is.TypeOf<ArrayAccess>());
        SsaForm.Remove(flow.Method); CopyCoalescer.Run(flow.Method); Simplifier.Simplify(flow.Method);
        DeadCodeEliminator.Run(flow.Method); LocalVariables.RemoveUnused(flow.Method);
        var run = new AggregateExecutionHarness(_app).Emit(flow.Method).GetMethod("Copy")!;
        var sourceType = run.GetParameters()[1].ParameterType.GetElementType()!;
        for (var length = 0; length < 9; length++)
        for (var count = 0; count <= length + 1; count++)
        {
            var values = Enumerable.Range(0, length).Select(_ => new object()).ToArray();
            var before = values.ToArray();
            var source = Array.CreateInstance(sourceType, length);
            run.Invoke(null, [values, source, count, Activator.CreateInstance(sourceType)]);
            for (var i = 0; i < length; i++) Assert.That(values[i], Is.SameAs(i < count ? null : before[i]));
        }
    }

    [TestCase("unknown")] [TestCase("floating")] [TestCase("narrow")]
    [TestCase("ordered")] [TestCase("wrong_stride")] [TestCase("signed_guard")]
    public void ReferenceRecurrenceNeedsExactPointerSlotsAndBounds(string kind)
    {
        var flow = ReferenceByteOffsetFlow(true);
        if (kind == "unknown") flow.Store.NativeMemoryAccess = null;
        if (kind == "floating") flow.Store.NativeMemoryAccess = new(8, 64, false, true, false);
        if (kind == "narrow") { flow.Store.MemoryAccessSize = 4; flow.Store.NativeMemoryAccess = new(4, 32, false, false, false); }
        if (kind == "ordered") flow.Store.NativeMemoryAccess = new(8, 64, false, false, true);
        if (kind == "wrong_stride") flow.PointerStep.SetOperand(2, new Immediate(16));
        if (kind == "signed_guard") flow.Compare.OpCode = OpCode.CheckGreaterOrEqual;
        var before = flow.Method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(ArrayByteOffsetInductionRecovery.Run(flow.Method), Is.False);
        Assert.That(flow.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }

    [TestCase("stride")] [TestCase("width")] [TestCase("initial")] [TestCase("guard")]
    [TestCase("index_step")] [TestCase("cross_element")]
    public void UnprovedByteOffsetRecurrenceStaysNative(string mutation)
    {
        var flow = ByteOffsetFlow();
        switch (mutation)
        {
            case "stride": flow.PointerStep.SetOperand(2, new Immediate(8)); break;
            case "width": flow.PointerStep.IntegerArithmeticWidth = 32; break;
            case "initial": flow.Initial.SetOperand(1, new Immediate(33)); break;
            case "guard": flow.Compare.OpCode = OpCode.CheckGreaterOrEqual; break;
            case "index_step": flow.IndexStep.SetOperand(2, new Immediate(2)); break;
            case "cross_element": flow.Zero.MemoryAccessSize = 8; break;
        }
        var before = flow.Method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(ArrayByteOffsetInductionRecovery.Run(flow.Method), Is.False);
        Assert.That(flow.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }

    private Flow BiasedByteOffsetFlow(out LocalVariable index, bool subtract = true, int counterStart = 4)
    {
        var flow = ByteOffsetFlow();
        flow.Initial.SetOperand(1, new Immediate(0)); // array header stays in the native loads/stores
        flow.IndexPhi.SetOperand(1, new Immediate(counterStart));
        index = new("checkedIndex", new Register(null, "CHECKED_INDEX"));
        flow.Method.Locals.Add(index);
        flow.Header.Instructions.Insert(3, new(-1, subtract ? OpCode.Subtract : OpCode.Add,
            index, flow.Index, new Immediate(subtract ? counterStart : -(long)counterStart)) { IntegerArithmeticWidth = 64 });
        flow.Compare.SetOperand(1, index);
        var sourceGuard = flow.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Any(i => i.Index == 12));
        sourceGuard.Instructions.Single(i => i.Index == 12).SetOperand(1, index);
        flow.Load.SetOperand(1, new ArrayAccess(flow.Method.ParameterLocals[1], index));
        foreach (var store in new[] { flow.Zero, flow.Store })
        {
            var memory = (MemoryOperand)store.Operands[0];
            store.SetOperand(0, new MemoryOperand(memory.Base, null, memory.Addend + 32));
        }
        return flow;
    }

    [TestCase(true, 4)] [TestCase(false, 4)]
    [TestCase(true, -4)] [TestCase(false, -4)] [TestCase(false, -1000)]
    public void BiasedCounterAndHeaderlessByteOffsetExecuteTheCheckedElement(bool subtract, int counterStart)
    {
        var flow = BiasedByteOffsetFlow(out var index, subtract, counterStart);
        Assert.That(ArrayByteOffsetInductionRecovery.Run(flow.Method), Is.True);
        Assert.That(((MemoryOperand)flow.Store.Operands[0]).Index, Is.SameAs(index));
        Assert.That(ArrayFieldStoreRecovery.Run(flow.Method), Is.True);
        ArrayRecovery.Run(flow.Method);
        SsaForm.Remove(flow.Method); CopyCoalescer.Run(flow.Method); Simplifier.Simplify(flow.Method);
        DeadCodeEliminator.Run(flow.Method); LocalVariables.RemoveUnused(flow.Method);
        var run = new AggregateExecutionHarness(_app).Emit(flow.Method).GetMethod("Copy")!;
        var destinationType = run.GetParameters()[0].ParameterType.GetElementType()!;
        var sourceType = run.GetParameters()[1].ParameterType.GetElementType()!;
        for (var length = 0; length < 8; length++)
        {
            var destination = Array.CreateInstance(destinationType, length);
            var source = Array.CreateInstance(sourceType, length);
            for (var i = 0; i < length; i++)
            {
                var n = 0; source.SetValue(AggregateExecutionHarness.Make(sourceType, [i + 2f, i + 9f], ref n), i);
            }
            run.Invoke(null, [destination, source, length + 1, Activator.CreateInstance(sourceType)]);
            for (var i = 0; i < length; i++)
                Assert.That(AggregateExecutionHarness.Flatten(destination.GetValue(i)!), Is.EqualTo(new object[] { i + 2f, i + 9f, 0f }));
        }
    }

    [TestCase("wrong_bias")] [TestCase("narrow_bias")] [TestCase("signed_guard")]
    [TestCase("other_array")] [TestCase("field_overrun")] [TestCase("reversed_incoming")]
    public void UnprovedBiasedCounterRemainsNative(string mutation)
    {
        var flow = BiasedByteOffsetFlow(out var index);
        var bias = flow.Header.Instructions.Single(i => ReferenceEquals(i.Destination, index));
        switch (mutation)
        {
            case "wrong_bias": bias.SetOperand(2, new Immediate(3)); break;
            case "narrow_bias": bias.IntegerArithmeticWidth = 32; break;
            case "signed_guard": flow.Compare.OpCode = OpCode.CheckGreaterOrEqual; break;
            case "other_array": flow.Guard.Instructions[0].SetOperand(1, new ArrayLength(flow.Method.ParameterLocals[1])); break;
            case "field_overrun": flow.Zero.MemoryAccessSize = 8; break;
            case "reversed_incoming": flow.IndexPhi.SetOperands(flow.Index, flow.IndexPhi.Operands[2], flow.IndexPhi.Operands[1]); break;
        }
        var before = flow.Method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(ArrayByteOffsetInductionRecovery.Run(flow.Method), Is.False);
        Assert.That(flow.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }

    [TestCase(0, false, 8, false, false, false)] [TestCase(0, false, 0, false, true, true)]
    [TestCase(2, false, 4, true, false, true)] [TestCase(2, false, 8, true, true, false)]
    [TestCase(4, true, 8, false, false, true)] [TestCase(4, true, 0, true, true, false)]
    public void ExecutedRecurrencesKeepTheOldIndexAndLoadedValue(int start, bool descending, int bias, bool subtract, bool reverse, bool rawSource)
    {
        var flow = Build(start, descending, bias, subtract, reverse, rawSource, mutate: true);
        Assert.That(ArrayInductionAddressRecovery.Run(flow.Method), Is.True);
        Assert.That(ArrayInductionAddressRecovery.Run(flow.Method), Is.False);
        Assert.That(((MemoryOperand)flow.Store.Operands[0]).Index, Is.SameAs(flow.Index));
        Assert.That(ArrayFieldStoreRecovery.Run(flow.Method), Is.True);
        Assert.That(flow.Zero.Operands[0], Is.TypeOf<FieldReference>()); Assert.That(flow.Store.Operands[0], Is.TypeOf<FieldReference>());
        ArrayRecovery.Run(flow.Method);
        SsaForm.Remove(flow.Method); CopyCoalescer.Run(flow.Method); Simplifier.Simplify(flow.Method); DeadCodeEliminator.Run(flow.Method); LocalVariables.RemoveUnused(flow.Method);
        var run = new AggregateExecutionHarness(_app).Emit(flow.Method).GetMethod("Copy")!;
        var outputType = run.GetParameters()[0].ParameterType.GetElementType()!; var inputType = run.GetParameters()[1].ParameterType.GetElementType()!;
        var random = new Random(319);
        float Number(int i) => BitConverter.Int32BitsToSingle((i % 7) switch { 0 => int.MinValue, 1 => 0x7FC00001, 2 => -1, _ => (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1) });
        for (var trial = 0; trial < 3000; trial++)
        {
            var destination = Array.CreateInstance(outputType, trial % 10); var source = Array.CreateInstance(inputType, trial % 8);
            var expected = Enumerable.Range(0, destination.Length).Select(i => new[] { Number(trial + i), Number(trial + i + 1), Number(trial + i + 2) }).ToArray();
            var original = Enumerable.Range(0, source.Length).Select(i => new[] { Number(trial + i + 2), Number(trial + i + 3) }).ToArray();
            object Make(Type type, float[] values) { var at = 0; return AggregateExecutionHarness.Make(type, values.Cast<object>().ToArray(), ref at); }
            for (var i = 0; i < destination.Length; i++) destination.SetValue(Make(outputType, expected[i]), i);
            for (var i = 0; i < source.Length; i++) source.SetValue(Make(inputType, original[i]), i);
            var replacement = new[] { Number(trial + 5), Number(trial + 6) }; var count = trial % 12 - 1;
            for (var n = 0; n < count; n++)
            {
                var at = start + n * (descending ? -1 : 1);
                if ((uint)at >= destination.Length || (uint)at >= source.Length) break;
                expected[at] = [original[at][0], original[at][1], 0f]; original[at] = replacement;
            }
            Assert.That(run.Invoke(null, [destination, source, count, Make(inputType, replacement)]), Is.SameAs(destination));
            for (var i = 0; i < destination.Length; i++) Assert.That(AggregateExecutionHarness.Flatten(destination.GetValue(i)!).Select(AggregateExecutionHarness.Bits), Is.EqualTo(expected[i].Select(x => (long)BitConverter.SingleToInt32Bits(x))));
            for (var i = 0; i < source.Length; i++) Assert.That(AggregateExecutionHarness.Flatten(source.GetValue(i)!).Select(AggregateExecutionHarness.Bits), Is.EqualTo(original[i].Select(x => (long)BitConverter.SingleToInt32Bits(x))));
        }
        var unused = Activator.CreateInstance(inputType);
        Assert.That(run.Invoke(null, [null, null, 0, unused]), Is.Null);
        Assert.That(() => run.Invoke(null, [null, null, 1, unused]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
    }

    [TestCase(false, 64, 4294967295L, true)] [TestCase(true, 64, 4294967295L, false)]
    [TestCase(false, 0, 4294967295L, false)] [TestCase(false, 64, 65535L, false)]
    public void MaskedLengthGuardStillProvesTheSameArrayBound(bool differentArray, int width, long mask, bool expected)
    {
        var flow = Build();
        var length = flow.Guard.Instructions[0];
        if (differentArray) length.SetOperand(1, new ArrayLength(flow.Method.ParameterLocals[1]));
        var masked = new LocalVariable("maskedLength", new Register(null, "MASKED_LENGTH"), _app.SystemTypes.SystemUInt64Type);
        flow.Method.Locals.Add(masked);
        flow.Guard.Instructions.Insert(1, new(-1, OpCode.And, masked, length.Destination!, new Immediate(mask)) { IntegerArithmeticWidth = width });
        flow.Compare.SetOperand(2, masked);
        Assert.That(ArrayInductionAddressRecovery.Run(flow.Method), Is.EqualTo(expected));
        Assert.That(flow.Guard.Instructions[1].OpCode, Is.EqualTo(OpCode.And));
    }

    [TestCase("pointer_step")] [TestCase("counter_step")] [TestCase("pointer_width")] [TestCase("counter_width")]
    [TestCase("initial_width")] [TestCase("initial_bias")] [TestCase("initial_index")] [TestCase("swapped_edges")]
    [TestCase("counter_before_guard")] [TestCase("signed_guard")] [TestCase("word_guard")] [TestCase("different_array")]
    [TestCase("cross_element")] [TestCase("unknown_access")] [TestCase("descriptor_width")] [TestCase("ordered")]
    [TestCase("escape")] [TestCase("next_escape")] [TestCase("multiple_definitions")] [TestCase("escaped_index")]
    [TestCase("late_initial")] [TestCase("missing_feedback")] [TestCase("guard_bypass")]
    public void RejectsUnprovedInductionWithoutChangingTheGraph(string kind)
    {
        var flow = Build(); var instructions = flow.Method.ControlFlowGraph!.Instructions.ToArray();
        switch (kind)
        {
            case "pointer_step": flow.PointerStep.SetOperand(2, new Immediate(8)); break;
            case "counter_step": flow.IndexStep.SetOperand(2, new Immediate(2)); break;
            case "pointer_width": flow.PointerStep.IntegerArithmeticWidth = 32; break;
            case "counter_width": flow.IndexStep.IntegerArithmeticWidth = 0; break;
            case "initial_width": flow.Initial.IntegerArithmeticWidth = 0; break;
            case "initial_bias": flow.Initial.SetOperand(2, new Immediate(44)); break;
            case "initial_index": flow.IndexPhi.SetOperand(1, new Immediate(-1)); break;
            case "swapped_edges": flow.IndexPhi.SetOperands(flow.Index, flow.IndexPhi.Operands[2], flow.IndexPhi.Operands[1]); break;
            case "counter_before_guard": flow.Body.Instructions.Remove(flow.IndexStep); flow.Header.Instructions.Insert(3, flow.IndexStep); break;
            case "signed_guard": flow.Compare.OpCode = OpCode.CheckGreaterOrEqual; flow.Compare.IntegerComparisonWidth = 64; break;
            case "word_guard":
                flow.Compare.IntegerComparisonWidth = 32;
                flow.Method.ControlFlowGraph!.Instructions.Single(i => i.Index == 12).IntegerComparisonWidth = 32;
                break;
            case "different_array": flow.Guard.Instructions[0].SetOperand(1, new ArrayLength(flow.Method.ParameterLocals[1])); break;
            case "cross_element": flow.Zero.MemoryAccessSize = 8; break;
            case "unknown_access": flow.Zero.MemoryAccessSize = 0; break;
            case "descriptor_width": flow.Zero.NativeMemoryAccess = new(8, 64, false, false, false); break;
            case "ordered": flow.Zero.NativeMemoryAccess = new(4, 32, false, false, true); break;
            case "escape": flow.Body.Instructions.Insert(0, new(30, OpCode.CallVoid, new Immediate(9), flow.PointerPhi.Operands[0])); break;
            case "next_escape": flow.Body.Instructions.Insert(4, new(30, OpCode.CallVoid, new Immediate(9), flow.PointerStep.Operands[0])); break;
            case "multiple_definitions": flow.Body.Instructions.Insert(0, new(30, OpCode.Move, flow.PointerPhi.Operands[0], new Immediate(0))); break;
            case "escaped_index": flow.Body.Instructions.Insert(0, new(30, OpCode.CallVoid, new Immediate(9), new AddressOf(flow.Index))); break;
            case "late_initial": flow.Pre.Instructions.Remove(flow.Initial); flow.Body.Instructions.Insert(0, flow.Initial); break;
            case "missing_feedback": flow.Body.Successors.Remove(flow.Header); flow.Header.Predecessors.Remove(flow.Body); break;
            case "guard_bypass": flow.Header.Successors.Add(flow.Body); flow.Body.Predecessors.Add(flow.Header); break;
        }
        var before = flow.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(ArrayInductionAddressRecovery.Run(flow.Method), Is.False);
        Assert.That(flow.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
        Assert.That(flow.Index.Type, Is.Null);
    }

    [TestCase("partial_load")] [TestCase("unknown_load_width")] [TestCase("descriptor_width")]
    [TestCase("ordered_load")] [TestCase("escaped_value")] [TestCase("multiple_definitions")]
    [TestCase("late_load")] [TestCase("missing_value")] [TestCase("padding")] [TestCase("field_type")]
    public void CompleteSourceValueMustBeProvedBeforeSplittingItsFields(string kind)
    {
        var flow = Build(rawSource: true); flow.Body.Instructions.Remove(flow.Zero);
        Assert.That(ArrayInductionAddressRecovery.Run(flow.Method), Is.True);
        var value = (LocalVariable)flow.Load.Operands[0];
        switch (kind)
        {
            case "partial_load": flow.Load.MemoryAccessSize = 4; break;
            case "unknown_load_width": flow.Load.MemoryAccessSize = 0; break;
            case "descriptor_width": flow.Load.NativeMemoryAccess = new(4, 32, false, false, false); break;
            case "ordered_load": flow.Load.NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "escaped_value": flow.Body.Instructions.Insert(1, new(30, OpCode.CallVoid, new Immediate(9), new AddressOf(value))); break;
            case "multiple_definitions": flow.Body.Instructions.Insert(1, new(30, OpCode.Move, value, flow.Method.ParameterLocals[3])); break;
            case "late_load": flow.Body.Instructions.Remove(flow.Load); flow.Body.Instructions.Insert(2, flow.Load); break;
            case "missing_value": flow.Body.Instructions.Remove(flow.Load); break;
            case "padding": ((GenericInstanceTypeAnalysisContext)value.Type!).GenericType.Fields[1].FieldType = _app.SystemTypes.SystemInt16Type; break;
            case "field_type": ((GenericInstanceTypeAnalysisContext)value.Type!).GenericType.Fields[1].FieldType = _app.SystemTypes.SystemInt32Type; break;
        }
        var before = flow.Method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray(); var locals = flow.Method.Locals.Count;
        Assert.That(ArrayFieldStoreRecovery.Run(flow.Method), Is.False);
        Assert.That(flow.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
        Assert.That(flow.Method.Locals.Count, Is.EqualTo(locals));
    }
}
