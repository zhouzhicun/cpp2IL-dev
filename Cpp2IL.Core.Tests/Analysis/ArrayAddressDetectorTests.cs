using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class ArrayAddressDetectorTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private (MethodAnalysisContext Method, Instruction Scale, Instruction Read) Build(int delta = 0, bool half = false)
    {
        var t = _app.SystemTypes;
        var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Pair" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        definition.InjectFieldContext("First", half ? t.SystemInt16Type : t.SystemInt32Type, FieldAttributes.Public);
        definition.InjectFieldContext("Second", half ? t.SystemInt16Type : t.SystemInt32Type, FieldAttributes.Public);
        var element = new GenericInstanceTypeAnalysisContext(definition, []);
        var method = definition.InjectMethodContext("Read", element, MethodAttributes.Public | MethodAttributes.Static,
            new SzArrayTypeAnalysisContext(element), t.SystemInt64Type);
        var p = method.Parameters.Select((a, i) => new LocalVariable(a.ParameterName, new Register(null, "P" + i), a.ParameterType) { ParameterIndex = i }).ToArray();
        var scaled = new LocalVariable("bytes", new Register(null, "X10"), t.SystemInt64Type);
        var result = new LocalVariable("result", new Register(null, "X11"), element);
        var size = half ? 4 : 8;
        var scale = new Instruction(0, OpCode.ShiftLeft, scaled, p[1], new Immediate(half ? 2 : 3)) { IntegerShiftWidth = 64 };
        var read = new Instruction(1, OpCode.Move, result, new MemoryOperand(p[0], scaled, 32 + size * delta, 1))
            { Address = 0x1234, MemoryAccessSize = size, NativeMemoryAccess = new(size, size * 8, false, false, false) };
        method.ControlFlowGraph = new([scale, read, new(2, OpCode.Return, result)]);
        method.Locals = [..p, scaled, result]; method.ParameterLocals = [..p]; method.AnalysisWarnings = [];
        return (method, scale, read);
    }

    [TestCase(0), TestCase(1)]
    public void ProbeIsReadOnlyAndEmittedWholeValuePreservesBothFields(int delta)
    {
        var (method, _, read) = Build(delta);
        var memory = (MemoryOperand)read.Operands[1];
        var before = method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray();
        var detector = new ArrayAddressDetector(method.ControlFlowGraph, 8);
        var proof = detector.Probe(memory, read)!;
        Assert.That(proof, Is.Not.Null);
        Assert.That(proof.Index, Is.SameAs(method.ParameterLocals[1]));
        Assert.That(proof.ElementDelta, Is.EqualTo(delta));
        Assert.That(proof.FieldOffset, Is.Zero);
        Assert.That(proof.ElementSize, Is.EqualTo(8));
        Assert.That(proof.Access.Address, Is.EqualTo(0x1234));
        Assert.That(ArrayAddressDetector.IsWholeValueRead(proof, 1), Is.True);
        Assert.That(method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
        ArrayRecovery.Run(method);
        Assert.That(read.Operands[1], Is.TypeOf<ArrayAccess>());
        var recovered = method.ControlFlowGraph.Instructions.Select(i => i.ToString()).ToArray();
        ArrayRecovery.Run(method);
        Assert.That(method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(recovered));
        TypeInference.Run(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Read")!;
        var element = run.ReturnType;
        var values = Array.CreateInstance(element, 3);
        for (var i = 0; i < 3; i++)
        {
            var value = Activator.CreateInstance(element)!;
            element.GetField("First")!.SetValue(value, 100 + i);
            element.GetField("Second")!.SetValue(value, -200 - i);
            values.SetValue(value, i);
        }
        for (var i = 0; i < 3; i++)
        {
            var value = run.Invoke(null, [values, (long)i - delta]);
            Assert.That(element.GetField("First")!.GetValue(value), Is.EqualTo(100 + i));
            Assert.That(element.GetField("Second")!.GetValue(value), Is.EqualTo(-200 - i));
        }
        Assert.That(() => run.Invoke(null, [values, 3L]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<IndexOutOfRangeException>());
    }

    [TestCase(false), TestCase(true)]
    public void ProbeUsesEveryCfgPathToCheckSnapshotStability(bool mutate)
    {
        var (method, scale, read) = Build();
        var cfg = new ISILControlFlowGraph([]);
        var definition = new Block { ID = 2, Instructions = [scale] };
        var left = new Block { ID = 3 };
        var right = new Block { ID = 4 };
        if (mutate) right.Instructions.Add(new(9, OpCode.Move, method.ParameterLocals[1], new Immediate(2)));
        var use = new Block { ID = 5, Instructions = [read] };
        void Link(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        Link(cfg.EntryBlock, definition); Link(definition, left); Link(definition, right);
        Link(left, use); Link(right, use); Link(use, cfg.ExitBlock);
        cfg.Blocks.AddRange([definition, left, right, use]);
        var proof = new ArrayAddressDetector(cfg, 8).Probe((MemoryOperand)read.Operands[1], read);
        Assert.That(proof != null, Is.EqualTo(!mutate));
    }

    [TestCase("valid")] [TestCase("source-overwritten")]
    [TestCase("snapshot-overwritten")] [TestCase("snapshot-escapes")]
    [TestCase("narrow")] [TestCase("ordered")]
    public void CapturedArrayReferenceIsIndependentOfTheOutSlot(string change)
    {
        var (method, scale, read) = Build();
        var array = method.ParameterLocals[0];
        var snapshot = new LocalVariable("capturedArray", new Register(null, "X9"), array.Type);
        var pointer = new LocalVariable("pointer", new Register(null, "X10"));
        var capture = new Instruction(1, OpCode.Move, snapshot, array)
        { MemoryAccessSize = change == "narrow" ? 4 : 8,
          NativeMemoryAccess = new(change == "narrow" ? 4 : 8, change == "narrow" ? 32 : 64, false, false, change == "ordered"),
          IntegerMoveWidth = change == "narrow" ? 32 : 0 };
        var address = new Instruction(2, OpCode.Add, pointer, snapshot, scale.Destination!) { IntegerArithmeticWidth = 64 };
        read.SetOperand(1, new MemoryOperand(pointer, addend: 32));
        var originalReturn = method.ControlFlowGraph!.Instructions.Last(i => i.OpCode == OpCode.Return);
        var expose = new Instruction(0, OpCode.Move, new LocalVariable("slotAddress", new Register(null, "SLOT_ADDRESS")), new AddressOf(array));
        var operations = new System.Collections.Generic.List<Instruction> { expose, scale, capture, address };
        if (change == "source-overwritten") operations.Add(new(3, OpCode.Move, array, new Immediate(0)));
        if (change == "snapshot-overwritten") operations.Add(new(3, OpCode.Move, snapshot, new Immediate(0)));
        if (change == "snapshot-escapes") operations.Add(new(3, OpCode.CallVoid, new Immediate(0x1234), new AddressOf(snapshot)));
        operations.Add(read); operations.Add(originalReturn); method.ControlFlowGraph = new(operations);
        method.Locals.AddRange([snapshot, pointer]);
        var proof = new ArrayAddressDetector(method.ControlFlowGraph, 8).Probe((MemoryOperand)read.Operands[1], read);
        var expected = change is "valid" or "source-overwritten";
        Assert.That(proof != null, Is.EqualTo(expected));
        if (!expected) return;
        Assert.That(proof!.Array, Is.SameAs(snapshot), "Use the captured value, not a fresh read of the mutable source slot");
        ArrayRecovery.Run(method); TypeInference.Run(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Read")!;
        var values = Array.CreateInstance(run.ReturnType, 2);
        var value = Activator.CreateInstance(run.ReturnType)!;
        run.ReturnType.GetField("First")!.SetValue(value, 321); run.ReturnType.GetField("Second")!.SetValue(value, -789);
        values.SetValue(value, 1);
        var actual = run.Invoke(null, [values, 1L]);
        Assert.That(run.ReturnType.GetField("First")!.GetValue(actual), Is.EqualTo(321));
        Assert.That(run.ReturnType.GetField("Second")!.GetValue(actual), Is.EqualTo(-789));
    }

    [TestCase("stride"), TestCase("narrow"), TestCase("width"), TestCase("ordered"), TestCase("field"), TestCase("floating-consumer")]
    public void CandidateAloneDoesNotAuthorizeWholeValueRecovery(string invalid)
    {
        var (method, scale, read) = Build();
        switch (invalid)
        {
            case "stride": scale.SetOperand(2, new Immediate(4)); break;
            case "narrow": scale.IntegerShiftWidth = 32; break;
            case "width": read.MemoryAccessSize = 4; break;
            case "ordered": read.NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "field": read.SetOperand(1, new MemoryOperand(method.ParameterLocals[0], scale.Destination, 36, 1)); break;
            case "floating-consumer": ((LocalVariable)read.Operands[0]).Type = _app.SystemTypes.SystemDoubleType; break;
        }
        var proof = new ArrayAddressDetector(method.ControlFlowGraph!, 8).Probe((MemoryOperand)read.Operands[1], read);
        Assert.That(proof != null && ArrayAddressDetector.IsWholeValueRead(proof, 1), Is.False);
        ArrayRecovery.Run(method);
        Assert.That(read.Operands[1], Is.TypeOf<MemoryOperand>());
    }

    [Test]
    public void KnownFieldLayoutIsNotRejectedMerelyBecauseAnUnusedTypeArgumentIsOpen()
    {
        var (method, _, read) = Build();
        var previous = (GenericInstanceTypeAnalysisContext)((SzArrayTypeAnalysisContext)method.ParameterLocals[0].Type!).ElementType;
        var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, previous.GenericType);
        previous.GenericType.GenericParameters.Add(parameter);
        var element = new GenericInstanceTypeAnalysisContext(previous.GenericType, [parameter]);
        method.ParameterLocals[0].Type = new SzArrayTypeAnalysisContext(element);
        ((LocalVariable)read.Operands[0]).Type = _app.SystemTypes.SystemInt32Type;
        read.MemoryAccessSize = 4; read.NativeMemoryAccess = new(4, 32, false, false, false);
        var proof = new ArrayAddressDetector(method.ControlFlowGraph!, 8).Probe((MemoryOperand)read.Operands[1], read);
        Assert.That(proof, Is.Not.Null);
        Assert.That(proof!.ElementSize, Is.EqualTo(8));
        ArrayRecovery.Run(method);
        Assert.That(read.Operands[1], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)read.Operands[1]).Field.Name, Is.EqualTo("First"));
    }

    [TestCase(false), TestCase(true)]
    public void PairedLoadAddressSnapshotRecoversFieldsWithoutFollowingChangedIndex(bool mutateIndex)
    {
        var (method, scale, read) = Build();
        var pointer = new LocalVariable("pointer", new Register(null, "X8"));
        var snapshot = new LocalVariable("pairBase", new Register(null, "PAIR_BASE"));
        var result = (LocalVariable)read.Operands[0]; result.Type = _app.SystemTypes.SystemInt32Type;
        read.MemoryAccessSize = 4; read.NativeMemoryAccess = new(4, 32, false, false, false);
        read.SetOperand(1, new MemoryOperand(snapshot, addend: 36));
        var block = method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(read));
        var at = block.Instructions.IndexOf(read);
        block.Instructions.InsertRange(at, [new(3, OpCode.Add, pointer, method.ParameterLocals[0], scale.Destination!) { IntegerArithmeticWidth = 64 },
            new(4, OpCode.Move, snapshot, pointer)]);
        if (mutateIndex) block.Instructions.Insert(block.Instructions.IndexOf(read), new(5, OpCode.Move, method.ParameterLocals[1], new Immediate(2)));
        var detector = new ArrayAddressDetector(method.ControlFlowGraph, 8);
        var original = read.Operands[1].ToString();
        var proof = detector.Probe((MemoryOperand)read.Operands[1], read);
        Assert.That(proof != null, Is.EqualTo(!mutateIndex));
        Assert.That(read.Operands[1].ToString(), Is.EqualTo(original));
        ArrayRecovery.Run(method);
        Assert.That(read.Operands[1], mutateIndex ? Is.TypeOf<MemoryOperand>() : Is.TypeOf<FieldReference>());
        if (!mutateIndex) Assert.That(((FieldReference)read.Operands[1]).Field.Name, Is.EqualTo("Second"));
    }

    [TestCase(false, false), TestCase(false, true), TestCase(true, false), TestCase(true, true)]
    public void HeaderBeforeIndexPreservesElementFieldsAndExceptions(bool reverse, bool field)
    {
        var (method, scale, read) = Build();
        var array = method.ParameterLocals[0];
        var header = new LocalVariable("header", new Register(null, "X12"));
        var saved = new LocalVariable("savedHeader", new Register(null, "X13"));
        var pointer = new LocalVariable("pointer", new Register(null, "X14"));
        var addHeader = new Instruction(3, OpCode.Add, header, array, new Immediate(32)) { IntegerArithmeticWidth = 64 };
        var copy = new Instruction(4, OpCode.Move, saved, header) { IntegerMoveWidth = 64 };
        var addIndex = new Instruction(5, OpCode.Add, pointer, reverse ? scale.Destination! : saved,
            reverse ? saved : scale.Destination!) { IntegerArithmeticWidth = 64 };
        if (field)
        {
            ((LocalVariable)read.Operands[0]).Type = _app.SystemTypes.SystemInt32Type;
            method.OverrideReturnType = _app.SystemTypes.SystemInt32Type;
            read.MemoryAccessSize = 4; read.NativeMemoryAccess = new(4, 32, false, false, false);
        }
        read.SetOperand(1, new MemoryOperand(pointer, addend: field ? 4 : 0));
        var block = method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(read));
        block.Instructions.InsertRange(block.Instructions.IndexOf(read), [addHeader, copy, addIndex]);
        method.Locals.AddRange([header, saved, pointer]);
        var before = method.ControlFlowGraph.Instructions.Select(i => i.ToString()).ToArray();
        var proof = new ArrayAddressDetector(method.ControlFlowGraph, 8).Probe((MemoryOperand)read.Operands[1], read);
        Assert.That(proof, Is.Not.Null);
        Assert.That(proof!.Array, Is.SameAs(array)); Assert.That(proof.FieldOffset, Is.EqualTo(field ? 4 : 0));
        Assert.That(method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
        ArrayRecovery.Run(method); TypeInference.Run(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        Assert.That(read.Operands[1], field ? Is.TypeOf<FieldReference>() : Is.TypeOf<ArrayAccess>());
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Read")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        var values = Array.CreateInstance(element, 9);
        for (var i = 0; i < values.Length; i++)
        {
            var value = Activator.CreateInstance(element)!;
            element.GetField("First")!.SetValue(value, int.MinValue + i);
            element.GetField("Second")!.SetValue(value, int.MaxValue - i);
            values.SetValue(value, i);
            var actual = run.Invoke(null, [values, (long)i]);
            Assert.That(field ? actual : element.GetField("Second")!.GetValue(actual), Is.EqualTo(int.MaxValue - i));
            if (!field) Assert.That(element.GetField("First")!.GetValue(actual), Is.EqualTo(int.MinValue + i));
        }
        foreach (var index in new long[] { -1, 9 })
            Assert.That(() => run.Invoke(null, [values, index]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<IndexOutOfRangeException>());
        Assert.That(() => run.Invoke(null, [null, 0L]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
    }

    [TestCase("array-overwritten"), TestCase("index-overwritten"), TestCase("header-overwritten")]
    [TestCase("narrow-header"), TestCase("narrow-index"), TestCase("two-arrays"), TestCase("extra-index")]
    public void SplitHeaderRejectsUnprovedOrChangedAddress(string invalid)
    {
        var (method, scale, read) = Build();
        var array = method.ParameterLocals[0];
        var header = new LocalVariable("header", new Register(null, "X12"));
        var pointer = new LocalVariable("pointer", new Register(null, "X13"));
        var addHeader = new Instruction(3, OpCode.Add, header, array, new Immediate(32))
            { IntegerArithmeticWidth = invalid == "narrow-header" ? 32 : 64 };
        var addIndex = new Instruction(4, OpCode.Add, pointer, header, invalid == "two-arrays" ? array : scale.Destination!)
            { IntegerArithmeticWidth = invalid == "narrow-index" ? 32 : 64 };
        read.SetOperand(1, new MemoryOperand(pointer, invalid == "extra-index" ? method.ParameterLocals[1] : null));
        var block = method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(read));
        block.Instructions.InsertRange(block.Instructions.IndexOf(read), [addHeader, addIndex]);
        var changed = invalid switch { "array-overwritten" => array, "index-overwritten" => method.ParameterLocals[1],
            "header-overwritten" => header, _ => null };
        if (changed != null) block.Instructions.Insert(block.Instructions.IndexOf(read), new(5, OpCode.Move, changed, new Immediate(0)));
        Assert.That(new ArrayAddressDetector(method.ControlFlowGraph, 8).Probe((MemoryOperand)read.Operands[1], read), Is.Null);
    }

    [TestCase(false, false), TestCase(false, true), TestCase(true, false), TestCase(true, true)]
    public void WholeIntegralElementReadPreservesNativeBits(bool half, bool unsigned)
    {
        var (method, _, read) = Build(1, half); var t = _app.SystemTypes;
        var type = half ? unsigned ? t.SystemUInt32Type : t.SystemInt32Type
            : unsigned ? t.SystemUInt64Type : t.SystemInt64Type;
        method.ReturnType = type; ((LocalVariable)read.Operands[0]).Type = type;
        ArrayRecovery.Run(method);
        Assert.That(read.OpCode, Is.EqualTo(OpCode.Convert));
        Assert.That(read.Address, Is.EqualTo(0x1234));
        TypeInference.Run(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Read")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        var values = Array.CreateInstance(element, 3); var random = new Random(8821);
        for (var n = 0; n < 512; n++)
        {
            var a = n < 4 ? new[] { int.MinValue, int.MaxValue, -1, 0 }[n] : (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1);
            var b = n < 4 ? new[] { int.MaxValue, int.MinValue, 0, -1 }[n] : (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1);
            var value = Activator.CreateInstance(element)!;
            element.GetField("First")!.SetValue(value, half ? (object)unchecked((short)a) : a);
            element.GetField("Second")!.SetValue(value, half ? (object)unchecked((short)b) : b);
            values.SetValue(value, n % 3);
            ulong bits = half ? (uint)(unchecked((ushort)a) | unchecked((uint)(ushort)b << 16))
                : unchecked((uint)a | ((ulong)(uint)b << 32));
            object expected = half ? unsigned ? (object)(uint)bits : unchecked((int)bits)
                : unsigned ? (object)bits : unchecked((long)bits);
            Assert.That(run.Invoke(null, [values, (long)(n % 3) - 1]), Is.EqualTo(expected));
        }
        Assert.That(() => run.Invoke(null, [values, 2L]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<IndexOutOfRangeException>());
        Assert.That(() => run.Invoke(null, [null, -1L]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
    }
}
