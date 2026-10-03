using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public static class InlineConstructorObserver
{
    public static int Calls;
    public static object? Receiver;
    public static Exception? Failure;
    public static object?[] Snapshot = [];
    public static void Record(object receiver) { Calls++; Receiver = receiver; Snapshot = receiver.GetType().GetFields().Select(f => f.GetValue(receiver)).ToArray(); if (Failure != null) throw Failure; }
}

public partial class InlinedConstructorRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static Register R(string name) => new(null, name);
    private static Instruction Copy(IOperand to, IOperand from, int width = 64) => new(-1, OpCode.Move, to, from) { IntegerMoveWidth = width };
    private static Instruction Memory(IOperand to, IOperand from, int bytes) => new(-1, OpCode.Move, to, from)
        { MemoryAccessSize = bytes, NativeMemoryAccess = new(bytes, bytes <= 4 ? 32 : 64, false, false, false) };
    private sealed record Fixture(InjectedTypeAnalysisContext Owner, MethodAnalysisContext Ctor, MethodAnalysisContext Base,
        FieldAnalysisContext[] Fields, List<Instruction> Native, List<IOperand> NativeParameters,
        MethodAnalysisContext Caller, List<Instruction> Body, Instruction Allocation, Instruction Call, LocalVariable[] Parameters);
    private Fixture Build(string shape = "plain", bool constant = false, TypeAnalysisContext[]? fieldTypes = null)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Unrelated", "Inline" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var types = fieldTypes ?? new[] { t.SystemInt32Type, t.SystemInt64Type, t.SystemObjectType };
        var fields = types.Select((type, i) => owner.InjectFieldContext("Field" + i, type, FieldAttributes.Public)).ToArray();
        for (var i = 0; i < fields.Length; i++) fields[i].Offset = 16 + i * 8;
        var ctor = owner.InjectMethodContext(".ctor", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, types);
        var baseCtor = t.SystemObjectType.Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 0);
        List<IOperand> registers = [R("X0"), R("X1"), R("X2"), R("X3")];
        List<Instruction> native = [new(-1, OpCode.ShiftStack, new Immediate(-64))];
        for (var i = 0; i < 4; i++) native.Add(Memory(new StackOffset(i * 8), R("X" + (19 + i)), 8));
        for (var i = 0; i < 3; i++) native.Add(Copy(R("X" + (19 + i)), registers[i + 1], i == 0 ? 32 : 64));
        native.Add(Copy(R("X22"), R("X0")));
        native.Add(Copy(R("X1"), new Immediate(0)));
        native.Add(new(-1, OpCode.CallVoid, baseCtor, R("X0"), R("X1")));
        for (var i = 0; i < 3; i++) native.Add(Memory(new MemoryOperand(R("X22"), addend: fields[i].Offset), R("X" + (19 + i)), i == 0 ? 4 : 8));
        for (var i = 0; i < 4; i++) native.Add(Memory(R("X" + (19 + i)), new StackOffset(i * 8), 8));
        native.Add(new(-1, OpCode.ShiftStack, new Immediate(64))); native.Add(new(-1, OpCode.Return));
        var caller = owner.InjectMethodContext("Run", t.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static, types);
        var parameters = types.Select((type, i) => new LocalVariable(caller.Parameters[i].ParameterName, R("ARG" + i), type) { ParameterIndex = i }).ToArray();
        var receiver = new LocalVariable("result", R("RESULT"), owner);
        var allocation = new Instruction(-1, OpCode.Newobj, receiver, owner);
        var baseCall = new Instruction(-1, OpCode.CallVoid, baseCtor, receiver);
        List<Instruction> body = [allocation];
        var failure = new Instruction(-1, OpCode.Throw, t.SystemExceptionType);
        if (shape is "guard" or "reversed")
        {
            var condition = new LocalVariable("isNull", R("NULL"), t.SystemBooleanType);
            body.Add(new(-1, OpCode.CheckEqual, condition, receiver, new Immediate(0)));
            body.Add(new(-1, OpCode.ConditionalJump, failure, condition));
        }
        if (shape == "alias")
        {
            var alias = new LocalVariable("alias", R("ALIAS"), owner); body.Add(Copy(alias, receiver)); receiver = alias; baseCall.SetOperand(1, alias);
        }
        body.Add(baseCall);
        for (var i = 0; i < 3; i++) body.Add(Memory(new FieldReference(fields[i], receiver, fields[i].Offset), constant && i == 0 ? new Immediate(-37) : parameters[i], i == 0 ? 4 : 8));
        if (shape == "reordered")
        {
            var firstStore = body.IndexOf(baseCall) + 1;
            (body[firstStore], body[firstStore + 2]) = (body[firstStore + 2], body[firstStore]);
        }
        if (shape == "extra-write") body.Add(Memory(new FieldReference(fields[1], receiver, fields[1].Offset), new Immediate(123456789), 8));
        if (shape == "pre-base")
        {
            var initial = native.First(i => i.Operands.FirstOrDefault() is MemoryOperand);
            native.Remove(initial); native.Insert(native.FindIndex(i => i.OpCode == OpCode.CallVoid), initial);
            var write = body.First(i => i.Operands.FirstOrDefault() is FieldReference);
            body.Remove(write); body.Insert(body.IndexOf(baseCall), write);
        }
        body.Add(new(-1, OpCode.Return, receiver));
        if (shape is "guard" or "reversed") body.Add(failure);
        var fixture = new Fixture(owner, ctor, baseCtor, fields, native, registers, caller, body, allocation, baseCall, parameters);
        Refresh(fixture);
        if (shape == "reversed")
        {
            var block = caller.ControlFlowGraph!.FindBlockByInstruction(baseCall)!;
            caller.ControlFlowGraph.Blocks.Remove(block); caller.ControlFlowGraph.Blocks.Insert(1, block);
        }
        return fixture;
    }
    private static void Refresh(Fixture f)
    {
        foreach (var branch in f.Body.Where(i => i.OpCode is OpCode.Jump or OpCode.ConditionalJump))
            if (branch.Operands[0] is Block block) branch.SetOperand(0, block.Instructions.First());
        for (var i = 0; i < f.Body.Count; i++) f.Body[i].Index = i;
        f.Caller.ControlFlowGraph = new(f.Body); f.Caller.ControlFlowGraph.MergeCallBlocks();
        f.Caller.ParameterLocals = f.Parameters.ToList();
        f.Caller.Locals = f.Body.SelectMany(i => i.Operands).OfType<LocalVariable>().Concat(f.Parameters).Distinct().ToList();
    }
    private static ConstructorInitializationSummary? Summary(Fixture f) => ConstructorInitializationSummary.Read(f.Ctor, f.Native, f.NativeParameters);

    [Test]
    public void ProvenInitializationConstructsTheAllocatedTypeExactlyOnce([Values("plain", "guard", "alias", "reversed", "extra-write", "pre-base", "reordered")] string shape,
        [Values(false, true)] bool constant)
    {
        var f = Build(shape, constant); var summary = Summary(f); Assert.That(summary, Is.Not.Null);
        Assert.That(ObjectConstructionRecovery.Run(f.Caller, m => ReferenceEquals(m, f.Ctor) ? summary : null), Is.True);
        Assert.That(f.Allocation.OpCode, Is.EqualTo(OpCode.ConstructObject)); Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(ObjectConstructionRecovery.Run(f.Caller, _ => summary), Is.False);
        var harness = new AggregateExecutionHarness(_app); var ctor = harness.Constructor(f.Ctor);
        for (var i = 0; i < 3; i++)
        {
            ctor.CilMethodBody!.Instructions.Add(CilOpCodes.Ldarg_0);
            ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, ctor.Parameters[i]);
            ctor.CilMethodBody.Instructions.Add(CilOpCodes.Stfld, ctor.DeclaringType!.Fields.Single(field => field.Name == f.Fields[i].Name));
            if (shape == "pre-base" && i == 0)
            {
                ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
                ctor.CilMethodBody.Instructions.Add(CilOpCodes.Call, ctor.DeclaringModule!.DefaultImporter.ImportMethod(typeof(InlineConstructorObserver).GetMethod("Record")!));
            }
        }
        if (shape != "pre-base")
        {
            ctor.CilMethodBody!.Instructions.Add(CilOpCodes.Ldarg_0);
            ctor.CilMethodBody.Instructions.Add(CilOpCodes.Call, ctor.DeclaringModule!.DefaultImporter.ImportMethod(typeof(InlineConstructorObserver).GetMethod("Record")!));
        }
        ctor.CilMethodBody!.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Caller).GetMethod("Run")!; var random = new Random(375);
        long[] edges = [0, -1, long.MinValue, long.MaxValue, 0x123456789abcdef];
        for (var trial = 0; trial < 3000; trial++)
        {
            var first = trial < 3 ? new[] { int.MinValue, int.MaxValue, 0 }[trial] : (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1);
            var second = trial < edges.Length ? edges[trial] : random.NextInt64(long.MinValue, long.MaxValue);
            object? third = trial % 7 == 0 ? null : new object(); var failure = trial % 41 == 0 ? new InvalidOperationException("constructor") : null;
            InlineConstructorObserver.Calls = 0; InlineConstructorObserver.Failure = failure; object? result = null; Exception? caught = null;
            try { result = run.Invoke(null, [first, second, third]); } catch (TargetInvocationException e) { caught = e.InnerException; }
            Assert.That(caught, Is.SameAs(failure)); Assert.That(InlineConstructorObserver.Calls, Is.EqualTo(1));
            var value = InlineConstructorObserver.Receiver!;
            Assert.That(value.GetType().GetField("Field0")!.GetValue(value), Is.EqualTo(constant ? -37 : first));
            Assert.That(value.GetType().GetField("Field1")!.GetValue(value), Is.EqualTo(shape == "pre-base" && failure != null ? 0 : shape == "extra-write" && failure == null ? 123456789 : second));
            Assert.That(value.GetType().GetField("Field2")!.GetValue(value), Is.SameAs(shape == "pre-base" && failure != null ? null : third));
            if (shape == "pre-base") Assert.That(InlineConstructorObserver.Snapshot, Is.EqualTo(new object?[] { constant ? -37 : first, 0L, null }));
            if (failure == null) Assert.That(result, Is.SameAs(value));
        }
    }

    [Test]
    public void EmptyDerivedConstructorStillPreservesAllocatedRuntimeType()
    {
        var f = Build();
        var constructor = f.Owner.InjectMethodContext(".ctor", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName);
        f.Native.RemoveAll(i => i.Operands.FirstOrDefault() is MemoryOperand);
        f.Body.RemoveAll(i => i.Operands.FirstOrDefault() is FieldReference);
        Refresh(f);
        var summary = ConstructorInitializationSummary.Read(constructor, f.Native, [R("X0")]);
        Assert.That(summary, Is.Not.Null);
        Assert.That(ObjectConstructionRecovery.Run(f.Caller, m => ReferenceEquals(m, constructor) ? summary : null), Is.True);
        Assert.That(f.Allocation.OpCode, Is.EqualTo(OpCode.ConstructObject));
        Assert.That(f.Allocation.Operands[1], Is.SameAs(constructor));
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.Nop));
    }

    [TestCase(false)] [TestCase(true)]
    public void MovingInitializerAcrossBaseCallDoesNotMatch(bool moveCaller)
    {
        var f = Build(moveCaller ? "plain" : "pre-base");
        var summary = Summary(f)!;
        var write = f.Body.First(i => i.Operands.FirstOrDefault() is FieldReference);
        f.Body.Remove(write); f.Body.Insert(f.Body.IndexOf(f.Call) + (moveCaller ? 0 : 1), write);
        Refresh(f);
        Assert.That(ObjectConstructionRecovery.Run(f.Caller, _ => summary), Is.False);
        Assert.That(f.Allocation.OpCode, Is.EqualTo(OpCode.Newobj));
    }

    [TestCase(true, 1, true)] [TestCase(false, 1, false)] [TestCase(true, 3, false)]
    public void OnlyCanonicalBooleanParameterMasksAreValuePreserving(bool boolean, int mask, bool accepted)
    {
        var t = _app.SystemTypes;
        var f = Build(fieldTypes: [boolean ? t.SystemBooleanType : t.SystemInt32Type, t.SystemInt64Type, t.SystemObjectType]);
        var copy = f.Native.Single(i => i.Destination is Register { Name: "X19" } && i.MemoryAccessSize == 0);
        copy.OpCode = OpCode.And; copy.SetOperands(R("X19"), R("X1"), new Immediate(mask)); copy.IntegerArithmeticWidth = 32;
        if (boolean)
        {
            var write = f.Native.First(i => i.Operands.FirstOrDefault() is MemoryOperand);
            write.MemoryAccessSize = 1; write.NativeMemoryAccess = new(1, 32, false, false, false);
        }
        Assert.That(Summary(f) != null, Is.EqualTo(accepted));
    }

    [TestCase("unknown-call")] [TestCase("two-calls")] [TestCase("branch")] [TestCase("read")]
    [TestCase("ordered")] [TestCase("unknown-width")] [TestCase("wrong-width")] [TestCase("cross-field")]
    [TestCase("volatile-source")] [TestCase("truncated-this")] [TestCase("truncated-reference")] [TestCase("unknown-copy")]
    [TestCase("unbalanced")] [TestCase("no-return")] [TestCase("early-return")]
    [TestCase("bad-hidden")] [TestCase("overlap-stack")] [TestCase("escape-this")] [TestCase("foreign-base")]
    public void NativeSummaryRequiresEveryEffectAndSourceToBeProved(string shape)
    {
        var f = Build(); var call = f.Native.Single(i => i.OpCode == OpCode.CallVoid); var store = f.Native.First(i => i.Operands.FirstOrDefault() is MemoryOperand);
        var at = f.Native.IndexOf(store);
        switch (shape)
        {
            case "unknown-call": call.SetOperand(0, new Immediate(123)); break;
            case "two-calls": f.Native.Insert(at, new(-1, OpCode.CallVoid, f.Base, R("X22"))); break;
            case "branch": f.Native.Insert(at, new(-1, OpCode.Jump, store)); break;
            case "read": f.Native.Insert(at, Memory(R("X9"), new MemoryOperand(R("X22"), addend: 16), 4)); break;
            case "ordered": store.NativeMemoryAccess = store.NativeMemoryAccess! with { Ordered = true }; break;
            case "unknown-width": store.NativeMemoryAccess = null; break;
            case "wrong-width": store.MemoryAccessSize = 8; break;
            case "cross-field": store.SetOperand(0, new MemoryOperand(R("X22"), addend: 17)); break;
            case "volatile-source": store.SetOperand(1, R("X1")); break;
            case "truncated-this": f.Native.Single(i => i.Destination is Register { Name: "X22" } && i.MemoryAccessSize == 0).IntegerMoveWidth = 32; break;
            case "truncated-reference": f.Native.Single(i => i.Destination is Register { Name: "X21" } && i.MemoryAccessSize == 0).IntegerMoveWidth = 32; break;
            case "unknown-copy": f.Native.Single(i => i.Destination is Register { Name: "X19" } && i.MemoryAccessSize == 0).IntegerMoveWidth = 0; break;
            case "unbalanced": f.Native[^2].SetOperand(0, new Immediate(32)); break;
            case "no-return": f.Native.RemoveAt(f.Native.Count - 1); break;
            case "early-return": f.Native.Insert(0, new(-1, OpCode.Return)); break;
            case "bad-hidden": call.SetOperand(2, new Immediate(77)); break;
            case "overlap-stack":
                f.Native.Insert(at, Memory(new StackOffset(48), R("X21"), 8));
                f.Native.Insert(at + 1, Memory(new StackOffset(52), new Immediate(0), 4));
                f.Native.Insert(at + 2, Memory(R("X21"), new StackOffset(48), 8)); break;
            case "escape-this": f.Native[at + 2].SetOperand(1, R("X22")); break;
            case "foreign-base": call.SetOperand(0, f.Ctor); break;
        }
        Assert.That(Summary(f), Is.Null);
    }

    [TestCase("field")] [TestCase("missing")] [TestCase("width")] [TestCase("ordered")]
    [TestCase("memory-source")] [TestCase("unknown-call")] [TestCase("escape")] [TestCase("partial")] [TestCase("ambiguous")]
    public void CallerMatchingNeverConsumesAnIncompleteInitialization(string shape)
    {
        var f = Build(); var summary = Summary(f)!; var at = f.Body.IndexOf(f.Call) + 1;
        switch (shape)
        {
            case "field": ((FieldReference)f.Body[at].Operands[0]).Field = f.Fields[1]; break;
            case "missing": f.Body.RemoveAt(at + 2); break;
            case "width": f.Body[at].MemoryAccessSize = 8; break;
            case "ordered": f.Body[at].NativeMemoryAccess = f.Body[at].NativeMemoryAccess! with { Ordered = true }; break;
            case "memory-source": f.Body[at].SetOperand(1, new MemoryOperand(f.Parameters[2])); break;
            case "unknown-call": f.Body.Insert(at, new(-1, OpCode.CallVoid, f.Ctor, f.Allocation.Destination!)); break;
            case "escape": f.Body.Insert(at, new(-1, OpCode.Move, new MemoryOperand(f.Parameters[2]), f.Allocation.Destination!)); break;
            case "partial": f.Body[at + 2].SetOperand(1, new LocalVariable("unknown", R("UNKNOWN"))); break;
            case "ambiguous": f.Owner.InjectMethodContext(".ctor", _app.SystemTypes.SystemVoidType, MethodAttributes.Public,
                _app.SystemTypes.SystemInt32Type, _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemObjectType); break;
        }
        Refresh(f); var before = string.Join("\n", f.Caller.ControlFlowGraph!.Instructions);
        Assert.That(ObjectConstructionRecovery.Run(f.Caller, _ => summary), Is.False);
        Assert.That(string.Join("\n", f.Caller.ControlFlowGraph.Instructions), Is.EqualTo(before));
    }

    [TestCase(16, false)] [TestCase(32, false)] [TestCase(128, false)] [TestCase(64, true)]
    public void ReceiverCopiesMustPreserveTheWholeObjectReference(int width, bool memory)
    {
        var f = Build("alias"); var summary = Summary(f)!;
        var copy = f.Body.Single(i => i.OpCode == OpCode.Move && i.Destination is LocalVariable);
        copy.IntegerMoveWidth = width;
        if (memory) copy.NativeMemoryAccess = new(8, 64, false, false, true);
        Refresh(f); var before = string.Join("\n", f.Caller.ControlFlowGraph!.Instructions);
        Assert.That(ObjectConstructionRecovery.Run(f.Caller, _ => summary), Is.False);
        Assert.That(string.Join("\n", f.Caller.ControlFlowGraph.Instructions), Is.EqualTo(before));
    }
}
