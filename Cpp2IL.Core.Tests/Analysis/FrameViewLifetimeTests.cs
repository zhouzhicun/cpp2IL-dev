using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameViewLifetimeTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, string register, TypeAnalysisContext? type = null, int version = 0)
        => new(name, new Register(null, register, version), type);
    private sealed record Flow(MethodAnalysisContext Method, Instruction RootWrite, Instruction ScalarWrite, Instruction ScalarRead, Instruction OldRead, LocalVariable Payload);
    private Flow Build(string scalar, string clobber)
    {
        var t = _app.SystemTypes; var number = scalar == "double" ? t.SystemDoubleType : t.SystemInt64Type;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "FrameView" + Guid.NewGuid().ToString("N"), t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("Prefix", t.SystemInt64Type, FieldAttributes.Public); owner.InjectFieldContext("Current", t.SystemObjectType, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var observation = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Observation" + Guid.NewGuid().ToString("N"), t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        var oldField = observation.InjectFieldContext("Previous", t.SystemObjectType, FieldAttributes.Public);
        var newField = observation.InjectFieldContext("Next", number, FieldAttributes.Public);
        var resultType = new GenericInstanceTypeAnalysisContext(observation, []);
        var method = owner.InjectMethodContext("Run", resultType, MethodAttributes.Public | MethodAttributes.Static, type, number);
        var args = method.Parameters.Select((p, i) => L(p.ParameterName, "ARG" + i, p.ParameterType)).ToArray();
        var frame = L("frame", "stack_-40", type, 1); var before = L("before", "stack_-38", null, 1);
        var previous = L("previous", "PREVIOUS", t.SystemObjectType); var payload = L("payload", "stack_-38", number, 2);
        var scalarResult = L("next", "NEXT", number); var result = L("result", "RESULT", resultType);
        var root = L("replacement", clobber == "covering" ? "stack_-44" : "stack_-40", t.SystemInt64Type, 2);
        var init = new Instruction(0, OpCode.Move, frame, args[0]) { AggregateStoreSize = 16 };
        var readOld = new Instruction(1, OpCode.Move, previous, before) { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
        var rootWrite = new Instruction(2, OpCode.Move, root, new Immediate(77)) { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
        var write = new Instruction(3, OpCode.Move, payload, args[1]) { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, scalar == "double", false) };
        var read = new Instruction(4, OpCode.Move, scalarResult, payload) { IntegerMoveWidth = scalar == "double" ? 0 : 64 };
        List<Instruction> body = [init, readOld, rootWrite, write, read,
            new(5, OpCode.Move, new FieldReference(oldField, result, 0), previous), new(6, OpCode.Move, new FieldReference(newField, result, 8), scalarResult), new(7, OpCode.Return, result)];
        method.ControlFlowGraph = new ISILControlFlowGraph(body); method.ParameterLocals = args.ToList();
        method.Locals = [..args, frame, before, previous, root, payload, scalarResult, result]; method.AnalysisWarnings = [];
        if (clobber == "split")
        {
            var cfg = method.ControlFlowGraph; var first = cfg.Blocks.Single(b => b.Instructions.Contains(init));
            var rest = first.Instructions.Skip(2).ToList(); first.Instructions.RemoveRange(2, first.Instructions.Count - 2);
            var next = new Block { ID = cfg.Blocks.Max(b => b.ID) + 1, Instructions = rest, Predecessors = [first], Successors = first.Successors.ToList() };
            foreach (var successor in next.Successors) { successor.Predecessors.Remove(first); successor.Predecessors.Add(next); }
            first.Successors = [next]; first.Instructions.Add(new(-1, OpCode.Jump, next)); cfg.Blocks.Add(next);
            first.CalculateBlockType(); next.CalculateBlockType();
        }
        return new(method, rootWrite, write, read, readOld, payload);
    }

    [Test]
    public void ReusedFrameBytesKeepIndependentValuesThroughGeneratedIl([Values("long", "double")] string scalar,
        [Values("direct", "covering", "split", "consumed")] string clobber)
    {
        var f = Build(scalar, clobber);
        StructSlotFieldTyping.Run(f.Method);
        Assert.That(f.OldRead.Operands[1], Is.TypeOf<FieldReference>());
        Assert.That(f.ScalarWrite.Operands[0], Is.SameAs(f.Payload));
        Assert.That(f.ScalarRead.Operands[1], Is.SameAs(f.Payload));
        if (clobber == "consumed") { f.RootWrite.OpCode = OpCode.Nop; f.RootWrite.SetOperands(); }
        StructSlotFieldTyping.Run(f.Method);
        Assert.That(f.ScalarWrite.Operands[0], Is.SameAs(f.Payload), "consuming the newer native root must not revive an older aggregate view");
        DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!; var random = new Random(362);
        for (var trial = 0; trial < 3000; trial++)
        {
            var original = Activator.CreateInstance(run.GetParameters()[0].ParameterType)!;
            var old = trial % 5 == 0 ? null : new object(); var prefix = random.NextInt64(long.MinValue, long.MaxValue);
            original.GetType().GetField("Prefix")!.SetValue(original, prefix); original.GetType().GetField("Current")!.SetValue(original, old);
            var bits = random.NextInt64(long.MinValue, long.MaxValue);
            object value = scalar == "double" ? (object)BitConverter.Int64BitsToDouble(bits) : bits;
            var actual = run.Invoke(null, [original, value])!;
            Assert.That(actual.GetType().GetField("Previous")!.GetValue(actual), Is.SameAs(old));
            var next = actual.GetType().GetField("Next")!.GetValue(actual)!;
            Assert.That(scalar == "double" ? BitConverter.DoubleToInt64Bits((double)next) : (long)next, Is.EqualTo(bits));
            Assert.That(original.GetType().GetField("Current")!.GetValue(original), Is.SameAs(old));
            Assert.That(original.GetType().GetField("Prefix")!.GetValue(original), Is.EqualTo(prefix));
        }
    }

    [TestCase("same-root", false)] [TestCase("covering-root", false)] [TestCase("adjacent", true)]
    [TestCase("after-root", true)] [TestCase("unknown-overlap", false)]
    public void AFieldViewNeedsAnUnchangedPhysicalRoot(string shape, bool expected)
    {
        var f = Build("long", "direct"); var cfg = f.Method.ControlFlowGraph!;
        // Only observe the older view, without a replacement payload store.
        var block = cfg.Blocks.Single(b => b.Instructions.Contains(f.RootWrite));
        block.Instructions.Remove(f.ScalarWrite); block.Instructions.Remove(f.ScalarRead);
        block.Instructions.Remove(f.OldRead); block.Instructions.Insert(block.Instructions.IndexOf(f.RootWrite) + 1, f.OldRead);
        var offset = shape == "covering-root" ? "stack_-44" : shape is "adjacent" or "unknown-overlap" ? "stack_-48" : shape == "after-root" ? "stack_-30" : "stack_-40";
        f.RootWrite.SetOperand(0, L("replacement", offset, _app.SystemTypes.SystemInt64Type, 2));
        if (shape == "unknown-overlap") { f.RootWrite.MemoryAccessSize = 0; f.RootWrite.NativeMemoryAccess = null; }
        StructSlotFieldTyping.Run(f.Method);
        Assert.That(f.OldRead.Operands[1] is FieldReference, Is.EqualTo(expected));
    }

    [TestCase(false)] [TestCase(true)]
    public void EveryIncomingPathMustPreserveTheView(bool overwriteOnOneEdge)
    {
        var f = Build("long", "direct"); var cfg = f.Method.ControlFlowGraph!;
        var block = cfg.Blocks.Single(b => b.Instructions.Contains(f.RootWrite));
        var origin = block.Instructions[0]; block.Instructions = [origin];
        foreach (var successor in block.Successors) successor.Predecessors.Remove(block); block.Successors.Clear();
        var join = new Block { ID = 90, Instructions = [f.OldRead, new(-1, OpCode.Return)] };
        for (var i = 0; i < 2; i++)
        {
            var edge = new Block { ID = 80 + i, Predecessors = [block], Successors = [join] };
            if (i == 1 && overwriteOnOneEdge) edge.Instructions.Add(f.RootWrite);
            edge.Instructions.Add(new(-1, OpCode.Jump, join)); block.Successors.Add(edge); join.Predecessors.Add(edge); cfg.Blocks.Add(edge);
        }
        cfg.Blocks.Add(join); join.Successors.Add(cfg.ExitBlock); cfg.ExitBlock.Predecessors.Add(join);
        StructSlotFieldTyping.Run(f.Method);
        Assert.That(f.OldRead.Operands[1] is FieldReference, Is.EqualTo(!overwriteOnOneEdge));
    }

    [Test]
    public void ConsumingNewerDefinitionsCannotReviveHiddenOlderViews()
    {
        var f = Build("long", "direct"); var block = f.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(f.RootWrite));
        var first = block.Instructions[0]; var old = (LocalVariable)first.Operands[0];
        var newer = L("newer", "stack_-40", old.Type, 2);
        var replacement = new Instruction(8, OpCode.Move, newer, f.Method.ParameterLocals[0]) { AggregateStoreSize = 16 };
        block.Instructions.Insert(block.Instructions.IndexOf(f.RootWrite), replacement);
        StructSlotFieldTyping.Run(f.Method);
        Assert.That(f.ScalarWrite.Operands[0], Is.SameAs(f.Payload));
        foreach (var consumed in new[] { replacement, f.RootWrite }) { consumed.OpCode = OpCode.Nop; consumed.SetOperands(); }
        StructSlotFieldTyping.Run(f.Method);
        Assert.That(f.ScalarWrite.Operands[0], Is.SameAs(f.Payload));
        Assert.That(f.ScalarRead.Operands[1], Is.SameAs(f.Payload));
    }

    [TestCase(8, false)] [TestCase(16, true)]
    public void AnOverlappingWholeValueEndsTheOlderView(int relativeOffset, bool expected)
    {
        var f = Build("long", "direct"); var block = f.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(f.RootWrite));
        block.Instructions.Remove(f.ScalarWrite); block.Instructions.Remove(f.ScalarRead); block.Instructions.Remove(f.OldRead);
        block.Instructions.Insert(block.Instructions.IndexOf(f.RootWrite) + 1, f.OldRead);
        // The source is not the declared field type. This is storage reuse, not a nested-field update.
        var t = _app.SystemTypes;
        var other = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Other" + Guid.NewGuid().ToString("N"), t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        other.InjectFieldContext("A", t.SystemInt64Type, FieldAttributes.Public); other.InjectFieldContext("B", t.SystemInt64Type, FieldAttributes.Public);
        var assigned = L("assigned", "ASSIGNED", new GenericInstanceTypeAnalysisContext(other, []));
        f.RootWrite.SetOperands(L("replacement", relativeOffset == 8 ? "stack_-38" : "stack_-30", null, 2), assigned);
        f.RootWrite.AggregateStoreSize = 16;
        StructSlotFieldTyping.Run(f.Method);
        Assert.That(f.OldRead.Operands[1] is FieldReference, Is.EqualTo(expected));
    }

    [TestCase(0)] [TestCase(8)]
    public void ADeclaredNestedWriteKeepsUntouchedSiblingFields(int innerOffset)
    {
        var t = _app.SystemTypes;
        InjectedTypeAnalysisContext Owner(string name) => new(_app.Assemblies.First(), "Independent", name + Guid.NewGuid().ToString("N"), t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        var inner = Owner("Inner"); inner.InjectFieldContext("A", t.SystemInt64Type, FieldAttributes.Public); inner.InjectFieldContext("B", t.SystemInt64Type, FieldAttributes.Public);
        var innerType = new GenericInstanceTypeAnalysisContext(inner, []);
        var outer = Owner("Outer"); if (innerOffset != 0) outer.InjectFieldContext("Prefix", t.SystemInt64Type, FieldAttributes.Public);
        outer.InjectFieldContext("Inner", innerType, FieldAttributes.Public); outer.InjectFieldContext("Tail", t.SystemObjectType, FieldAttributes.Public);
        var outerType = new GenericInstanceTypeAnalysisContext(outer, []);
        var observation = Owner("NestedObservation"); var oldField = observation.InjectFieldContext("Tail", t.SystemObjectType, FieldAttributes.Public);
        var newField = observation.InjectFieldContext("Updated", t.SystemInt64Type, FieldAttributes.Public); var resultType = new GenericInstanceTypeAnalysisContext(observation, []);
        var method = outer.InjectMethodContext("Run", resultType, MethodAttributes.Public | MethodAttributes.Static, outerType, innerType);
        var args = method.Parameters.Select((p, i) => L(p.ParameterName, "ARG" + i, p.ParameterType)).ToArray();
        var frame = L("outer", "stack_-40", outerType, 1); var child = L("child", innerOffset == 0 ? "stack_-40" : "stack_-38", innerType, 2);
        var sibling = L("tail", innerOffset == 0 ? "stack_-30" : "stack_-28", t.SystemObjectType, 1);
        var updated = L("updated", innerOffset == 0 ? "stack_-38" : "stack_-30", t.SystemInt64Type, 2);
        var tail = L("tailValue", "TAIL", t.SystemObjectType); var number = L("number", "NUMBER", t.SystemInt64Type); var result = L("result", "RESULT", resultType);
        var readSibling = new Instruction(2, OpCode.Move, tail, sibling) { MemoryAccessSize = 8 };
        var readChild = new Instruction(3, OpCode.Move, number, updated) { MemoryAccessSize = 8 };
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, OpCode.Move, frame, args[0]) { AggregateStoreSize = innerOffset + 24 },
            new(1, OpCode.Move, child, args[1]) { AggregateStoreSize = 16 }, readSibling, readChild,
            new(4, OpCode.Move, new FieldReference(oldField, result, 0), tail), new(5, OpCode.Move, new FieldReference(newField, result, 8), number), new(6, OpCode.Return, result)]);
        method.ParameterLocals = args.ToList(); method.Locals = [..args, frame, child, sibling, updated, tail, number, result]; method.AnalysisWarnings = [];
        StructSlotFieldTyping.Run(method);
        Assert.That(readSibling.Operands[1], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)readSibling.Operands[1]).Local, Is.SameAs(frame));
        Assert.That(readChild.Operands[1], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)readChild.Operands[1]).Local, Is.SameAs(child));
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!; var random = new Random(366 + innerOffset);
        for (var trial = 0; trial < 3000; trial++)
        {
            var original = Activator.CreateInstance(run.GetParameters()[0].ParameterType)!; var assigned = Activator.CreateInstance(run.GetParameters()[1].ParameterType)!;
            var old = trial % 5 == 0 ? null : new object(); var a = random.NextInt64(long.MinValue, long.MaxValue); var b = random.NextInt64(long.MinValue, long.MaxValue);
            original.GetType().GetField("Tail")!.SetValue(original, old);
            assigned.GetType().GetField("A")!.SetValue(assigned, a); assigned.GetType().GetField("B")!.SetValue(assigned, b);
            var actual = run.Invoke(null, [original, assigned])!;
            Assert.That(actual.GetType().GetField("Tail")!.GetValue(actual), Is.SameAs(old));
            Assert.That(actual.GetType().GetField("Updated")!.GetValue(actual), Is.EqualTo(b));
            Assert.That(original.GetType().GetField("Tail")!.GetValue(original), Is.SameAs(old));
            Assert.That(assigned.GetType().GetField("A")!.GetValue(assigned), Is.EqualTo(a));
            Assert.That(assigned.GetType().GetField("B")!.GetValue(assigned), Is.EqualTo(b));
        }
    }

    [Test]
    public void OneInstructionCanReadTheNewChildAndTheUnchangedSibling()
    {
        var t = _app.SystemTypes;
        var inner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "PartialInner" + Guid.NewGuid().ToString("N"), t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        inner.InjectFieldContext("A", t.SystemInt64Type, FieldAttributes.Public); inner.InjectFieldContext("B", t.SystemInt64Type, FieldAttributes.Public);
        var innerType = new GenericInstanceTypeAnalysisContext(inner, []);
        var outer = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "PartialOuter" + Guid.NewGuid().ToString("N"), t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        outer.InjectFieldContext("Inner", innerType, FieldAttributes.Public); outer.InjectFieldContext("Tail", t.SystemInt64Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(outer, []);
        var method = outer.InjectMethodContext("Run", t.SystemInt64Type, MethodAttributes.Public | MethodAttributes.Static, type, innerType);
        var args = method.Parameters.Select((p, i) => L(p.ParameterName, "ARG" + i, p.ParameterType)).ToArray();
        var old = L("old", "stack_-40", type, 1); var child = L("child", "stack_-40", innerType, 2);
        var innerCell = L("newB", "stack_-38", t.SystemInt64Type, 2); var sibling = L("tail", "stack_-30", t.SystemInt64Type, 1);
        var result = L("result", "RESULT", t.SystemInt64Type);
        var add = new Instruction(2, OpCode.Add, result, innerCell, sibling) { IntegerArithmeticWidth = 64 };
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, OpCode.Move, old, args[0]) { AggregateStoreSize = 24 }, new(1, OpCode.Move, child, args[1]) { AggregateStoreSize = 16 }, add, new(3, OpCode.Return, result)]);
        method.ParameterLocals = args.ToList(); method.Locals = [..args, old, child, innerCell, sibling, result]; method.AnalysisWarnings = [];
        StructSlotFieldTyping.Run(method);
        Assert.That(add.Operands[1], Is.TypeOf<FieldReference>()); Assert.That(add.Operands[2], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)add.Operands[1]).Local, Is.SameAs(child)); Assert.That(((FieldReference)add.Operands[2]).Local, Is.SameAs(old));
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!; var random = new Random(366);
        for (var trial = 0; trial < 3000; trial++)
        {
            var a = Activator.CreateInstance(run.GetParameters()[0].ParameterType)!; var b = Activator.CreateInstance(run.GetParameters()[1].ParameterType)!;
            var tail = random.NextInt64(long.MinValue, long.MaxValue); var updated = random.NextInt64(long.MinValue, long.MaxValue);
            a.GetType().GetField("Tail")!.SetValue(a, tail); b.GetType().GetField("B")!.SetValue(b, updated);
            Assert.That(run.Invoke(null, [a, b]), Is.EqualTo(unchecked(tail + updated)));
        }
    }
}
