using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ImplicitFrameWriteTests
{
    [TestCase(false)] [TestCase(true)]
    public void WordComparisonCannotTruncateAnEarlierWholeFieldRead(bool ordered)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var pairDef = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Pair" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        pairDef.InjectFieldContext("Low", t.SystemInt32Type, FieldAttributes.Public);
        pairDef.InjectFieldContext("High", t.SystemInt32Type, FieldAttributes.Public);
        var pair = new GenericInstanceTypeAnalysisContext(pairDef, []);
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Owner" + Guid.NewGuid().ToString("N"),
            t.SystemObjectType, TypeAttributes.Public);
        var field = owner.InjectFieldContext("Value", pair, FieldAttributes.Public);
        var method = owner.InjectMethodContext("Run", pair, MethodAttributes.Public | MethodAttributes.Static, owner);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new(null, "P"), owner) { ParameterIndex = 0 };
        var value = new LocalVariable("value", new(null, "X"), t.SystemInt32Type);
        var flag = new LocalVariable("flag", new(null, "F"), t.SystemBooleanType);
        var read = new Instruction(0, OpCode.Move, value, new FieldReference(field, input, 16))
        { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, ordered) };
        var ret = new Instruction(3, OpCode.Return, value);
        method.ControlFlowGraph = new([read, new(1, OpCode.CheckLess, flag, value, new Immediate(0)) { IntegerComparisonWidth = 32 },
            new(2, OpCode.ConditionalJump, ret, flag), ret]);
        method.ParameterLocals = [input]; method.Locals = [input, value, flag]; method.AnalysisWarnings = [];
        Assert.That(NativeIntegerLoadRecovery.Run(method), Is.EqualTo(!ordered));
        if (ordered) return;
        Assert.That(NativeIntegerLoadRecovery.Run(method), Is.False);
        Assert.That(PackedIntegerOperandRecovery.Run(method), Is.True);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        var clr = run.GetParameters()[0].ParameterType;
        foreach (var low in new[] { 0, -1, int.MinValue, int.MaxValue })
        {
            var obj = Activator.CreateInstance(clr)!; var supplied = Activator.CreateInstance(run.ReturnType)!;
            run.ReturnType.GetField("Low")!.SetValue(supplied, low); run.ReturnType.GetField("High")!.SetValue(supplied, ~low);
            clr.GetField("Value")!.SetValue(obj, supplied);
            var actual = run.Invoke(null, [obj])!;
            Assert.That(run.ReturnType.GetField("Low")!.GetValue(actual), Is.EqualTo(low));
            Assert.That(run.ReturnType.GetField("High")!.GetValue(actual), Is.EqualTo(~low));
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void InteriorReadKeepsItsWholeWriteBeforeTypeInference(bool overwrite)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "WholeWrite" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < 4; i++) owner.InjectFieldContext("Part" + i, t.SystemInt64Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var method = owner.InjectMethodContext("Run", t.SystemInt64Type, MethodAttributes.Public | MethodAttributes.Static, type, type);
        var a = new Register(null, "ARG0"); var b = new Register(null, "ARG1");
        var frame = new Register(null, "stack_-80"); var tail = new Register(null, "stack_-68");
        var first = new Instruction(0, OpCode.Move, frame, a) { AggregateStoreSize = 32 };
        var second = new Instruction(1, OpCode.Move, frame, b) { AggregateStoreSize = 32 };
        var read = new Instruction(2, OpCode.Move, new Register(null, "RESULT"), tail)
        { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
        method.ControlFlowGraph = new(overwrite ? [first, second, read, new(3, OpCode.Return, new Register(null, "RESULT"))]
            : [first, read, new(3, OpCode.Return, new Register(null, "RESULT"))]);
        method.ParameterOperands = [a, b]; method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method); method.AnalysisWarnings = [];
        // The cleanup precedes return-type propagation in the real pipeline.
        SsaSimplifier.Run(method); DeadCodeEliminator.Run(method);
        Assert.That((overwrite ? second : first).OpCode, Is.EqualTo(OpCode.Move));
        if (overwrite) Assert.That(first.OpCode, Is.EqualTo(OpCode.Nop), "An older write must not be kept by a later cell version.");
        LocalVariables.ResolveTypesAndFields(method);
        Assert.That(method.ControlFlowGraph.Instructions.SelectMany(i => i.Operands)
            .OfType<FieldReference>().Any(f => f.Field.Name == "Part3"), Is.True);
        SsaForm.Remove(method); CopyCoalescer.Run(method); Simplifier.Simplify(method);
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        var clr = run.GetParameters()[0].ParameterType;
        foreach (var value in new[] { 0L, -1L, long.MinValue, long.MaxValue })
        {
            var left = Activator.CreateInstance(clr)!; var right = Activator.CreateInstance(clr)!;
            clr.GetField("Part3")!.SetValue(left, value); clr.GetField("Part3")!.SetValue(right, ~value);
            Assert.That(run.Invoke(null, [left, right]), Is.EqualTo(overwrite ? ~value : value));
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void UnusedOrOverwrittenInteriorCellsDoNotKeepAWholeStore(bool overwrite)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "DeadWhole" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        var method = owner.InjectMethodContext("Run", t.SystemInt64Type, MethodAttributes.Public | MethodAttributes.Static);
        var frame = new Register(null, "stack_-40"); var tail = new Register(null, "stack_-28");
        var store = new Instruction(0, OpCode.Move, frame, new Immediate(7)) { AggregateStoreSize = 32 };
        var cell = new Instruction(1, OpCode.Move, tail, new Immediate(9)) { MemoryAccessSize = 8 };
        method.ControlFlowGraph = new(overwrite ? [store, cell, new(2, OpCode.Return, tail)]
            : [store, new(1, OpCode.Move, new Register(null, "UNUSED"), tail), new(2, OpCode.Return)]);
        method.ParameterOperands = []; method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method);
        DeadCodeEliminator.Run(method);
        Assert.That(store.OpCode, Is.EqualTo(OpCode.Nop));
    }
}
