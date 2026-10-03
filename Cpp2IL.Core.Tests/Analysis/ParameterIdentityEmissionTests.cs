using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ParameterIdentityEmissionTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Load() => app = TestGameLoader.LoadSimple2019Game();

    private MethodAnalysisContext Method(TypeAnalysisContext result, TypeAnalysisContext[] parameters, string name, bool instance = false)
    {
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "Parameters" + Guid.NewGuid().ToString("N"),
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", result, MethodAttributes.Public | (instance ? 0 : MethodAttributes.Static), parameters);
        foreach (var p in method.Parameters) p.Name = name;
        method.ParameterLocals = parameters.Select((p, i) => new LocalVariable(name, new(null, "ARG" + i), p) { ParameterIndex = i }).ToList();
        if (instance) method.ParameterLocals.Insert(0, new("this", new(null, "SELF"), owner) { IsThis = true });
        method.Locals = [..method.ParameterLocals]; method.AnalysisWarnings = [];
        return method;
    }

    [TestCase("", false, false)] [TestCase("same", false, false)]
    [TestCase("", true, false)] [TestCase("same", true, true)]
    public void DuplicateNamesPreserveIntegerAndFloatingArgumentOrdinals(string name, bool floating, bool instance)
    {
        var type = floating ? app.SystemTypes.SystemDoubleType : app.SystemTypes.SystemInt32Type;
        var method = Method(type, [app.SystemTypes.SystemObjectType, type, app.SystemTypes.SystemInt32Type], name, instance);
        var value = method.ParameterLocals.Single(p => p.ParameterIndex == 1);
        method.ControlFlowGraph = new([new(0, OpCode.Return, value)]);
        // Only used incoming arguments need survive cleanup, and their display names may change.
        method.ParameterLocals = method.ParameterLocals.Where(p => p.IsThis || p == value).ToList();
        value.Name = name == "same" ? "renamed" : name;
        var runtime = new AggregateExecutionHarness(app).Emit(method);
        object input = floating ? (object)123.625 : 123;
        Assert.That(runtime.GetMethod("Run")!.Invoke(instance ? Activator.CreateInstance(runtime) : null, [new object(), input, 999]), Is.EqualTo(input));
    }

    [TestCase(false)] [TestCase(true)]
    public void StoresAndAddressesUseTheSameArgumentIdentity(bool address)
    {
        var t = app.SystemTypes.SystemInt32Type;
        var method = Method(t, [t, t], "");
        var first = method.ParameterLocals[0]; var second = method.ParameterLocals[1];
        var result = new LocalVariable("result", new(null, "RESULT"), t);
        var pointer = new LocalVariable("pointer", new(null, "POINTER"), new ByRefTypeAnalysisContext(t));
        method.Locals.AddRange([result, pointer]);
        method.ControlFlowGraph = address
            ? new([new(0, OpCode.Move, pointer, new AddressOf(second)), new(1, OpCode.WriteMemory, t, new MemoryOperand(pointer), new Immediate(7))
                    { NativeMemoryAccess = new(4, 32, false, false, false) },
                new(2, OpCode.Subtract, result, first, second), new(3, OpCode.Return, result)])
            : new([new(0, OpCode.Move, second, new Immediate(7)), new(1, OpCode.Subtract, result, first, second), new(2, OpCode.Return, result)]);
        method.ParameterLocals.Reverse();
        Assert.That(new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!.Invoke(null, [43, 100]), Is.EqualTo(36));
    }

    [Test]
    public void OrdinaryLocalWithParameterNameRemainsIndependentStorage()
    {
        var t = app.SystemTypes.SystemInt32Type; var method = Method(t, [t], "same");
        var local = new LocalVariable("same", new(null, "LOCAL"), t);
        var result = new LocalVariable("result", new(null, "RESULT"), t);
        method.Locals.AddRange([local, result]);
        method.ControlFlowGraph = new([new(0, OpCode.Move, local, new Immediate(7)),
            new(1, OpCode.Add, result, method.ParameterLocals[0], local), new(2, OpCode.Return, result)]);
        Assert.That(new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!.Invoke(null, [43]), Is.EqualTo(50));
    }

    [Test]
    public void StructFieldOwnerUsesTheCorrectArgumentAddress()
    {
        var t = app.SystemTypes.SystemInt32Type;
        var value = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "Value" + Guid.NewGuid().ToString("N"),
            app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        var field = value.InjectFieldContext("Value", t, FieldAttributes.Public);
        var method = Method(t, [app.SystemTypes.SystemObjectType, value], "");
        var result = new LocalVariable("result", new(null, "RESULT"), t); method.Locals.Add(result);
        method.ControlFlowGraph = new([new(0, OpCode.Move, result, new FieldReference(field, method.ParameterLocals[1], 0)), new(1, OpCode.Return, result)]);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        var input = Activator.CreateInstance(run.GetParameters()[1].ParameterType)!;
        input.GetType().GetField("Value")!.SetValue(input, 76543);
        Assert.That(run.Invoke(null, [new object(), input]), Is.EqualTo(76543));
    }

    [Test]
    public void ByReferenceParameterPreservesCallerStorage()
    {
        var t = app.SystemTypes.SystemInt32Type;
        var method = Method(t, [app.SystemTypes.SystemObjectType, new ByRefTypeAnalysisContext(t)], "");
        var value = method.ParameterLocals[1]; var result = new LocalVariable("result", new(null, "RESULT"), t);
        method.Locals.Add(result);
        method.ControlFlowGraph = new([new(0, OpCode.WriteMemory, t, new MemoryOperand(value), new Immediate(37))
                { NativeMemoryAccess = new(4, 32, false, false, false) },
            new(1, OpCode.Move, result, new MemoryOperand(value)), new(2, OpCode.Return, result)]);
        var args = new object[] { new object(), 100 };
        Assert.That(new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!.Invoke(null, args), Is.EqualTo(37));
        Assert.That(args[1], Is.EqualTo(37));
    }

    [TestCase(false)] [TestCase(true)]
    public void MissingOrdinalsUseOnlyKnownAbiPositionsOrACompleteOrderedSignature(bool partial)
    {
        var t = app.SystemTypes.SystemInt32Type; var method = Method(t, [t, t, t], "");
        var middle = method.ParameterLocals[1]; middle.ParameterIndex = -1;
        if (partial)
        {
            method.ParameterOperands = method.ParameterLocals.Select(p => (IOperand)p.Register).ToList();
            method.ParameterLocals = [middle];
        }
        method.ControlFlowGraph = new([new(0, OpCode.Return, middle)]);
        Assert.That(new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!.Invoke(null, [100, 765, 300]), Is.EqualTo(765));
    }

    [Test]
    public void MissingOrdinalInPartialSignatureIsRejectedInsteadOfGuessingByName()
    {
        var t = app.SystemTypes.SystemInt32Type; var method = Method(t, [t, t], "");
        var last = method.ParameterLocals[1]; last.ParameterIndex = -1; method.ParameterLocals = [last];
        method.ControlFlowGraph = new([new(0, OpCode.Return, last)]);
        Assert.Throws<InvalidOperationException>(() => new AggregateExecutionHarness(app).Emit(method));
    }

    [Test]
    public void DefaultStructAssignmentInitializesTheArgumentSlot()
    {
        var t = app.SystemTypes.SystemInt32Type;
        var value = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "Reset" + Guid.NewGuid().ToString("N"),
            app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        value.InjectFieldContext("Value", t, FieldAttributes.Public);
        var method = Method(value, [value], ""); var parameter = method.ParameterLocals[0];
        method.ControlFlowGraph = new([new(0, OpCode.Move, parameter, new Immediate(0)), new(1, OpCode.Return, parameter)]);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        var input = Activator.CreateInstance(run.GetParameters()[0].ParameterType)!;
        input.GetType().GetField("Value")!.SetValue(input, 76543);
        var output = run.Invoke(null, [input])!;
        Assert.That(output.GetType().GetField("Value")!.GetValue(output), Is.EqualTo(0));
        Assert.That(input.GetType().GetField("Value")!.GetValue(input), Is.EqualTo(76543));
    }
}
