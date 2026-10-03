using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ExplicitAddressCopyTests
{
    [TestCase("register")] [TestCase("frame")]
    [TestCase("narrow")] [TestCase("ordered")] [TestCase("deref")]
    [TestCase("redefined")] [TestCase("address_taken")] [TestCase("conflict")]
    public void ReceiverCopyKeepsTheOriginalReferent(string shape)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "RefCopy" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("A", t.SystemInt32Type, FieldAttributes.Public);
        owner.InjectFieldContext("B", t.SystemInt32Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var reference = new ByRefTypeAnalysisContext(type);
        var method = owner.InjectMethodContext("Run", t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, reference, t.SystemInt32Type);
        var arg = new LocalVariable("arg", new(null, "X0"), reference) { ParameterIndex = 0 };
        var number = new LocalVariable("number", new(null, "W1"), t.SystemInt32Type) { ParameterIndex = 1 };
        var frame = new LocalVariable("frame", new(null, "stack_-40_v1"), reference);
        var alias = new LocalVariable("alias", new(null, "X19"), shape == "conflict" ? t.SystemObjectType : type);
        var result = new LocalVariable("result", new(null, "W0"), t.SystemInt32Type);
        List<Instruction> body = [];
        var usesFrame = shape is "frame" or "ordered";
        if (usesFrame) body.Add(new(0, OpCode.Move, frame, arg)
            { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) });
        var copy = new Instruction(1, OpCode.Move, alias, usesFrame ? frame : shape == "deref" ? new MemoryOperand(arg) : arg)
            { IntegerMoveWidth = shape == "narrow" ? 32 : 64, Address = 0x1234 };
        if (usesFrame) { copy.IntegerMoveWidth = 0; copy.MemoryAccessSize = 8; copy.NativeMemoryAccess = new(8, 64, false, false, shape == "ordered"); }
        body.Add(copy);
        if (shape == "redefined") body.Add(new(2, OpCode.Move, alias, new Immediate(0)));
        if (shape == "address_taken") body.Add(new(3, OpCode.Move, result, new AddressOf(alias)));
        var second = GenericInstanceFieldLayout.Layout(type, 8).Last().Field;
        body.Add(new(4, OpCode.Move, new FieldReference(second, alias, 4), number));
        body.Add(new(5, OpCode.Move, result, new FieldReference(second, arg, 4)));
        body.Add(new(6, OpCode.Return, result));
        method.ControlFlowGraph = new(body); method.Locals = [arg, number, frame, alias, result];
        method.ParameterLocals = [arg, number]; method.AnalysisWarnings = [];
        Assert.That(ExplicitAddressCopyRecovery.Run(method), Is.EqualTo(shape is "register" or "frame"));
        if (shape is not ("register" or "frame")) return;
        Assert.That(ExplicitAddressCopyRecovery.Run(method), Is.False);
        Assert.That(copy.Address, Is.EqualTo(0x1234));
        Assert.That(alias.Type, Is.SameAs(reference));
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        var input = Activator.CreateInstance(run.GetParameters()[0].ParameterType.GetElementType()!)!;
        input.GetType().GetField("A")!.SetValue(input, 987);
        foreach (var value in new[] { int.MinValue, -1, 0, 123, int.MaxValue })
        {
            object[] arguments = [input, value];
            Assert.That(run.Invoke(null, arguments), Is.EqualTo(value));
            Assert.That(arguments[0].GetType().GetField("B")!.GetValue(arguments[0]), Is.EqualTo(value));
            Assert.That(arguments[0].GetType().GetField("A")!.GetValue(arguments[0]), Is.EqualTo(987));
        }
    }
}
