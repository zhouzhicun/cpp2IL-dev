using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ConstructorArgumentPlacementTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [Test]
    public void ValueConstructorArgumentsStayAfterTheirInputsWithoutInventingAnAllocation()
    {
        var t = _app.SystemTypes;
        var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Words",
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        definition.InjectFieldContext("Low", t.SystemUInt64Type, FieldAttributes.Public);
        definition.InjectFieldContext("High", t.SystemUInt64Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(definition, []);
        var callee = definition.InjectMethodContext(".ctor", t.SystemVoidType, MethodAttributes.Public, type);
        var method = definition.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Static);
        var storage = new LocalVariable("storage", new Register(null, "stack_-20"), type);
        var low = new LocalVariable("low", new Register(null, "X1"), t.SystemUInt64Type);
        var result = new LocalVariable("argument", new Register(null, "PAIR"), type);
        var producer = new Instruction(0, OpCode.Move, low, new Immediate(17));
        var pack = new Instruction(1, OpCode.PackIntegerPair, result, type, low, new Immediate(23));
        var call = new Instruction(2, OpCode.CallVoid, callee, new AddressOf(storage), result);
        method.ControlFlowGraph = new([producer, pack, call, new(3, OpCode.Return)]);
        Assert.That(IntegerPairArgumentRecovery.LowerPacks(method), Is.True);
        var instructions = method.ControlFlowGraph.Instructions;
        Assert.That(instructions.IndexOf(producer), Is.LessThan(instructions.IndexOf(pack)));
        Assert.That(instructions.IndexOf(pack), Is.LessThan(instructions.IndexOf(call)));
        Assert.That(instructions.Any(i => i.OpCode == OpCode.Newobj), Is.False);
        Assert.That(call.Operands[2], Is.SameAs(result));
    }

    [TestCase("stable", true)]
    [TestCase("parameter", true)]
    [TestCase("before_allocation", true)]
    [TestCase("late_input", false)]
    [TestCase("undefined_input", false)]
    [TestCase("redefined_input", false)]
    [TestCase("field_write", false)]
    [TestCase("escaped", false)]
    [TestCase("instance_mutation", false)]
    [TestCase("native_layout", false)]
    [TestCase("native_input", false)]
    [TestCase("late_argument_copy", false)]
    [TestCase("multiple_allocations", false)]
    public void ConstructorReceivesTheCompleteValueOnlyWhenInputsCanBePlacedBeforeAllocation(string shape, bool expected)
    {
        var types = _app.SystemTypes;
        var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Unrelated", "Payload",
            types.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        var firstField = definition.InjectFieldContext("Left", shape == "native_layout" ? types.SystemIntPtrType : types.SystemUInt64Type, FieldAttributes.Public);
        definition.InjectFieldContext("Right", types.SystemUInt64Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(definition, []);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Unrelated", "Consumer", types.SystemObjectType, TypeAttributes.Public);
        var caller = owner.InjectMethodContext("Run", types.SystemVoidType, MethodAttributes.Static);
        var ctor = owner.InjectMethodContext(".ctor", types.SystemVoidType, MethodAttributes.Public, type);
        LocalVariable Local(string name, TypeAnalysisContext t) => new(name, new Register(null, name), t);
        var whole = Local("whole", type);
        var high = Local("high", shape == "native_input" ? types.SystemIntPtrType : types.SystemUInt64Type);
        var result = Local("packed", type);
        var receiver = Local("object", owner);
        var producer = owner.InjectMethodContext("Make", type, MethodAttributes.Static);
        var instructions = new List<Instruction> { new(0, OpCode.Call, producer, whole) };
        var highDefinition = new Instruction(1, OpCode.Move, high, new Immediate(0x1234));
        if (shape == "parameter") caller.ParameterLocals.Add(high);
        else if (shape != "late_input" && shape != "undefined_input") instructions.Add(highDefinition);
        var allocation = new Instruction(3, OpCode.Newobj, receiver, owner);
        var pack = new Instruction(8, OpCode.PackIntegerPair, result, type, whole, high);
        if (shape == "before_allocation") instructions.Add(pack);
        instructions.Add(allocation);
        if (shape == "late_input") instructions.Add(highDefinition);
        if (shape == "redefined_input") instructions.Add(new(4, OpCode.Move, high, new Immediate(42)));
        if (shape == "field_write") instructions.Add(new(4, OpCode.Move, new FieldReference(firstField, whole, 0), new Immediate(999)));
        if (shape == "escaped") instructions.Add(new(4, OpCode.Move, Local("alias", new ByRefTypeAnalysisContext(type)), new AddressOf(whole)));
        if (shape == "instance_mutation")
            instructions.Add(new(4, OpCode.CallVoid, definition.InjectMethodContext("Modify", types.SystemVoidType, MethodAttributes.Public), whole));
        // A separate block reproduces allocation followed by a native null-check and a later constructor call.
        var body = shape == "before_allocation" ? new Instruction(8, OpCode.Nop) : pack;
        instructions.Add(new(7, OpCode.Jump, body));
        instructions.Add(body);
        IOperand argument = result;
        if (shape == "late_argument_copy")
        {
            var copy = Local("copy", type); instructions.Add(new(9, OpCode.Move, copy, result)); argument = copy;
        }
        var call = new Instruction(10, OpCode.CallVoid, ctor, receiver, argument);
        instructions.Add(call);
        if (shape == "multiple_allocations")
        {
            var second = Local("second", owner);
            instructions.Add(new(11, OpCode.Newobj, second, owner));
            instructions.Add(new(12, OpCode.CallVoid, ctor, second, result));
        }
        instructions.Add(new(13, OpCode.Return));
        caller.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        var before = string.Join("\n", caller.ControlFlowGraph.Instructions);
        Assert.That(IntegerPairArgumentRecovery.LowerPacks(caller), Is.EqualTo(expected));
        if (!expected)
        {
            Assert.That(string.Join("\n", caller.ControlFlowGraph.Instructions), Is.EqualTo(before), "unsafe motion must leave evidence unresolved");
            return;
        }
        var emitted = caller.ControlFlowGraph.Instructions;
        var writes = emitted.Where(i => i is { OpCode: OpCode.Move, Operands: [FieldReference, _] }).ToList();
        Assert.That(writes, Has.Count.EqualTo(2));
        Assert.That(writes.All(i => emitted.IndexOf(i) < emitted.IndexOf(allocation)), Is.True, "IL emits the constructor at allocation");
        Assert.That(emitted.IndexOf(pack), Is.LessThan(emitted.IndexOf(allocation)));
        Assert.That(call.Operands[2], Is.SameAs(result));
        Assert.That(IntegerPairArgumentRecovery.LowerPacks(caller), Is.False);
    }
}
