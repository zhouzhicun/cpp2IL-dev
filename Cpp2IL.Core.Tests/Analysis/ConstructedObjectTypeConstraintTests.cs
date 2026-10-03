using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class ConstructedObjectTypeConstraintTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private InjectedTypeAnalysisContext Type(string name, TypeAnalysisContext? parent = null) =>
        new(_app.Assemblies.First(), "ConstructionConstraints", name + Guid.NewGuid().ToString("N"),
            parent ?? _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);

    [TestCase(false)] [TestCase(true)]
    public void AllocationFactSurvivesConstructorRecoveryAndKeepsGenericFields(bool methodParameter)
    {
        var owner = Type("Host");
        var flow = owner.InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        HasGenericParameters scope = methodParameter ? flow : owner;
        var t = new GenericParameterTypeAnalysisContext("T", 0,
            methodParameter ? Il2CppTypeEnum.IL2CPP_TYPE_MVAR : Il2CppTypeEnum.IL2CPP_TYPE_VAR,
            GenericParameterAttributes.ReferenceTypeConstraint, scope);
        scope.GenericParameters.Add(t);
        var closure = Type("Closure");
        var fieldParameter = new GenericParameterTypeAnalysisContext("TValue", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR,
            GenericParameterAttributes.ReferenceTypeConstraint, closure);
        closure.GenericParameters.Add(fieldParameter);
        closure.InjectFieldContext("Item", fieldParameter, FieldAttributes.Public);
        closure.InjectFieldContext("Callback", _app.SystemTypes.SystemObjectType, FieldAttributes.Public);
        var ctor = closure.InjectMethodContext(".ctor", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName);
        var constructed = new GenericInstanceTypeAnalysisContext(closure, [t]);
        var value = Local("value"); var copy = Local("copy"); var result = Local("result");
        var allocation = new Instruction(0, OpCode.Newobj, value, new RuntimeClassTypeAnalysisContext(constructed, closure.DeclaringAssembly));
        var call = new Instruction(1, OpCode.CallVoid, new ConcreteGenericMethodAnalysisContext(ctor, [t], []), value);
        var read = new Instruction(3, OpCode.Move, result, new MemoryOperand(copy, addend: 16)) { MemoryAccessSize = 8 };
        var write = new Instruction(4, OpCode.Move, new MemoryOperand(copy, addend: 24), new Immediate(0)) { MemoryAccessSize = 8 };
        flow.ControlFlowGraph = new([allocation, call, new(2, OpCode.Move, copy, value), read, write, new(5, OpCode.Return)]);
        flow.Locals = [value, copy, result]; flow.ParameterLocals = []; flow.AnalysisWarnings = [];

        ReferenceTypeConstraints.Run(flow);
        Assert.That(value.Type?.FullName, Is.EqualTo(constructed.FullName));
        Assert.That(value.ReferenceTypeSeed, Is.Null, "the allocation was inferred independently of any prior local type");
        Assert.That(ObjectConstructionRecovery.Run(flow), Is.True);
        Assert.That(allocation.OpCode, Is.EqualTo(OpCode.ConstructObject));
        for (var pass = 0; pass < 3; pass++) ReferenceTypeConstraints.Run(flow);
        Assert.That(value.Type?.FullName, Is.EqualTo(constructed.FullName));
        Assert.That(copy.Type?.FullName, Is.EqualTo(constructed.FullName));
        Assert.That(value.ReferenceTypeResolution!.Evidence.Any(e => e.Rule == "constructed-object"), Is.True);

        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(read.Operands[1], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)read.Operands[1]).Field.FieldType, Is.SameAs(t));
        Assert.That(write.Operands[0], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)write.Operands[0]).Field.Name, Is.EqualTo("Callback"));
    }

    [Test]
    public void ConstructedExactObjectIsNotNarrowedByAConflictingConsumer()
    {
        var flow = Type("Host").InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var ctor = _app.SystemTypes.SystemObjectType.Methods.First(m => m.Name == ".ctor" && m.Parameters.Count == 0);
        var consumer = Type("Consumer").InjectMethodContext("Consume", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Static, Type("Other"));
        var value = Local("value");
        flow.ControlFlowGraph = new([new(0, OpCode.ConstructObject, value, ctor),
            new(1, OpCode.CallVoid, consumer, value), new(2, OpCode.Return)]);
        flow.ParameterLocals = []; flow.Locals = [value];
        ReferenceTypeConstraints.Run(flow);
        Assert.That(value.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(value.ReferenceTypeResolution!.HasConflict, Is.True);
    }

    [Test]
    public void ConstructedValueTypeCannotBeGuessedAsItsReferenceConsumer()
    {
        var flow = Type("Host").InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var decimalType = _app.AllTypes.First(t => t.FullName == "System.Decimal");
        var ctor = decimalType.Methods.First(m => m.Name == ".ctor" && !m.IsStatic);
        var consumer = Type("Consumer").InjectMethodContext("Consume", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Static, Type("Other"));
        var value = Local("value");
        flow.ControlFlowGraph = new([new(0, OpCode.ConstructObject, value, ctor),
            new(1, OpCode.CallVoid, consumer, value), new(2, OpCode.Return)]);
        flow.ParameterLocals = []; flow.Locals = [value];
        ReferenceTypeConstraints.Run(flow);
        Assert.That(value.Type, Is.Null);
        Assert.That(value.ReferenceTypeResolution, Is.Null);
    }
}
