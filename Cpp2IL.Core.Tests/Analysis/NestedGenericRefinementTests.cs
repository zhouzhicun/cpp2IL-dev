using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class NestedGenericRefinementTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private InjectedTypeAnalysisContext Container(string name, bool value = true)
    {
        var type = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", name,
            value ? _app.SystemTypes.SystemValueTypeType : _app.SystemTypes.SystemObjectType,
            TypeAttributes.Public | TypeAttributes.SequentialLayout);
        type.GenericParameters.Add(new GenericParameterTypeAnalysisContext("U", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR,
            GenericParameterAttributes.None, type));
        return type;
    }

    private (MethodAnalysisContext Flow, Instruction Call, LocalVariable Slot, MethodAnalysisContext Base) Flow(
        TypeAnalysisContext sharedArgument, TypeAnalysisContext preciseArgument,
        TypeAnalysisContext? sharedOwner = null, TypeAnalysisContext? preciseOwner = null, bool foreignMethod = false)
    {
        var owner = Container("Dispatcher");
        var target = owner.InjectMethodContext("Apply", _app.SystemTypes.SystemVoidType, MethodAttributes.Public);
        var parameter = new GenericParameterTypeAnalysisContext("V", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR,
            GenericParameterAttributes.None, target);
        target.GenericParameters.Add(parameter);
        target.Parameters.Add(new InjectedParameterAnalysisContext("value", new ByRefTypeAnalysisContext(parameter),
            ParameterAttributes.None, 0, target));
        MethodAnalysisContext exactBase = target;
        if (foreignMethod)
        {
            var other = Container("Dispatcher");
            exactBase = other.InjectMethodContext("Apply", _app.SystemTypes.SystemVoidType, MethodAttributes.Public);
            exactBase.GenericParameters.Add(new GenericParameterTypeAnalysisContext("V", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR,
                GenericParameterAttributes.None, exactBase));
        }
        var shared = new ConcreteGenericMethodAnalysisContext(target, [sharedOwner ?? _app.SystemTypes.SystemStringType], [sharedArgument]);
        var precise = new ConcreteGenericMethodAnalysisContext(exactBase, [preciseOwner ?? _app.SystemTypes.SystemStringType], [preciseArgument]);
        var slot = new LocalVariable("storage", new Register(null, "stack_-40"));
        var receiver = new LocalVariable("receiver", new Register(null, "X0"), shared.DeclaringType);
        var call = new Instruction(0, OpCode.CallVoid, shared, new AddressOf(receiver), new AddressOf(slot),
            new RuntimeMethodInfoAnalysisContext(precise, owner.DeclaringAssembly));
        var flow = owner.InjectMethodContext("Flow", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        flow.ControlFlowGraph = new([call, new(1, OpCode.Return)]);
        flow.Locals = [slot, receiver];
        return (flow, call, slot, target);
    }

    [Test, Combinatorial]
    public void ExactMethodInfoRefinesNestedReferenceLeavesBeforeByRefTyping(
        [Values(1, 2)] int depth, [Values("plain", "array", "byref", "pointer")] string shape, [Values] bool open)
    {
        var container = Container("Envelope");
        TypeAnalysisContext leaf = open ? container.GenericParameters[0] : _app.SystemTypes.SystemStringType;
        TypeAnalysisContext Build(TypeAnalysisContext type)
        {
            for (var i = 0; i < depth; i++) type = new GenericInstanceTypeAnalysisContext(container, [type]);
            return shape switch
            {
                "array" => new ArrayTypeAnalysisContext(type, 2),
                "byref" => new ByRefTypeAnalysisContext(type),
                "pointer" => new PointerTypeAnalysisContext(type),
                _ => type
            };
        }
        var precise = Build(leaf);
        var f = Flow(Build(_app.SystemTypes.SystemObjectType), precise);
        Assert.That(GenericTypePreservation.RefineCalls(f.Flow), Is.True);
        Assert.That(((ConcreteGenericMethodAnalysisContext)f.Call.Operands[0]).MethodGenericParameters[0], Is.SameAs(precise));
        Assert.That(LocalVariables.TypeAddressedLocals(f.Flow), Is.True);
        Assert.That(f.Slot.Type, Is.SameAs(precise));
        Assert.That(GenericTypePreservation.RefineCalls(f.Flow), Is.False);
        Assert.That(LocalVariables.TypeAddressedLocals(f.Flow), Is.False);
    }

    [TestCase("different_definition")] [TestCase("different_arity")] [TestCase("array_rank")]
    [TestCase("wrapper_kind")] [TestCase("value_leaf")] [TestCase("pointer_leaf")]
    [TestCase("byref_leaf")] [TestCase("value_parameter")] [TestCase("generic_owner")]
    [TestCase("type_conflict")] [TestCase("method_conflict")] [TestCase("foreign_method")]
    [TestCase("unchanged")] [TestCase("reverse")]
    public void ConflictingContractsDoNotRetarget(string shape)
    {
        var envelope = Container("Envelope"); var other = Container("Envelope");
        TypeAnalysisContext shared = new GenericInstanceTypeAnalysisContext(envelope, [_app.SystemTypes.SystemObjectType]);
        TypeAnalysisContext precise = new GenericInstanceTypeAnalysisContext(envelope, [_app.SystemTypes.SystemStringType]);
        TypeAnalysisContext sharedOwner = _app.SystemTypes.SystemStringType, preciseOwner = sharedOwner;
        switch (shape)
        {
            case "different_definition": precise = new GenericInstanceTypeAnalysisContext(other, [_app.SystemTypes.SystemStringType]); break;
            case "different_arity": precise = new GenericInstanceTypeAnalysisContext(envelope, [_app.SystemTypes.SystemStringType, _app.SystemTypes.SystemStringType]); break;
            case "array_rank": shared = new ArrayTypeAnalysisContext(shared, 2); precise = new ArrayTypeAnalysisContext(precise, 3); break;
            case "wrapper_kind": shared = new ByRefTypeAnalysisContext(shared); precise = new PointerTypeAnalysisContext(precise); break;
            case "value_leaf": precise = new GenericInstanceTypeAnalysisContext(envelope, [_app.SystemTypes.SystemInt32Type]); break;
            case "pointer_leaf": precise = new GenericInstanceTypeAnalysisContext(envelope, [new PointerTypeAnalysisContext(_app.SystemTypes.SystemStringType)]); break;
            case "byref_leaf": precise = new GenericInstanceTypeAnalysisContext(envelope, [new ByRefTypeAnalysisContext(_app.SystemTypes.SystemStringType)]); break;
            case "value_parameter":
                other.GenericParameters[0].Attributes = GenericParameterAttributes.NotNullableValueTypeConstraint;
                precise = new GenericInstanceTypeAnalysisContext(envelope, [other.GenericParameters[0]]); break;
            case "generic_owner": shared = envelope.GenericParameters[0]; precise = other.GenericParameters[0]; break;
            case "type_conflict": preciseOwner = _app.SystemTypes.SystemInt32Type; break;
            case "method_conflict": shared = _app.SystemTypes.SystemStringType; precise = _app.SystemTypes.SystemInt32Type;
                sharedOwner = _app.SystemTypes.SystemObjectType; break;
            case "unchanged": precise = new GenericInstanceTypeAnalysisContext(envelope, [_app.SystemTypes.SystemObjectType]); break;
            case "reverse": (shared, precise) = (precise, shared); break;
        }
        var f = Flow(shared, precise, sharedOwner, preciseOwner, shape == "foreign_method");
        var original = f.Call.Operands[0];
        Assert.That(GenericTypePreservation.RefineCalls(f.Flow), Is.False);
        Assert.That(f.Call.Operands[0], Is.SameAs(original));
    }

    [Test]
    public void AddressedFieldProvidesTheExactReceiverInstantiation()
    {
        var owner = Container("Container");
        var method = owner.InjectMethodContext("Read", owner.GenericParameters[0], MethodAttributes.Public);
        var shared = new ConcreteGenericMethodAnalysisContext(method, [_app.SystemTypes.SystemObjectType], []);
        var precise = new GenericInstanceTypeAnalysisContext(owner, [_app.SystemTypes.SystemStringType]);
        var outer = Container("Outer");
        var field = outer.InjectFieldContext("Child", precise, FieldAttributes.Public);
        var local = new LocalVariable("parent", new Register(null, "stack_-40"), outer);
        var result = new LocalVariable("result", new Register(null, "X0"), _app.SystemTypes.SystemObjectType);
        var call = new Instruction(0, OpCode.Call, shared, result, new AddressOf(new FieldReference(field, local, 8)));
        var flow = owner.InjectMethodContext("Flow", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        flow.ControlFlowGraph = new([call, new(1, OpCode.Return)]);
        Assert.That(GenericTypePreservation.RefineCalls(flow), Is.True);
        Assert.That(result.Type, Is.SameAs(_app.SystemTypes.SystemStringType));
        Assert.That(GenericTypePreservation.RefineCalls(flow), Is.False);
    }

    [TestCase(false, false)] [TestCase(false, true)] [TestCase(true, false)] [TestCase(true, true)]
    public void KnownReceiverDoesNotEraseMethodArgumentsWhileHiddenMetadataIsUnresolved(bool copy, bool actualObject)
    {
        var envelope = Container("Envelope");
        var shared = new GenericInstanceTypeAnalysisContext(envelope, [_app.SystemTypes.SystemObjectType]);
        var precise = new GenericInstanceTypeAnalysisContext(envelope,
            [actualObject ? _app.SystemTypes.SystemObjectType : _app.SystemTypes.SystemStringType]);
        var f = Flow(shared, precise);
        var metadata = (RuntimeMethodInfoAnalysisContext)f.Call.Operands[^1];
        var hidden = new LocalVariable("metadata", new Register(null, "X2"));
        f.Call.SetOperand(f.Call.Operands.Count - 1, hidden);
        if (copy)
        {
            var address = new LocalVariable("address", new Register(null, "X1"));
            f.Flow.ControlFlowGraph = new([new(0, OpCode.Move, address, new AddressOf(f.Slot)), f.Call, new(1, OpCode.Return)]);
            f.Call.SetOperand(2, address); f.Flow.Locals.Add(address);
        }
        Assert.That(GenericTypePreservation.ShouldDeferSharedGenericTyping(f.Call, (MethodAnalysisContext)f.Call.Operands[0]), Is.True);
        Cpp2IL.Core.Analysis.Inference.CallPrototypeInferrer.Run(f.Flow);
        LocalVariables.TypeAddressedLocals(f.Flow);
        LocalVariables.PropagateTypes(f.Flow);
        Assert.That(f.Slot.Type, Is.Null);
        hidden.Type = metadata;
        Assert.That(GenericTypePreservation.RefineCalls(f.Flow), Is.EqualTo(!actualObject));
        Assert.That(GenericTypePreservation.ShouldDeferSharedGenericTyping(f.Call, (MethodAnalysisContext)f.Call.Operands[0]), Is.False);
        Cpp2IL.Core.Analysis.Inference.CallPrototypeInferrer.Run(f.Flow);
        LocalVariables.TypeAddressedLocals(f.Flow);
        LocalVariables.PropagateTypes(f.Flow);
        Assert.That(f.Slot.Type?.FullName, Is.EqualTo(precise.FullName));
    }
}
