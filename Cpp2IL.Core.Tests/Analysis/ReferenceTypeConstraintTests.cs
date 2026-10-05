using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class ReferenceTypeConstraintTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private InjectedTypeAnalysisContext Type(string name, TypeAnalysisContext? parent = null) =>
        new(_app.Assemblies.First(), "Constraints", name + Guid.NewGuid().ToString("N"),
            parent ?? _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private MethodAnalysisContext Flow(params Instruction[] body)
    {
        var method = Type("Host").InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        method.ControlFlowGraph = new(body.ToList());
        method.Locals = body.SelectMany(i => i.Operands).OfType<LocalVariable>().Distinct().ToList();
        method.AnalysisWarnings = [];
        return method;
    }
    private MethodAnalysisContext Consume(TypeAnalysisContext type) =>
        Type("Consumer").InjectMethodContext("Use", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, type);

    [TestCase(false, false)] [TestCase(true, false)] [TestCase(false, true)] [TestCase(true, true)]
    public void MutuallyRecursivePhisUseIndependentLeavesAndSettle(bool reverse, bool mixed)
    {
        var actual = Type("Actual"); var other = mixed ? Type("Other") : actual;
        var input = L("input", actual); var second = L("second", other);
        var a = L("a", _app.SystemTypes.SystemObjectType); var b = L("b", actual); var c = L("c", _app.SystemTypes.SystemObjectType);
        var phis = new[] { new Instruction(0,OpCode.Phi,a,new Immediate(0),b,a),
            new Instruction(1,OpCode.Phi,b,input,c), new Instruction(2,OpCode.Phi,c,a,second) };
        var flow = Flow([.. reverse ? phis.Reverse() : phis, new(3,OpCode.CallVoid,Consume(_app.SystemTypes.SystemObjectType),a),new(4,OpCode.Return)]);
        var stable = false;
        for (var round = 0; round < 8; round++)
            if (!ReferenceTypeConstraints.Run(flow)) { stable = true; break; }
        Assert.That(stable, Is.True, "Must settle from independent leaves, not circulate the previous phi result.");
        foreach (var local in new[] {a,b,c}) Assert.That(local.Type, Is.SameAs(mixed ? _app.SystemTypes.SystemObjectType : actual));
        Assert.That(input.Type, Is.SameAs(actual)); Assert.That(second.Type, Is.SameAs(other));
    }

    [Test]
    public void UnknownLeafInPhiCycleDoesNotBecomeAnExactConsumerGuess()
    {
        var actual=Type("Actual");var unknown=L("unknown");var a=L("a");var b=L("b");var input=L("input",actual);
        var flow=Flow(new(0,OpCode.Move,unknown,new MemoryOperand(L("raw"))),
            new(1,OpCode.Phi,a,input,b),new(2,OpCode.Phi,b,a,unknown),new(3,OpCode.CallVoid,Consume(actual),a),new(4,OpCode.Return));
        for(var i=0;i<8;i++) ReferenceTypeConstraints.Run(flow);
        Assert.That(a.ReferenceTypeResolution?.Evidence.Any(e=>e.Rule=="phi-join"),Is.Not.True);
        Assert.That(unknown.Type,Is.Null);
    }

    [TestCase(false)] [TestCase(true)]
    public void TypeTestAndNullDefinitionsCannotBeNarrowedByAnotherDestination(bool runConstraintSolver)
    {
        var tested=Type("ITest");tested.Attributes=TypeAttributes.Public|TypeAttributes.Interface|TypeAttributes.Abstract;
        var implementation=Type("Implementation");
        var input=L("input",_app.SystemTypes.SystemObjectType);var testedValue=L("tested",tested);var merged=L("merged",implementation);
        var flow=Flow(new(0,OpCode.IsInst,testedValue,tested,input),new(1,OpCode.Move,testedValue,new Immediate(0)),
            new(2,OpCode.Move,merged,testedValue),new(3,OpCode.Return));
        bool settled=false;
        for(var i=0;i<8;i++)
        {
            var changed=runConstraintSolver && ReferenceTypeConstraints.Run(flow);
            changed|=TypeInference.RunOnce(flow);
            if(!changed){settled=true;break;}
        }
        Assert.That(settled,Is.True);
        Assert.That(testedValue.Type,Is.SameAs(tested));
    }

    [Test]
    public void SimdHelperObjectReturnIsAPlaceholderNotManagedReferenceEvidence()
    {
        var helpers = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Cpp2ILInjected", "Cpp2ILHelpers", null, TypeAttributes.Public);
        var helper = helpers.InjectMethodContext("SimdFADD2", _app.SystemTypes.SystemObjectType, MethodAttributes.Static,
            _app.SystemTypes.SystemObjectType, _app.SystemTypes.SystemObjectType);
        var result = L("result");
        var flow = Flow(new(0, OpCode.Call, helper, result, L("a"), L("b")),
            new(1, OpCode.CallVoid, Consume(_app.SystemTypes.SystemSingleType), result), new(2, OpCode.Return));
        EarlyCallRecovery.Run(flow);
        Assert.That(result.Type, Is.SameAs(_app.SystemTypes.SystemSingleType));
        Assert.That(result.ReferenceTypeResolution, Is.Null);
    }

    [Test]
    public void ObjectArrayElementHasAKnownReferenceCategoryBeforeArrayRewriting()
    {
        var array = L("array", new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemObjectType));
        var element = L("element"); var klass = L("klass");
        var flow = Flow(new(0, OpCode.Move, element, new MemoryOperand(array, addend: 32)) { MemoryAccessSize = 8 },
            new(1, OpCode.Move, klass, new MemoryOperand(element)), new(2, OpCode.Return));
        EarlyCallRecovery.Run(flow);
        Assert.That(element.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(klass.Type, Is.TypeOf<RuntimeClassTypeAnalysisContext>());
    }

    [TestCase(false)] [TestCase(true)]
    public void ByRefStorageContractOutranksConflictingReceiverGuesses(bool indirectAddress)
    {
        var actual = Type("Output"); var wrong = Type("Wrong");
        var storage = L("storage"); var copy = L("copy"); var pointer = L("pointer");
        var flow = Flow(new(0, OpCode.Move, storage, new Immediate(0)),
            new(1, OpCode.Move, pointer, new AddressOf(storage)),
            new(2, OpCode.CallVoid, Consume(new ByRefTypeAnalysisContext(actual)), indirectAddress ? pointer : new AddressOf(storage)),
            new(3, OpCode.Move, copy, storage), new(4, OpCode.CallVoid, Consume(wrong), copy), new(5, OpCode.Return));
        EarlyCallRecovery.Run(flow);
        Assert.That(storage.Type, Is.SameAs(actual));
        Assert.That(copy.Type, Is.SameAs(actual));
        Assert.That(copy.ReferenceTypeResolution!.HasConflict, Is.True);
    }

    [Test]
    public void ErasedReceiverRecoversClosedGenericLayoutAndFieldRead()
    {
        var owner = Type("Container");
        var t = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, owner);
        owner.GenericParameters.Add(t);
        owner.InjectFieldContext("Value", t, FieldAttributes.Public);
        var use = owner.InjectMethodContext("Touch", _app.SystemTypes.SystemVoidType, MethodAttributes.Public);
        var target = new ConcreteGenericMethodAnalysisContext(use, [_app.SystemTypes.SystemStringType], []);
        var erased = L("erased", _app.SystemTypes.SystemObjectType);
        var result = L("result");
        var read = new Instruction(0, OpCode.Move, result, new MemoryOperand(erased, addend: 16)) { MemoryAccessSize = 8 };
        var flow = Flow(read, new(1, OpCode.CallVoid, target, erased), new(2, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(erased.Type?.FullName, Is.EqualTo(target.DeclaringType!.FullName));
        Assert.That(read.Operands[1], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)read.Operands[1]).Field.FieldType, Is.SameAs(_app.SystemTypes.SystemStringType));
    }

    [TestCase(false)] [TestCase(true)]
    public void CompatibleUseBoundsChooseDerivedIndependentOfCallOrder(bool reverse)
    {
        var parent = Type("Base"); var child = Type("Derived", parent);
        var source = L("source", _app.SystemTypes.SystemObjectType); var copy = L("copy");
        var a = new Instruction(1, OpCode.CallVoid, Consume(parent), copy);
        var b = new Instruction(2, OpCode.CallVoid, Consume(child), source);
        var flow = Flow(new(0, OpCode.Move, copy, source), reverse ? b : a, reverse ? a : b, new(3, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(source.Type, Is.SameAs(child));
        Assert.That(copy.Type, Is.SameAs(child));
    }

    [TestCase(false)] [TestCase(true)]
    public void IncompatibleUseBoundsDoNotInventAType(bool reverse)
    {
        var source = L("source", _app.SystemTypes.SystemObjectType);
        var a = new Instruction(0, OpCode.CallVoid, Consume(Type("A")), source);
        var b = new Instruction(1, OpCode.CallVoid, Consume(Type("B")), source);
        var flow = Flow(reverse ? b : a, reverse ? a : b, new(2, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(source.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
    }

    [Test]
    public void AllocationOfObjectCannotBecomeItsConsumersClass()
    {
        var source = L("source"); var copy = L("copy");
        var flow = Flow(new(0, OpCode.Newobj, source, _app.SystemTypes.SystemObjectType),
            new(1, OpCode.Move, copy, source), new(2, OpCode.CallVoid, Consume(Type("Other")), copy), new(3, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(source.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(copy.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
    }

    [Test]
    public void FieldProducerOverridesUnrelatedUseAndPropagatesThroughCopy()
    {
        var actual = Type("Actual"); var holder = Type("Holder");
        var field = holder.InjectFieldContext("Value", actual, FieldAttributes.Public);
        var source = L("source"); var copy = L("copy");
        var flow = Flow(new(0, OpCode.Move, source, new FieldReference(field, L("holder", holder), 16)),
            new(1, OpCode.Move, copy, source), new(2, OpCode.CallVoid, Consume(Type("Wrong")), copy), new(3, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(source.Type, Is.SameAs(actual));
        Assert.That(copy.Type, Is.SameAs(actual));
    }

    [TestCase(8, 0, true)]
    [TestCase(4, 0, false)]
    [TestCase(8, 8, false)]
    public void FullManagedByRefLoadIsAProducerButPartialOrOffsetLoadsAreNot(int width, int offset, bool expected)
    {
        var actual = Type("ListLike");
        var pointer = L("pointer", new ByRefTypeAnalysisContext(actual));
        var loaded = L("loaded");
        var load = new Instruction(0, OpCode.Move, loaded, new MemoryOperand(pointer, addend: offset))
            { MemoryAccessSize = width, NativeMemoryAccess = new(width, width * 8, false, false, false) };
        var flow = Flow(load, new(1, OpCode.CallVoid, Consume(actual), loaded), new(2, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(ReferenceEquals(loaded.Type, actual), Is.EqualTo(expected));
        if (expected)
            Assert.That(loaded.ReferenceTypeResolution!.Evidence.Any(e => e.Rule == "managed-byref-load"), Is.True);
    }

    [Test]
    public void ByRefObjectLoadDoesNotSupplyAConcreteProducer()
    {
        var pointer = L("pointer", new ByRefTypeAnalysisContext(_app.SystemTypes.SystemObjectType));
        var loaded = L("loaded");
        var load = new Instruction(0, OpCode.Move, loaded, new MemoryOperand(pointer))
            { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
        var flow = Flow(load, new(1, OpCode.CallVoid, Consume(_app.SystemTypes.SystemObjectType), loaded), new(2, OpCode.Return));
        ReferenceTypeConstraints.Run(flow);
        Assert.That(loaded.ReferenceTypeResolution?.Evidence.Any(e => e.Rule == "managed-byref-load"), Is.Not.True);
    }

    [Test]
    public void ObjectParameterKeepsItsSignatureWhileCopiedTemporaryRecoversFieldStoreType()
    {
        var actual = Type("Actual"); var holder = Type("Holder");
        var field = holder.InjectFieldContext("Value", actual, FieldAttributes.Public);
        var parameter = L("parameter", _app.SystemTypes.SystemObjectType); var copy = L("copy");
        var flow = Flow(new(0, OpCode.Move, copy, parameter),
            new(1, OpCode.Move, new FieldReference(field, L("holder", holder), 16), copy), new(2, OpCode.Return));
        flow.Parameters.Add(new InjectedParameterAnalysisContext("input", _app.SystemTypes.SystemObjectType,
            ParameterAttributes.None, 0, flow));
        flow.ParameterLocals = [parameter];
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(parameter.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(copy.Type, Is.SameAs(actual));
    }

    [TestCase(false)] [TestCase(true)]
    public void ReleasedConstraintCannotNarrowSignatureThroughBranchTemporary(bool receiver)
    {
        var actual = Type("OneBranchOnly");
        var parameter = L("parameter", _app.SystemTypes.SystemObjectType);
        parameter.IsThis = receiver; parameter.ParameterIndex = receiver ? -1 : 0;
        var narrowed = L("narrowed", actual);
        var unrelated = L("unrelated", _app.SystemTypes.SystemObjectType);
        var flow = Flow(new(0, OpCode.Move, narrowed, parameter), new(1, OpCode.Move, unrelated, parameter), new(2, OpCode.Return));
        flow.ParameterLocals = [parameter];
        // After non-SSA cleanup the old group can be gone; signature identity is independent evidence.
        parameter.ReferenceTypeResolution = null;
        LocalVariables.PropagateTypes(flow);
        Assert.That(parameter.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(unrelated.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(narrowed.Type, Is.SameAs(actual));
    }

    [Test]
    public void BoxedValueAndCopiesRemainObjectsDespiteReferenceConsumer()
    {
        var boxed = L("boxed"); var copy = L("copy");
        var flow = Flow(new(0, OpCode.Box, boxed, _app.SystemTypes.SystemInt32Type, L("number", _app.SystemTypes.SystemInt32Type)),
            new(1, OpCode.Move, copy, boxed), new(2, OpCode.CallVoid, Consume(Type("Other")), copy), new(3, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(boxed.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(copy.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
    }

    [Test]
    public void PhiOfUnrelatedClassesDoesNotNarrowItsOtherPath()
    {
        var a = Type("A"); var b = Type("B");
        var left = L("left", a); var right = L("right", b); var joined = L("joined");
        var flow = Flow(new(0, OpCode.Phi, joined, left, right), new(1, OpCode.CallVoid, Consume(a), joined), new(2, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(joined.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(left.Type, Is.SameAs(a)); Assert.That(right.Type, Is.SameAs(b));
    }

    [Test]
    public void SuccessfulTypeTestDoesNotNarrowItsInput()
    {
        var target = Type("Target"); var subject = L("subject", _app.SystemTypes.SystemObjectType); var tested = L("tested");
        var flow = Flow(new(0, OpCode.IsInst, tested, target, subject), new(1, OpCode.CallVoid, Consume(target), tested), new(2, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(subject.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(tested.Type, Is.SameAs(target));
    }

    [TestCase(false)] [TestCase(true)]
    public void InterfaceBoundsAreCompatibleOnlyWithAnImplementingClass(bool implements)
    {
        var contract = Type("Contract"); contract.Attributes = TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract;
        var actual = Type("Actual");
        if (implements) actual.InterfaceContexts.Add(contract);
        var value = L("value", _app.SystemTypes.SystemObjectType);
        var flow = Flow(new(0, OpCode.CallVoid, Consume(contract), value), new(1, OpCode.CallVoid, Consume(actual), value), new(2, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(value.Type, Is.SameAs(implements ? actual : _app.SystemTypes.SystemObjectType));
    }

    [Test]
    public void ConsumerCannotReplaceAnInvariantGenericInstantiation()
    {
        var generic = Type("Container");
        generic.GenericParameters.Add(new("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, generic));
        var actual = new GenericInstanceTypeAnalysisContext(generic, [_app.SystemTypes.SystemObjectType]);
        var demanded = new GenericInstanceTypeAnalysisContext(generic, [_app.SystemTypes.SystemStringType]);
        var value = L("value", actual);
        var flow = Flow(new(0, OpCode.CallVoid, Consume(demanded), value) { Address = 0x123450 }, new(1, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(value.Type, Is.SameAs(actual));
        Assert.That(value.ReferenceTypeResolution!.HasConflict, Is.True);
        Assert.That(value.ReferenceTypeResolution.Evidence.Any(e => e.Address == 0x123450 && e.Rule == "call-argument"), Is.True);
    }

    [Test]
    public void ReassignedLocalDoesNotConnectDifferentValues()
    {
        var a = Type("A"); var b = Type("B");
        var first = L("first", a); var second = L("second", b); var reused = L("reused");
        var flow = Flow(new(0, OpCode.Move, reused, first), new(1, OpCode.Move, reused, second), new(2, OpCode.CallVoid, Consume(a), reused), new(3, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(first.Type, Is.SameAs(a)); Assert.That(second.Type, Is.SameAs(b));
        Assert.That(reused.ReferenceTypeResolution, Is.Null);
    }

    [Test]
    public void NumericCallResultCannotBeRetypedByAReferenceConsumer()
    {
        var producer = Type("Producer").InjectMethodContext("Number", _app.SystemTypes.SystemInt64Type, MethodAttributes.Static);
        var result = L("result"); var copy = L("copy");
        var flow = Flow(new(0, OpCode.Call, producer, result), new(1, OpCode.Move, copy, result),
            new(2, OpCode.CallVoid, Consume(_app.SystemTypes.SystemStringType), copy), new(3, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(result.Type, Is.SameAs(_app.SystemTypes.SystemInt64Type));
    }

    [Test]
    public void RecoveredArrayTypeSurvivesAnUnresolvedNativeProducer()
    {
        var arrayType = new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemStringType);
        var array = L("array", arrayType); var value = L("value");
        var flow = Flow(new(0, OpCode.Call, new Immediate(0x12340), array),
            new(1, OpCode.Move, value, new ArrayAccess(array, new Immediate(0))),
            new(2, OpCode.CallVoid, Consume(arrayType.BaseType!), array), new(3, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(array.Type, Is.SameAs(arrayType));
        Assert.That(value.Type, Is.SameAs(_app.SystemTypes.SystemStringType));
    }

    [Test]
    public void ConcreteArrayRecoveryOutranksItsGeneralFactorySignature()
    {
        var concrete = new ArrayTypeAnalysisContext(_app.SystemTypes.SystemStringType, 2);
        var factory = Type("Factory").InjectMethodContext("Create", concrete.BaseType!, MethodAttributes.Static);
        var result = L("result", concrete);
        var flow = Flow(new(0, OpCode.Call, factory, result), new(1, OpCode.CallVoid, Consume(concrete.BaseType!), result), new(2, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(result.Type, Is.SameAs(concrete));
    }

    [Test]
    public void MixedMetadataDefinitionBlocksConsumerTypingAcrossCopies()
    {
        var owner = Type("Owner");
        var target = owner.InjectMethodContext("Target", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var mixed = L("mixed"); var copy = L("copy"); var unknown = L("unknown");
        var flow = Flow(new(0, OpCode.Move, mixed, new RuntimeMethodInfoAnalysisContext(target, owner.DeclaringAssembly)),
            new(1, OpCode.Move, mixed, unknown), new(2, OpCode.Move, copy, mixed),
            new(3, OpCode.CallVoid, Consume(new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemStringType)), copy), new(4, OpCode.Return));
        MetadataHandleSeeds.Run(flow);
        ReferenceTypeConstraints.Run(flow);
        foreach (var local in new[] { mixed, copy, unknown })
        {
            Assert.That(local.Type, Is.Null);
            Assert.That(local.ReferenceTypeResolution, Is.Null);
        }
    }

    [Test]
    public void PhiOfMetadataHandlesCannotBecomeACallReceiver()
    {
        var klass = new RuntimeClassTypeAnalysisContext(Type("Represented"), _app.Assemblies.First());
        var joined = L("joined");
        var touch = Type("Wrong").InjectMethodContext("Touch", _app.SystemTypes.SystemVoidType, MethodAttributes.Public);
        var flow = Flow(new(0, OpCode.Phi, joined, L("left", klass), L("right", klass)),
            new(1, OpCode.CallVoid, touch, joined), new(2, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(joined.Type, Is.SameAs(klass));
        Assert.That(joined.ReferenceTypeResolution, Is.Null);
    }

    [Test]
    public void ExplicitReferenceReadTypeOutranksAnUnrelatedConsumer()
    {
        var actual = Type("Actual"); var result = L("result");
        var flow = Flow(new(0, OpCode.ReadMemory, result, actual, L("address", new PointerTypeAnalysisContext(actual))),
            new(1, OpCode.CallVoid, Consume(Type("Wrong")), result), new(2, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(result.Type, Is.SameAs(actual));
    }

    [Test]
    public void RewrittenNumericDefinitionReleasesAnOldReferenceDecision()
    {
        var result = L("result");
        var definition = new Instruction(0, OpCode.Call, new Immediate(0x12340), result);
        var flow = Flow(definition, new(1, OpCode.CallVoid, Consume(Type("Wrong")), result), new(2, OpCode.Return));
        ReferenceTypeConstraints.Run(flow);
        definition.OpCode = OpCode.ReadMemory;
        definition.SetOperands(result, _app.SystemTypes.SystemInt64Type, L("address", _app.SystemTypes.SystemIntPtrType));
        result.Type = null;
        ReferenceTypeConstraints.Run(flow);
        LocalVariables.PropagateTypes(flow);
        Assert.That(result.Type, Is.SameAs(_app.SystemTypes.SystemInt64Type));
        Assert.That(result.ReferenceTypeResolution, Is.Null);
    }

    [Test]
    public void SameNamedGenericParametersOfDifferentOwnersConflict()
    {
        var container = Type("Container"); var ownerA = Type("A"); var ownerB = Type("B");
        var a = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, ownerA);
        var b = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, ownerB);
        container.GenericParameters.Add(new("U", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, container));
        var value = L("value", _app.SystemTypes.SystemObjectType);
        var flow = Flow(new(0, OpCode.CallVoid, Consume(new GenericInstanceTypeAnalysisContext(container, [a])), value),
            new(1, OpCode.CallVoid, Consume(new GenericInstanceTypeAnalysisContext(container, [b])), value), new(2, OpCode.Return));
        ReferenceTypeConstraints.Run(flow);
        Assert.That(value.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(value.ReferenceTypeResolution!.HasConflict, Is.True);
    }

    [Test]
    public void MetadataInitializerResultDoesNotAcquireAConsumerClass()
    {
        var result = L("result"); var copy = L("copy");
        var flow = Flow(new(0, OpCode.Call, new StringLiteral("il2cpp_codegen_runtime_class_init"), result),
            new(1, OpCode.Move, copy, result), new(2, OpCode.CallVoid, Consume(Type("Wrong")), copy), new(3, OpCode.Return));
        ReferenceTypeConstraints.Run(flow);
        Assert.That(result.Type, Is.Null); Assert.That(copy.Type, Is.Null);
    }

    [TestCase(false)] [TestCase(true)]
    public void NativeFieldChainUsesProducerLayoutBeforeBindingConsumerGuess(bool store)
    {
        InjectedTypeAnalysisContext Layout(string name)
        {
            var type = Type(name);
            type.GenericParameters.Add(new("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, type));
            return type;
        }
        var actual = Layout("Actual"); var wrong = Layout("Wrong"); var holder = Layout("Holder");
        actual.InjectFieldContext("Correct", _app.SystemTypes.SystemStringType, FieldAttributes.Public);
        wrong.InjectFieldContext("Incorrect", _app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
        holder.InjectFieldContext("Receiver", actual, FieldAttributes.Public);
        var receiver = L("receiver"); var value = L("value", store ? _app.SystemTypes.SystemStringType : null);
        var source = new Instruction(0, OpCode.Move, receiver, new MemoryOperand(L("holder", holder), addend: 16)) { MemoryAccessSize = 8 };
        var memory = new MemoryOperand(receiver, addend: 16);
        var access = store ? new Instruction(1, OpCode.Move, memory, value) : new Instruction(1, OpCode.Move, value, memory);
        access.MemoryAccessSize = 8;
        var flow = Flow(source, access, new(2, OpCode.CallVoid, Consume(wrong), receiver), new(3, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(receiver.Type, Is.SameAs(actual));
        Assert.That(access.Operands[store ? 0 : 1], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)access.Operands[store ? 0 : 1]).Field.Name, Is.EqualTo("Correct"));
        Assert.That(value.Type, Is.SameAs(_app.SystemTypes.SystemStringType));
    }

    [TestCase("Collection", false)] [TestCase("Enumerator", false)] [TestCase("Enumerator", true)]
    public void ConcreteCollectionOrEnumeratorIsNotErasedToItsGenericInterface(string kind, bool valueType)
    {
        var contract = Type("I" + kind); contract.Attributes = TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract;
        contract.GenericParameters.Add(new("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, contract));
        var implementation = Type(kind, valueType ? _app.SystemTypes.SystemValueTypeType : null);
        var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, implementation);
        implementation.GenericParameters.Add(parameter);
        implementation.InterfaceContexts.Add(new GenericInstanceTypeAnalysisContext(contract, [parameter]));
        var precise = new GenericInstanceTypeAnalysisContext(implementation, [_app.SystemTypes.SystemStringType]);
        var general = new GenericInstanceTypeAnalysisContext(contract, [_app.SystemTypes.SystemStringType]);
        var factory = Type("Factory").InjectMethodContext("Create", general, MethodAttributes.Static);
        var result = L("result", precise);
        var boxed = L("boxed");
        var flow = valueType
            ? Flow(new(0, OpCode.Newobj, result, precise), new(1, OpCode.Box, boxed, precise, result),
                new(2, OpCode.CallVoid, Consume(general), boxed), new(3, OpCode.Return))
            : Flow(new(0, OpCode.Call, factory, result), new(1, OpCode.CallVoid, Consume(general), result), new(2, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(result.Type, Is.SameAs(precise));
        if (valueType) Assert.That(boxed.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
    }

    [Test]
    public void LateCallSignatureIsAppliedBeforeMembersOfItsCopiedResultAreBound()
    {
        var actual = Type("Actual"); var wrong = Type("Wrong");
        foreach (var type in new[] { actual, wrong })
            type.GenericParameters.Add(new("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, type));
        actual.InjectFieldContext("Correct", _app.SystemTypes.SystemStringType, FieldAttributes.Public);
        wrong.InjectFieldContext("Incorrect", _app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
        var result = L("result"); var copy = L("copy"); var readValue = L("value");
        var call = new Instruction(0, OpCode.Call, new Immediate(0x12340), result);
        var read = new Instruction(2, OpCode.Move, readValue, new MemoryOperand(copy, addend: 16)) { MemoryAccessSize = 8 };
        var flow = Flow(call, new(1, OpCode.Move, copy, result), read, new(3, OpCode.CallVoid, Consume(wrong), copy), new(4, OpCode.Return));
        ReferenceTypeConstraints.Run(flow);
        MetadataResolver.ResolveFieldOffsets(flow);
        Assert.That(read.Operands[1], Is.TypeOf<MemoryOperand>());
        call.SetOperand(0, Type("Factory").InjectMethodContext("Create", actual, MethodAttributes.Static));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(((FieldReference)read.Operands[1]).Field.Name, Is.EqualTo("Correct"));
        Assert.That(readValue.Type, Is.SameAs(_app.SystemTypes.SystemStringType));
    }

    [TestCase(false)] [TestCase(true)]
    public void GenericParameterProducerIsNotErasedToItsInterfaceConstraint(bool early)
    {
        var contract = Type("IElement"); contract.Attributes = TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract;
        var owner = Type("Factory");
        var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, owner);
        parameter.ConstraintTypes.Add(contract); owner.GenericParameters.Add(parameter);
        var factory = owner.InjectMethodContext("Create", parameter, MethodAttributes.Static);
        var result = L("result"); var copy = L("copy");
        var flow = Flow(new(0, OpCode.Call, factory, result), new(1, OpCode.Move, copy, result),
            new(2, OpCode.CallVoid, Consume(contract), copy), new(3, OpCode.Return));
        if (early) EarlyCallRecovery.Run(flow);
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(result.Type, Is.SameAs(parameter));
        Assert.That(copy.Type, Is.SameAs(parameter));
    }

    [Test]
    public void LoopPhiCanUseItsKnownEntryWithoutNarrowingOtherPredecessors()
    {
        var actual = Type("Actual"); var entry = L("entry", actual); var joined = L("joined"); var back = L("back");
        var flow = Flow(new(0, OpCode.Phi, joined, entry, back), new(1, OpCode.Move, back, joined),
            new(2, OpCode.CallVoid, Consume(actual), joined), new(3, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(joined.Type, Is.SameAs(actual)); Assert.That(back.Type, Is.SameAs(actual));
        Assert.That(entry.Type, Is.SameAs(actual));
    }

    [Test]
    public void NativeArrayAllocationProvidesItsConcreteTypeBeforeArrayRewriting()
    {
        var array = new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemStringType); var result = L("result");
        var flow = Flow(new(0, OpCode.Call, new StringLiteral("SzArrayNew"), result,
                new RuntimeClassTypeAnalysisContext(array, _app.Assemblies.First()), new Immediate(5)),
            new(1, OpCode.CallVoid, Consume(array.BaseType!), result), new(2, OpCode.Return));
        ReferenceTypeConstraints.Run(flow);
        Assert.That(result.Type, Is.SameAs(array));
        Assert.That(result.ReferenceTypeResolution!.PendingSource, Is.False);
    }

    [TestCase(1, false)] [TestCase(8, true)]
    public void NativeReferenceArraySlotRequiresAlignedIndex(int scale, bool aligned)
    {
        var array = L("array", new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemStringType)); var result = L("result");
        var flow = Flow(new Instruction(0, OpCode.Move, result, new MemoryOperand(array, new Immediate(1), addend: 32, scale: scale)) { MemoryAccessSize = 8 }, new(1, OpCode.Return));
        ReferenceTypeConstraints.Run(flow);
        Assert.That(result.Type, aligned ? Is.SameAs(_app.SystemTypes.SystemStringType) : Is.Null);
    }

    [Test]
    public void NativeReferenceArrayElementOutranksTheConsumersBaseClass()
    {
        var parent = Type("Base"); var child = Type("Derived", parent);
        var array = L("array", new SzArrayTypeAnalysisContext(child)); var result = L("result");
        var flow = Flow(new(0, OpCode.Move, result, new MemoryOperand(array, addend: 32)) { MemoryAccessSize = 8 },
            new(1, OpCode.CallVoid, Consume(parent), result), new(2, OpCode.Return));
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(result.Type, Is.SameAs(child));
    }
}
