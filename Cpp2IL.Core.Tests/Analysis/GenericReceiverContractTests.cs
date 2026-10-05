using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class GenericReceiverContractTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private InjectedTypeAnalysisContext Definition(string name, bool value = false, bool contract = false)
    {
        var type = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Contracts", name,
            value ? _app.SystemTypes.SystemValueTypeType : _app.SystemTypes.SystemObjectType,
            TypeAttributes.Public | (contract ? TypeAttributes.Interface | TypeAttributes.Abstract : 0));
        type.GenericParameters.Add(new("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, type));
        return type;
    }

    private static GenericInstanceTypeAnalysisContext Close(TypeAnalysisContext type, params TypeAnalysisContext[] arguments) => new(type, arguments);
    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private MethodAnalysisContext Flow(InjectedTypeAnalysisContext owner, params Instruction[] instructions)
    {
        var flow = owner.InjectMethodContext("Flow", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        flow.ControlFlowGraph = new([.. instructions, new(100, OpCode.Return)]);
        flow.Locals = instructions.SelectMany(i => i.Operands).OfType<LocalVariable>().Distinct().ToList();
        return flow;
    }

    [Test]
    public void InheritedNestedArgumentsBindForwardResultsAndBackwardRefArguments()
    {
        var sequence = Definition("Sequence"); var owner = Definition("Base"); var derived = Definition("Derived");
        derived.BaseType = Close(owner, Close(sequence, derived.GenericParameters[0]));
        var method = owner.InjectMethodContext("Read", owner.GenericParameters[0], MethodAttributes.Public);
        method.Parameters.Add(new InjectedParameterAnalysisContext("value", new ByRefTypeAnalysisContext(owner.GenericParameters[0]),
            ParameterAttributes.None, 0, method));
        var receiver = Local("receiver", Close(derived, _app.SystemTypes.SystemStringType));
        var original = receiver.Type;
        var result = Local("result"); var slot = Local("slot");
        var call = new Instruction(0, OpCode.Call, method, result, receiver, new AddressOf(slot));
        var flow = Flow(derived, call);
        Assert.That(LocalVariables.TypeAddressedLocals(flow), Is.True);
        Assert.That(TypeIdentity.Same(slot.Type, Close(sequence, _app.SystemTypes.SystemStringType)), Is.True);
        CallPrototypeInferrer.Run(flow);
        var expected = Close(sequence, _app.SystemTypes.SystemStringType);
        Assert.That(TypeIdentity.Same(result.Type, expected), Is.True);
        Assert.That(TypeIdentity.Same(slot.Type, expected), Is.True);
        Assert.That(receiver.Type, Is.SameAs(original));
    }

    [TestCase(false)] [TestCase(true)]
    public void InterfaceDiamondsRequireAllInstantiationsToAgree(bool conflict)
    {
        var contract = Definition("IContract", contract: true); var left = Definition("Left", contract: true);
        var right = Definition("Right", contract: true); var derived = Definition("Derived");
        left.InterfaceContexts.Add(Close(contract, left.GenericParameters[0]));
        right.InterfaceContexts.Add(Close(contract, conflict ? _app.SystemTypes.SystemInt32Type : right.GenericParameters[0]));
        derived.InterfaceContexts.Add(Close(left, derived.GenericParameters[0]));
        derived.InterfaceContexts.Add(Close(right, derived.GenericParameters[0]));
        var receiverType = Close(derived, _app.SystemTypes.SystemStringType);
        var resolved = GenericReceiverContract.Resolve(receiverType, contract);
        Assert.That(resolved == null, Is.EqualTo(conflict));
        if (!conflict) Assert.That(TypeIdentity.Same(resolved, Close(contract, _app.SystemTypes.SystemStringType)), Is.True);
        var method = contract.InjectMethodContext("Read", contract.GenericParameters[0], MethodAttributes.Public);
        var shared = new ConcreteGenericMethodAnalysisContext(method, [_app.SystemTypes.SystemObjectType], []);
        var result = Local("result", _app.SystemTypes.SystemObjectType);
        var call = new Instruction(0, OpCode.Call, shared, result, Local("receiver", receiverType));
        Assert.That(GenericTypePreservation.RefineCalls(Flow(derived, call)), Is.EqualTo(!conflict));
        if (conflict) Assert.That(call.Operands[0], Is.SameAs(shared));
        else Assert.That(result.Type, Is.SameAs(_app.SystemTypes.SystemStringType));
    }

    [Test]
    public void CollectionContractFlowsThroughStructEnumeratorToItsElementAndByRefStorage()
    {
        var collection = Definition("ICollection", contract: true); var concrete = Definition("Collection");
        concrete.InterfaceContexts.Add(Close(collection, concrete.GenericParameters[0]));
        var enumerator = Definition("Enumerator", value: true);
        var get = collection.InjectMethodContext("GetEnumerator", Close(enumerator, collection.GenericParameters[0]), MethodAttributes.Public);
        var current = enumerator.InjectMethodContext("Current", enumerator.GenericParameters[0], MethodAttributes.Public);
        current.Parameters.Add(new InjectedParameterAnalysisContext("storage", new ByRefTypeAnalysisContext(enumerator.GenericParameters[0]),
            ParameterAttributes.None, 0, current));
        var user = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Contracts", "Element",
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var receiver = Local("receiver", Close(concrete, user));
        var enumValue = Local("enumerator", Close(enumerator, _app.SystemTypes.SystemObjectType));
        var element = Local("element", _app.SystemTypes.SystemObjectType); var storage = Local("storage");
        var getCall = new Instruction(0, OpCode.Call, new ConcreteGenericMethodAnalysisContext(get, [_app.SystemTypes.SystemObjectType], []), enumValue, receiver);
        var currentCall = new Instruction(1, OpCode.Call, new ConcreteGenericMethodAnalysisContext(current, [_app.SystemTypes.SystemObjectType], []),
            element, new AddressOf(enumValue), new AddressOf(storage));
        var flow = Flow(concrete, getCall, currentCall);
        Assert.That(GenericTypePreservation.RefineCalls(flow), Is.True);
        Assert.That(LocalVariables.TypeAddressedLocals(flow), Is.True);
        Assert.That(TypeIdentity.Same(enumValue.Type, Close(enumerator, user)), Is.True);
        Assert.That(element.Type, Is.SameAs(user)); Assert.That(storage.Type, Is.SameAs(user));
        Assert.That(GenericTypePreservation.RefineCalls(flow), Is.False);
        Assert.That(LocalVariables.TypeAddressedLocals(flow), Is.False);
    }

    [Test]
    public void InheritedReceiverRefinementPreservesIndependentMethodArgumentsAndNestedReturn()
    {
        var owner = Definition("Base"); var derived = Definition("Derived");
        derived.BaseType = Close(owner, derived.GenericParameters[0]);
        var pair = Definition("Pair", value: true);
        pair.GenericParameters.Add(new("V", 1, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, pair));
        var method = owner.InjectMethodContext("Combine", _app.SystemTypes.SystemVoidType, MethodAttributes.Public);
        method.GenericParameters.Add(new("V", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, method));
        method.ReturnType = Close(pair, owner.GenericParameters[0], method.GenericParameters[0]);
        var shared = new ConcreteGenericMethodAnalysisContext(method, [_app.SystemTypes.SystemObjectType], [_app.SystemTypes.SystemInt32Type]);
        // A separate but structurally identical wrapper must not prevent result refinement.
        var result = Local("result", Close(pair, _app.SystemTypes.SystemObjectType, _app.SystemTypes.SystemInt32Type));
        var call = new Instruction(0, OpCode.Call, shared, result, Local("receiver", Close(derived, _app.SystemTypes.SystemStringType)));
        Assert.That(GenericTypePreservation.RefineCalls(Flow(derived, call)), Is.True);
        var refined = (ConcreteGenericMethodAnalysisContext)call.Operands[0];
        Assert.That(refined.MethodGenericParameters.Single(), Is.SameAs(_app.SystemTypes.SystemInt32Type));
        Assert.That(TypeIdentity.Same(result.Type, Close(pair, _app.SystemTypes.SystemStringType, _app.SystemTypes.SystemInt32Type)), Is.True);
    }

    [Test]
    public void SameNamesDoNotBindForeignDefinitionsAndHierarchyCyclesTerminate()
    {
        var first = Definition("Owner"); var second = Definition("Owner"); var derived = Definition("Derived");
        derived.BaseType = Close(first, derived.GenericParameters[0]);
        first.BaseType = Close(derived, first.GenericParameters[0]);
        var receiver = Close(derived, _app.SystemTypes.SystemStringType);
        Assert.That(GenericReceiverContract.Resolve(receiver, second), Is.Null);
        Assert.That(TypeIdentity.Same(GenericReceiverContract.Resolve(receiver, first), Close(first, _app.SystemTypes.SystemStringType)), Is.True);
        Assert.That(GenericReceiverContract.Resolve(receiver, first, 1), Is.Null);
    }

    [Test]
    public void GenericParameterConstraintSuppliesAContractWithoutReplacingTheParameter()
    {
        var owner = Definition("Owner"); var contract = Definition("IContract", contract: true);
        var parameter = owner.GenericParameters[0];
        parameter.ConstraintTypes.Add(Close(contract, _app.SystemTypes.SystemStringType));
        parameter.ConstraintTypes.Add(parameter);
        Assert.That(TypeIdentity.Same(GenericReceiverContract.Resolve(parameter, contract), Close(contract, _app.SystemTypes.SystemStringType)), Is.True);
        Assert.That(owner.GenericParameters[0], Is.SameAs(parameter));
    }

    [Test]
    public void OpenThisKeepsTheDeclaringOwnersParameter()
    {
        var owner = Definition("OpenOwner");
        var read = owner.InjectMethodContext("Read", owner.GenericParameters[0], MethodAttributes.Public);
        var result = Local("result"); var call = new Instruction(0, OpCode.Call, read, result, Local("this", owner));
        var flow = Flow(owner, call);
        CallPrototypeInferrer.Run(flow);
        Assert.That(result.Type, Is.SameAs(owner.GenericParameters[0]));
    }

    [TestCase("unknown")] [TestCase("foreign")] [TestCase("ambiguous")]
    public void MissingOpenReceiverContractNeverStampsTheCalleesParameterOntoCallerStorage(string kind)
    {
        var owner = Definition("IContract", contract: true); var derived = Definition("Derived");
        if (kind == "ambiguous")
        {
            derived.InterfaceContexts.Add(Close(owner, _app.SystemTypes.SystemStringType));
            derived.InterfaceContexts.Add(Close(owner, _app.SystemTypes.SystemInt32Type));
        }
        var read = owner.InjectMethodContext("Read", owner.GenericParameters[0], MethodAttributes.Public);
        read.Parameters.Add(new InjectedParameterAnalysisContext("storage", new ByRefTypeAnalysisContext(owner.GenericParameters[0]),
            ParameterAttributes.None, 0, read));
        var result = Local("result"); var slot = Local("slot");
        var receiver = Local("receiver", kind == "unknown" ? null : Close(derived, _app.SystemTypes.SystemStringType));
        var call = new Instruction(0, OpCode.Call, read, result, receiver, new AddressOf(slot)); var flow = Flow(derived, call);
        Assert.That(CallSiteSignature.Read(call), Is.Null);
        Assert.That(LocalVariables.TypeAddressedLocals(flow), Is.False);
        CallPrototypeInferrer.Run(flow);
        Assert.That(result.Type, Is.Null); Assert.That(slot.Type, Is.Null);
    }

    [TestCase("index")] [TestCase("method")] [TestCase("foreign")] [TestCase("recursive")]
    public void MalformedTemplatesDoNotSupplyGuessedArguments(string kind)
    {
        var derived = Definition("Derived"); var parent = Definition("Parent"); var foreign = Definition("Foreign");
        TypeAnalysisContext argument = kind switch
        {
            "index" => new GenericParameterTypeAnalysisContext("Missing", 4, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, derived),
            "method" => new GenericParameterTypeAnalysisContext("V", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None,
                derived.InjectMethodContext("Unused", _app.SystemTypes.SystemVoidType, MethodAttributes.Static)),
            "foreign" => foreign.GenericParameters[0],
            _ => Close(foreign, derived.GenericParameters[0])
        };
        if (kind == "recursive") ((GenericInstanceTypeAnalysisContext)argument).GenericArguments.Add(argument);
        derived.BaseType = Close(parent, argument);
        Assert.That(GenericReceiverContract.Resolve(Close(derived, _app.SystemTypes.SystemStringType), parent), Is.Null);
    }
}
