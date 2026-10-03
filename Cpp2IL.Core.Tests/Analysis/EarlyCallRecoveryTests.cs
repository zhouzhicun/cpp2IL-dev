using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;
public class EarlyCallRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    [Test] public void NativeSignatureTypesScalarsWithoutInventingPointeeType()
    {
        LocalVariable Local(string name) => new(name, new Register(null, name));
        var result = Local("result"); var pointer = Local("pointer"); var value = Local("value"); var size = Local("size");
        var call = new Instruction(0, OpCode.Call, new Immediate(1), result, pointer, value, size) { NativePrototype = NativeCallPrototype.Find("memset") };
        Assert.That(EarlyCallRecovery.ApplyNativeTypes(call, _app), Is.True);
        Assert.That(pointer.Type, Is.Null);
        Assert.That(result.Type, Is.Null);
        Assert.That(value.Type, Is.SameAs(_app.SystemTypes.SystemInt32Type));
        Assert.That(size.Type, Is.SameAs(_app.SystemTypes.SystemUInt64Type));
        Assert.That(EarlyCallRecovery.ApplyNativeTypes(call, _app), Is.False);
        call.OpCode = OpCode.Move;
        Assert.That(call.NativePrototype, Is.Null);
    }
    [Test] public void UnknownAndVariadicImportsKeepUnknownSignatures()
    {
        Assert.That(NativeCallPrototype.Find("printf"), Is.Null);
        Assert.That(NativeCallPrototype.Find("some_malloc_wrapper"), Is.Null);
        Assert.That(NativeCallPrototype.Find("free")!.Result, Is.EqualTo(NativeAbiType.Void));
    }
    [Test] public void NamedGotCallFeedsExistingMemoryCopyRecovery()
    {
        var type = _app.AllTypes.First(t => t.FullName == "UnityEngine.Vector3");
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "CopyOwner", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var destination = new LocalVariable("dst", new Register(null, "dst"), type);
        var source = new LocalVariable("src", new Register(null, "src"), type);
        var call = new Instruction(0, OpCode.IndirectCall, new LocalVariable("callee", new Register(null, "X17")),
            new LocalVariable("result", new Register(null, "X0")), new AddressOf(destination), new AddressOf(source), new Immediate(12))
            { NativePrototype = NativeCallPrototype.Find("memcpy") };
        method.ControlFlowGraph = new ISILControlFlowGraph([call, new(1, OpCode.Return)]);
        MemoryCopyRecovery.Run(method, late: true);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(call.Operands[0], Is.SameAs(destination));
        Assert.That(call.Operands[1], Is.SameAs(source));
    }

    [TestCase(false)] [TestCase(true)]
    public void ArrayAllocatorTypesItsResultAsSoonAsItsClassArgumentIsKnown(bool delayed)
    {
        var array = new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemStringType);
        var klass = new LocalVariable("klass", new Register(null, "X0"));
        var result = new LocalVariable("result", new Register(null, "X0_v1"));
        var call = new Instruction(0, OpCode.Call, new StringLiteral("SzArrayNew"), result, klass, new Immediate(5));
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Allocate", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", array, MethodAttributes.Static);
        method.ControlFlowGraph = new([call, new(1, OpCode.Return, result)]);
        if (delayed)
        {
            EarlyCallRecovery.Run(method);
            Assert.That(result.Type, Is.Null);
        }
        klass.Type = new RuntimeClassTypeAnalysisContext(array, _app.Assemblies.First());
        EarlyCallRecovery.Run(method);
        Assert.That(result.Type, Is.SameAs(array));
        Assert.That(klass.Type, Is.TypeOf<RuntimeClassTypeAnalysisContext>());
    }

    [TestCase(false)] [TestCase(true)]
    public void AgreedByRefPhiKeepsAddressTypeBeforeInstanceConsumer(bool conflicting)
    {
        var vector = _app.AllTypes.First(t => t.FullName == "UnityEngine.Vector2");
        var consumer = vector.Methods.First(m => !m.IsStatic && m.Name == ".ctor");
        var reference = new ByRefTypeAnalysisContext(vector);
        var left = new LocalVariable("left", new Register(null, "left"), reference);
        var right = new LocalVariable("right", new Register(null, "right"),
            conflicting ? new ByRefTypeAnalysisContext(_app.SystemTypes.SystemInt32Type) : new ByRefTypeAnalysisContext(vector));
        var joined = new LocalVariable("joined", new Register(null, "joined"));
        var flow = Flow(new(0, OpCode.Phi, joined, left, right),
            new(1, OpCode.CallVoid, consumer, joined, new Immediate(1), new Immediate(2)), new(2, OpCode.Return));
        EarlyCallRecovery.Run(flow);
        if (conflicting)
            Assert.That(joined.Type, Is.Not.TypeOf<ByRefTypeAnalysisContext>());
        else
            Assert.That(joined.Type, Is.TypeOf<ByRefTypeAnalysisContext>(), "An agreed address must not become the constructor's value type.");
    }

    [TestCase(false)] [TestCase(true)]
    public void SameNamedGenericParametersFromDifferentOwnersDoNotMergeByRefTypes(bool pointer)
    {
        var first = Flow(new Instruction(0, OpCode.Return));
        var second = Flow(new Instruction(0, OpCode.Return));
        var a = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, first);
        var b = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, second);
        var left = new LocalVariable("left", new Register(null, "left"), new ByRefTypeAnalysisContext(pointer ? new PointerTypeAnalysisContext(a) : a));
        var right = new LocalVariable("right", new Register(null, "right"), new ByRefTypeAnalysisContext(pointer ? new PointerTypeAnalysisContext(b) : b));
        var joined = new LocalVariable("joined", new Register(null, "joined"));
        var flow = Flow(new(0, OpCode.Phi, joined, left, right), new(1, OpCode.Return));
        EarlyCallRecovery.Run(flow);
        Assert.That(joined.Type, Is.Null, "Type names do not establish generic parameter identity.");
    }

    private MethodAnalysisContext Flow(params Instruction[] instructions)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "EarlySignatures", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        method.ControlFlowGraph = new(instructions.ToList());
        method.Locals = instructions.SelectMany(i => i.Operands).OfType<LocalVariable>().Distinct().ToList();
        return method;
    }

    [TestCase(false)] [TestCase(true)]
    public void CallPreprocessingPropagatesArgumentsAndResultsThroughCopies(bool generic)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Factory", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var signature = owner.InjectMethodContext("Convert", _app.SystemTypes.SystemStringType, MethodAttributes.Static, _app.SystemTypes.SystemStringType);
        MethodAnalysisContext callee = signature;
        if (generic)
        {
            var t = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, signature);
            signature.GenericParameters.Add(t);
            signature.OverrideReturnType = t;
            signature.Parameters[0] = new InjectedParameterAnalysisContext("input", t, ParameterAttributes.None, 0, signature);
            callee = new ConcreteGenericMethodAnalysisContext(signature, [], [_app.SystemTypes.SystemStringType]);
        }
        var input = new LocalVariable("input", new Register(null, "input"), _app.SystemTypes.SystemObjectType);
        var argument = new LocalVariable("argument", new Register(null, "argument"));
        var result = new LocalVariable("result", new Register(null, "result"));
        var copy = new LocalVariable("copy", new Register(null, "copy"));
        var method = Flow(new(0, OpCode.Move, argument, input), new(1, OpCode.Call, callee, result, argument),
            new(2, OpCode.Move, copy, result), new(3, OpCode.Return));
        // This is the call-preprocessing entry point, without general field/type recovery.
        EarlyCallRecovery.Run(method);
        Assert.That(input.Type, Is.SameAs(_app.SystemTypes.SystemStringType));
        Assert.That(argument.Type, Is.SameAs(_app.SystemTypes.SystemStringType));
        Assert.That(result.Type, Is.SameAs(_app.SystemTypes.SystemStringType));
        Assert.That(copy.Type, Is.SameAs(_app.SystemTypes.SystemStringType));
    }

    [Test]
    public void PartialFrameTransfersDoNotBackPropagateAggregateTypesIntoIncompletePhis()
    {
        var vector = _app.AllTypes.First(t => t.FullName == "UnityEngine.Vector2");
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "FrameConsumer", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var consumer = owner.InjectMethodContext("Use", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, new ByRefTypeAnalysisContext(vector));
        LocalVariable L(string name) => new(name, new Register(null, name));
        var left = L("left"); var right = L("right"); var joined = L("joined"); var slot = L("stack_-20");
        var flow = Flow(new(0, OpCode.Phi, joined, left, right),
            new Instruction(1, OpCode.Move, slot, joined) { MemoryAccessSize = 4 },
            new(2, OpCode.CallVoid, consumer, new AddressOf(slot)), new(3, OpCode.Return));
        EarlyCallRecovery.Run(flow);
        Assert.That(joined.Type, Is.Null); Assert.That(left.Type, Is.Null); Assert.That(right.Type, Is.Null);
    }

    [Test]
    public void FloatAggregateLanesAndTheirCopiesWinOverWholeValueConsumerBounds()
    {
        var vector = _app.AllTypes.First(t => t.FullName == "UnityEngine.Vector2");
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "AggregateConsumer", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var consumer = owner.InjectMethodContext("Use", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, vector, new ByRefTypeAnalysisContext(vector));
        LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
        var left = L("left"); var right = L("right"); var copy = L("copy"); var joined = L("joined");
        var aggregate = L("aggregate", vector);
        var flow = Flow(new(0, OpCode.ExtractFloatAggregate, left, vector, aggregate, new Immediate(0)),
            new(1, OpCode.ExtractFloatAggregate, right, vector, aggregate, new Immediate(1)),
            new(2, OpCode.Move, copy, left), new(3, OpCode.Phi, joined, left, right),
            new(4, OpCode.CallVoid, consumer, copy, new AddressOf(joined)), new(5, OpCode.Return));
        EarlyCallRecovery.Run(flow);
        foreach (var local in new[] { left, right, copy, joined })
            Assert.That(local.Type, Is.SameAs(_app.SystemTypes.SystemSingleType), local.Name);
    }

    [Test]
    public void RepeatedPreprocessingKeepsResolvedRuntimeHandlesUnwrapped()
    {
        var type = _app.SystemTypes.SystemStringType;
        TypeAnalysisContext[] handles = [new RuntimeClassTypeAnalysisContext(type, type.DeclaringAssembly), new RgctxTableTypeAnalysisContext(type, type.DeclaringAssembly),
            new MethodRgctxTableTypeAnalysisContext(Flow(new Instruction(0, OpCode.Return)), type.DeclaringAssembly)];
        foreach (var handle in handles)
        {
            var local = new LocalVariable("handle", new Register(null, "handle"));
            var flow = Flow(new(0, OpCode.Move, local, handle), new(1, OpCode.Return));
            for (var round = 0; round < 3; round++)
            {
                EarlyCallRecovery.Run(flow);
                LocalVariables.SeedSourceTypes(flow);
                Assert.That(local.Type, Is.SameAs(handle));
                Assert.That(Cpp2IL.Core.Analysis.Inference.ReferenceTypeConstraints.IsReference(local.Type), Is.False);
            }
        }
    }

    [Test]
    public void MethodInfoCallAndItsConstraintsPropagateAcrossCfgBlocksBeforeFieldResolution()
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Indirect", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var callee = owner.InjectMethodContext("Convert", _app.SystemTypes.SystemStringType, MethodAttributes.Static, _app.SystemTypes.SystemStringType);
        var handle = new LocalVariable("info", new Register(null, "info"));
        var argument = new LocalVariable("argument", new Register(null, "argument"), _app.SystemTypes.SystemObjectType);
        var result = new LocalVariable("result", new Register(null, "result"));
        var copy = new LocalVariable("copy", new Register(null, "copy"));
        var call = new Instruction(2, OpCode.IndirectCall, new MemoryOperand(handle), result, argument);
        var flow = Flow(new(0, OpCode.Move, handle, new RuntimeMethodInfoAnalysisContext(callee, owner.DeclaringAssembly)),
            new(1, OpCode.Jump, call), call, new(3, OpCode.Move, copy, result), new(4, OpCode.Return));
        Assert.That(flow.ControlFlowGraph!.Blocks.Count, Is.GreaterThan(3));
        EarlyCallRecovery.Run(flow);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(call.Operands[0], Is.SameAs(callee));
        Assert.That(argument.Type, Is.SameAs(_app.SystemTypes.SystemStringType));
        Assert.That(result.Type, Is.SameAs(_app.SystemTypes.SystemStringType));
        Assert.That(copy.Type, Is.SameAs(_app.SystemTypes.SystemStringType));
    }

    [TestCase(false)] [TestCase(true)]
    public void GenericReceiverInstantiatesTheWholeSignature(bool valueArgument)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "GenericReceiver", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var t = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, owner);
        owner.GenericParameters.Add(t);
        var callee = owner.InjectMethodContext("Convert", t, MethodAttributes.Public, t);
        var actual = valueArgument ? _app.SystemTypes.SystemInt32Type : _app.SystemTypes.SystemStringType;
        var receiver = new LocalVariable("receiver", new Register(null, "receiver"), new GenericInstanceTypeAnalysisContext(owner, [actual]));
        var argument = new LocalVariable("argument", new Register(null, "argument"));
        var result = new LocalVariable("result", new Register(null, "result"));
        EarlyCallRecovery.Run(Flow(new(0, OpCode.Call, callee, result, receiver, argument), new(1, OpCode.Return)));
        Assert.That(argument.Type, Is.SameAs(actual));
        Assert.That(result.Type, Is.SameAs(actual));
    }

    [Test]
    public void NativeEvidenceCaptureLeavesBoxingForNormalizationBeforeManagedConstraints()
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "BoxConsumer", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var callee = owner.InjectMethodContext("Ignore", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, _app.SystemTypes.SystemInt32Type);
        var boxed = new LocalVariable("boxed", new Register(null, "boxed"));
        var copy = new LocalVariable("copy", new Register(null, "copy"));
        var value = new LocalVariable("value", new Register(null, "value"), _app.SystemTypes.SystemInt32Type);
        var boxing = new Instruction(0, OpCode.Call, new StringLiteral("il2cpp_value_box"), boxed, _app.SystemTypes.SystemInt32Type, new AddressOf(value));
        var flow = Flow(boxing, new(1, OpCode.Move, copy, boxed), new(2, OpCode.CallVoid, callee, copy), new(3, OpCode.Return));
        EarlyCallRecovery.CaptureNativeEvidence(flow);
        Assert.That(boxed.Type, Is.Null); Assert.That(copy.Type, Is.Null);
        KeyFunctionRecovery.Run(flow);
        Assert.That(boxing.OpCode, Is.EqualTo(OpCode.Box));
        EarlyCallRecovery.Run(flow);
        Assert.That(boxed.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(copy.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
    }

    [Test]
    public void SharedStaticGenericOwnerWaitsForMethodInfoBeforeTypingValueArguments()
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "GenericOwner", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var t = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, owner);
        owner.GenericParameters.Add(t);
        var envelope = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Envelope", _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public);
        var value = new GenericParameterTypeAnalysisContext("V", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, envelope);
        envelope.GenericParameters.Add(value); envelope.InjectFieldContext("Value", value, FieldAttributes.Public);
        var signature = owner.InjectMethodContext("Use", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, new GenericInstanceTypeAnalysisContext(envelope, [t]));
        var shared = new ConcreteGenericMethodAnalysisContext(signature, [_app.SystemTypes.SystemObjectType], []);
        var precise = new ConcreteGenericMethodAnalysisContext(signature, [_app.SystemTypes.SystemStringType], []);
        var argument = new LocalVariable("argument", new Register(null, "argument"));
        var hidden = new LocalVariable("methodInfo", new Register(null, "methodInfo"));
        var call = new Instruction(0, OpCode.CallVoid, shared, argument, hidden);
        var flow = Flow(call, new(1, OpCode.Return));
        EarlyCallRecovery.Run(flow);
        Assert.That(argument.Type, Is.Null);
        hidden.Type = new RuntimeMethodInfoAnalysisContext(precise, owner.DeclaringAssembly);
        EarlyCallRecovery.Run(flow);
        Assert.That(call.Operands[0], Is.SameAs(precise));
        Assert.That(argument.Type?.FullName, Is.EqualTo(precise.Parameters[0].ParameterType.FullName));
    }

    [Test]
    public void PartialGenericSignatureWaitsForItsMethodArguments()
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Partial", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var definition = owner.InjectMethodContext("Convert", _app.SystemTypes.SystemObjectType, MethodAttributes.Static);
        var t = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, definition);
        definition.GenericParameters.Add(t); definition.OverrideReturnType = t;
        definition.Parameters.Add(new InjectedParameterAnalysisContext("input", t, ParameterAttributes.None, 0, definition));
        var input = new LocalVariable("input", new Register(null, "input"), _app.SystemTypes.SystemObjectType);
        var result = new LocalVariable("result", new Register(null, "result"));
        var copy = new LocalVariable("copy", new Register(null, "copy"));
        var call = new Instruction(0, OpCode.Call, new ConcreteGenericMethodAnalysisContext(definition, [], []), result, input);
        var flow = Flow(call, new(1, OpCode.Move, copy, result), new(2, OpCode.Return));
        EarlyCallRecovery.Run(flow);
        Assert.That(result.Type, Is.Null); Assert.That(copy.Type, Is.Null);
        Assert.That(input.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        call.SetOperand(0, new ConcreteGenericMethodAnalysisContext(definition, [], [_app.SystemTypes.SystemStringType]));
        EarlyCallRecovery.Run(flow);
        Assert.That(result.Type, Is.SameAs(_app.SystemTypes.SystemStringType));
        Assert.That(copy.Type, Is.SameAs(_app.SystemTypes.SystemStringType));
        Assert.That(input.Type, Is.SameAs(_app.SystemTypes.SystemStringType));
    }

    [Test]
    public void IncompletePhiDoesNotCopyOneBranchesTypeBackIntoUnknownProducers()
    {
        var known = new LocalVariable("known", new Register(null, "known"), _app.SystemTypes.SystemStringType);
        var unknown = new LocalVariable("unknown", new Register(null, "unknown"));
        var joined = new LocalVariable("joined", new Register(null, "joined"));
        var condition = new LocalVariable("condition", new Register(null, "condition"));
        EarlyCallRecovery.Run(Flow(new(0, OpCode.Move, unknown, new MemoryOperand(new LocalVariable("owner", new Register(null, "owner")), addend: 16)),
            new(1, OpCode.Phi, joined, known, unknown), new(2, OpCode.CheckEqual, condition, joined, new Immediate(0)), new(3, OpCode.Return)));
        Assert.That(unknown.Type, Is.Null);
        Assert.That(joined.Type, Is.Null);
        Assert.That(known.Type, Is.SameAs(_app.SystemTypes.SystemStringType));
    }

    [Test]
    public void RawRegisterBanksAreNotMistakenForManagedParameterPositions()
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Raw", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var callee = owner.InjectMethodContext("Use", _app.SystemTypes.SystemStringType, MethodAttributes.Static, _app.SystemTypes.SystemStringType);
        var argument = new LocalVariable("argument", new Register(null, "X0"));
        var result = new LocalVariable("result", new Register(null, "X0_v1"));
        var call = new Instruction(0, OpCode.Call, callee, result, argument) { CallArgumentLayout = CallArgumentLayout.NativeRegisters };
        EarlyCallRecovery.Run(Flow(call, new(1, OpCode.Return)));
        Assert.That(argument.Type, Is.Null);
        Assert.That(result.Type, Is.Null);
    }
}
