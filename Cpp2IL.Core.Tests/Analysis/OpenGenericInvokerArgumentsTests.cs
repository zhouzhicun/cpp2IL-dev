using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

[NonParallelizable]
public class OpenGenericInvokerArgumentsTests
{
    private ApplicationAnalysisContext _app = null!;
    [SetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private static Instruction MemoryMove(IOperand destination, IOperand source) => new(-1, OpCode.Move, destination, source)
        { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
    private sealed record Case(InjectedMethodAnalysisContext Method, InjectedMethodAnalysisContext Callee,
        ConcreteGenericMethodAnalysisContext Target, GenericParameterTypeAnalysisContext T,
        Func<TypeAnalysisContext, TypeAnalysisContext> Shape, LocalVariable Input, LocalVariable Args,
        Instruction Store, Instruction Call, List<Instruction> Code);

    private Case Make(string shape = "class")
    {
        RuntimeLayoutContract.Attach(_app, new Dictionary<string, int>
            { ["MethodInfo.methodPointer"] = 0, ["MethodInfo.invoker_method"] = 16 },
            nativeAbis: new Dictionary<string, int> { ["InvokerMethod.signature"] = 2 });
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "OpenInvoker" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", _app.SystemTypes.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static);
        var callee = owner.InjectMethodContext("Identity", _app.SystemTypes.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static);
        var t = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, method);
        var u = new GenericParameterTypeAnalysisContext("U", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, callee);
        method.GenericParameters.Add(t); callee.GenericParameters.Add(u);
        var wrapper = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Wrapper" + Guid.NewGuid().ToString("N") + "`1",
            shape == "value" ? _app.SystemTypes.SystemValueTypeType : _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        wrapper.GenericParameters.Add(new GenericParameterTypeAnalysisContext("V", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR,
            GenericParameterAttributes.None, wrapper));
        TypeAnalysisContext Shape(TypeAnalysisContext argument) => shape switch
        {
            "array" => new SzArrayTypeAnalysisContext(argument),
            "matrix" => new ArrayTypeAnalysisContext(argument, 2),
            "nested" => new GenericInstanceTypeAnalysisContext(wrapper, [new SzArrayTypeAnalysisContext(argument)]),
            "parameter" => argument,
            _ => new GenericInstanceTypeAnalysisContext(wrapper, [argument])
        };
        var callerType = Shape(t); var calleeType = Shape(u);
        method.Parameters.Add(new InjectedParameterAnalysisContext("input", callerType, ParameterAttributes.None, 0, method));
        callee.Parameters.Add(new InjectedParameterAnalysisContext("input", calleeType, ParameterAttributes.None, 0, callee));
        method.ReturnType = callerType; callee.ReturnType = calleeType;
        var target = new ConcreteGenericMethodAnalysisContext(callee, [], [t]);
        var input = Local("input", callerType); input.ParameterIndex = 0;
        var args = Local("stack_-20"); var storage = Local("storage", callerType);
        var info = Local("info", new RuntimeMethodInfoAnalysisContext(target, owner.DeclaringAssembly));
        var fn = Local("fn"); var invoker = Local("invoker"); var nativeReturn = Local("nativeReturn");
        var store = MemoryMove(args, input);
        var call = new Instruction(-1, OpCode.IndirectCall, invoker, nativeReturn, fn, info,
            new Immediate(0), new AddressOf(args), new AddressOf(storage))
            { CallArgumentLayout = CallArgumentLayout.NativeRegisters, Address = 0x1000 };
        List<Instruction> code = [store, new(-1, OpCode.Move, info, info.Type!),
            MemoryMove(fn, new MemoryOperand(info)), MemoryMove(invoker, new MemoryOperand(info, addend: 16)), call,
            new(-1, OpCode.Return, storage)];
        method.ParameterLocals = [input]; method.Locals = [input, args, storage, info, fn, invoker, nativeReturn];
        method.AnalysisWarnings = []; method.ControlFlowGraph = new(code);
        return new(method, callee, target, t, Shape, input, args, store, call, code);
    }

    private static void Rebuild(Case f) => f.Method.ControlFlowGraph = new(f.Code);
    private static Instruction ManagedCall(Case f) => f.Method.ControlFlowGraph!.Instructions.Single(i => i.IsCall && i.Address == 0x1000);
    private static LocalVariable Feed(Case f, Instruction producer, TypeAnalysisContext? type)
    {
        var value = Local("produced", type);
        producer.Destination = value;
        f.Method.Locals.Add(value);
        f.Code.Insert(0, producer);
        f.Store.SetOperand(1, value);
        Rebuild(f);
        return value;
    }

    [TestCase("class")] [TestCase("array")] [TestCase("matrix")] [TestCase("nested")]
    public void OpenReferenceShapesKeepTheirTypeArgumentsAndOriginalValue(string shape)
    {
        var f = Make(shape); var originalType = f.Input.Type;
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(ManagedCall(f).Operands[0], Is.SameAs(f.Target));
        Assert.That(ManagedCall(f).Operands[2], Is.SameAs(f.Input));
        Assert.That(f.Input.Type, Is.SameAs(originalType), "A call prototype must not retype the input.");
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.False);
    }

    [TestCase("class")] [TestCase("array")]
    public void NullIsAReferenceArgumentWithoutInventingAGenericInstantiation(string shape)
    {
        var f = Make(shape); var nil = new Immediate(0); f.Store.SetOperand(1, nil); Rebuild(f);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        Assert.That(ManagedCall(f).Operands[2], Is.EqualTo(nil));
    }

    [TestCase(0)] [TestCase(64)]
    public void FullWidthCopyKeepsIndependentParameterEvidence(int width)
    {
        var f = Make();
        var copy = new Instruction(-1, OpCode.Move, Local("temporary"), f.Input) { IntegerMoveWidth = width };
        var value = Feed(f, copy, f.Input.Type);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        Assert.That(ManagedCall(f).Operands[2], Is.SameAs(value));
    }

    [Test]
    public void ManagedProducerReturnProvidesIndependentOpenReferenceEvidence()
    {
        var f = Make();
        var producer = new Instruction(-1, OpCode.Call, f.Target, Local("temporary"), f.Input)
            { CallArgumentLayout = CallArgumentLayout.Signature };
        var value = Feed(f, producer, f.Input.Type);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        Assert.That(ManagedCall(f).Operands[2], Is.SameAs(value));
        Assert.That(producer.OpCode, Is.EqualTo(OpCode.Call));
    }

    [Test]
    public void ResolvedFieldReadUsesFieldMetadataAndItsFullReferenceTransfer()
    {
        var f = Make(); var expected = f.Input.Type!;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "FieldOwner" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var field = owner.InjectFieldContext("Value", expected, FieldAttributes.Public);
        f.Input.Type = owner; f.Method.Parameters[0].ParameterType = owner;
        var value = Feed(f, MemoryMove(Local("temporary"), new FieldReference(field, f.Input, 16)), expected);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        Assert.That(ManagedCall(f).Operands[2], Is.SameAs(value));
    }

    [Test]
    public void ResolvedArrayElementReadUsesTheActualElementContract()
    {
        var f = Make(); var expected = f.Input.Type!;
        var array = new SzArrayTypeAnalysisContext(expected);
        f.Input.Type = array; f.Method.Parameters[0].ParameterType = array;
        var value = Feed(f, MemoryMove(Local("temporary"), new ArrayAccess(f.Input, new Immediate(0))), expected);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        Assert.That(ManagedCall(f).Operands[2], Is.SameAs(value));
    }

    [Test]
    public void OpenArrayArgumentExecutesForValueAndReferenceElementsAndNull()
    {
        var f = Make("array");
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        SsaSimplifier.Run(f.Method); Simplifier.Simplify(f.Method);
        var harness = new AggregateExecutionHarness(_app);
        f.Callee.DeclaringType!.PutExtraData("AsmResolverType", harness.Owner);
        var identity = harness.Method(f.Callee); identity.CilMethodBody = new CilMethodBody();
        identity.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); identity.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Method).GetMethod("Run")!;
        foreach (var element in new[] { typeof(int), typeof(Guid), typeof(string) })
        {
            var closed = run.MakeGenericMethod(element);
            var input = Array.CreateInstance(element, 2);
            Assert.That(closed.Invoke(null, [input]), Is.SameAs(input));
            Assert.That(closed.Invoke(null, [null]), Is.Null);
        }
    }

    [TestCase("erased-object")] [TestCase("unknown-type")] [TestCase("foreign-parameter-owner")]
    [TestCase("different-instantiation")] [TestCase("raw-frame-load")]
    [TestCase("truncated-copy")] [TestCase("floating-copy")] [TestCase("unproved-typed-value")]
    [TestCase("conflicting-return")] [TestCase("conflicting-evidence")] [TestCase("pending-evidence")]
    [TestCase("narrow-store")] [TestCase("floating-store")] [TestCase("address-instead-of-reference")]
    public void MissingOrContradictoryProducerEvidenceDoesNotPromoteThePrototype(string variant)
    {
        var f = Make(); var expected = f.Input.Type!;
        switch (variant)
        {
            case "erased-object":
                // Deliberately retain the stale narrow local type: the method's public contract wins.
                f.Method.Parameters[0].ParameterType = _app.SystemTypes.SystemObjectType; break;
            case "unknown-type": f.Input.Type = null; break;
            case "foreign-parameter-owner":
                var other = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR,
                    GenericParameterAttributes.None, f.Callee);
                f.Input.Type = f.Shape(other); f.Method.Parameters[0].ParameterType = f.Input.Type; break;
            case "different-instantiation":
                f.Input.Type = f.Shape(_app.SystemTypes.SystemStringType); f.Method.Parameters[0].ParameterType = f.Input.Type; break;
            case "raw-frame-load":
                Feed(f, MemoryMove(Local("temporary"), Local("stack_-60", expected)), expected); break;
            case "truncated-copy":
                Feed(f, new(-1, OpCode.Move, Local("temporary"), f.Input) { IntegerMoveWidth = 32 }, expected); break;
            case "floating-copy":
                Feed(f, new(-1, OpCode.Move, Local("temporary"), f.Input) { FloatingMoveWidth = 64 }, expected); break;
            case "unproved-typed-value":
                var unproved = Local("typedOnly", expected); f.Method.Locals.Add(unproved); f.Store.SetOperand(1, unproved); break;
            case "conflicting-return":
                var wrong = ((InjectedTypeAnalysisContext)f.Method.DeclaringType!).InjectMethodContext("WrongProducer",
                    _app.SystemTypes.SystemStringType, MethodAttributes.Public | MethodAttributes.Static);
                Feed(f, new(-1, OpCode.Call, wrong, Local("temporary")) { CallArgumentLayout = CallArgumentLayout.Signature }, expected); break;
            case "conflicting-evidence": f.Input.ReferenceTypeResolution = new(expected, true, []); break;
            case "pending-evidence": f.Input.ReferenceTypeResolution = new(expected, false, [], PendingSource: true); break;
            case "narrow-store": f.Store.MemoryAccessSize = 4; f.Store.NativeMemoryAccess = new(4, 32, false, false, false); break;
            case "floating-store": f.Store.NativeMemoryAccess = new(8, 64, false, true, false); break;
            case "address-instead-of-reference": f.Store.SetOperand(1, new AddressOf(f.Input)); break;
        }
        Rebuild(f); var typeBefore = f.Input.Type;
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.False);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.IndirectCall));
        Assert.That(f.Input.Type, Is.SameAs(typeBefore));
    }

    [TestCase("parameter")] [TestCase("value")]
    public void RuntimeDependentGenericRepresentationRemainsUnsupported(string shape)
    {
        var f = Make(shape);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.False);
        f.Store.SetOperand(1, new Immediate(0)); Rebuild(f);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.False, "A zero argument does not prove an unconstrained T or struct uses reference ABI.");
    }
}
