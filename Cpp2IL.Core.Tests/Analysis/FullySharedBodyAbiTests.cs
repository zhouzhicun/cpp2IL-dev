using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

[NonParallelizable]
public class FullySharedBodyAbiTests
{
    private ApplicationAnalysisContext _app = null!;
    private readonly Arm64CallingConventionResolver _abi = new();
    private const ulong Entry = 0xFFFFFFFFFF001000;
    [SetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    [TearDown] public void Cleanup() => _app.MethodsByAddress.Remove(Entry);

    private sealed class NativeMethod(TypeAnalysisContext owner, TypeAnalysisContext result, MethodAttributes attributes,
        TypeAnalysisContext[] parameters) : InjectedMethodAnalysisContext(owner, "Native", result, attributes, parameters)
    {
        public override ulong UnderlyingPointer => Entry;
    }

    private (NativeMethod Method, GenericParameterTypeAnalysisContext T, TypeAnalysisContext Marker) Make(bool instance, int count,
        string markerName = "__Il2CppFullySharedGenericType")
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Shared" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var t = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, owner);
        owner.GenericParameters.Add(t);
        var marker = new InjectedTypeAnalysisContext(owner.DeclaringAssembly, "Unity.IL2CPP.Metadata", markerName,
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = new NativeMethod(owner, t, instance ? MethodAttributes.Public : MethodAttributes.Public | MethodAttributes.Static,
            Enumerable.Repeat(_app.SystemTypes.SystemObjectType, count).ToArray());
        var shared = new ConcreteGenericMethodAnalysisContext(method, [marker], []);
        _app.MethodsByAddress[Entry] = [method, shared];
        return (method, t, marker);
    }

    [TestCase(true, 0, "X1", "X2")]
    [TestCase(false, 2, "X2", "X3")]
    [TestCase(false, 7, "X7", "stack_0")]
    [TestCase(false, 8, "stack_0", "stack_8")]
    public void NativeResultPrecedesMethodInfoWithoutChangingAdapterSignature(bool instance, int count, string buffer, string info)
    {
        var (method, _, _) = Make(instance, count);
        var incoming = _abi.ResolveForNativeBody(method);
        Assert.That(incoming.Length, Is.EqualTo(count + (instance ? 1 : 0) + 1));
        Assert.That(Location(_abi.NativeBodyReturnBuffer(method)!), Is.EqualTo(buffer));
        Assert.That(Location(incoming[^1]), Is.EqualTo(info));
        Assert.That(_abi.ResolveForManaged(method).Select(Location), Is.EqualTo(
            Enumerable.Range(0, incoming.Length).Select(i => i < 8 ? "X" + i : "stack_" + ((i - 8) * 8).ToString("X"))));
        Assert.That(_abi.HiddenReturnBufferRegister(method), Is.Null, "a standard MethodInfo adapter must not inherit the raw implementation ABI");
    }

    [Test]
    public void ReusedArgumentRegisterDoesNotEscapeAsTheManagedGenericResult()
    {
        var (method,_,_)=Make(true,0);
        var previous=_app.InstructionSet;
        try
        {
            _app.InstructionSet=new NewArmV8InstructionSet();
            Register R(string name)=>new(null,name);
            var overwrite=new Instruction(1,OpCode.Move,R("X1"),new Immediate(123)){IntegerMoveWidth=64};
            var ret=new Instruction(2,OpCode.Return,R("X1"));
            method.ControlFlowGraph=new([new(0,OpCode.Move,R("X19"),R("X1")){IntegerMoveWidth=64},overwrite,ret]);
            method.ParameterOperands=_abi.ResolveForNativeBody(method).ToList();method.DominatorInfo=new(method.ControlFlowGraph);
            Cpp2IL.Core.Analysis.SsaForm.Build(method);Cpp2IL.Core.Analysis.LocalVariables.CreateAll(method);
            var storage=method.Locals.Single(l=>l.Register.Name=="RETURN_BUFFER_STORAGE");
            Assert.That(ret.Operands[0],Is.SameAs(storage));
            Assert.That(storage.IsReturn,Is.True);
            Assert.That(((LocalVariable)overwrite.Destination!).IsReturn,Is.False);
            Assert.That(overwrite.Destination,Is.Not.SameAs(storage));
        }
        finally{_app.InstructionSet=previous;}
    }

    [TestCase("OtherType")] [TestCase("T")]
    public void ArbitraryGenericInstantiationsDoNotEnableFullySharedAbi(string name)
    {
        var (method, _, _) = Make(true, 0, name);
        Assert.That(Arm64FullySharedBody.Find(method), Is.Null);
        Assert.That(_abi.NativeBodyReturnBuffer(method), Is.Null);
        Assert.That(Location(_abi.ResolveForNativeBody(method)[^1]), Is.EqualTo("X1"));
    }

    [Test]
    public void FoldedUnrelatedDefinitionDoesNotLendItsSharedAbi()
    {
        var (method, t, marker) = Make(true, 0);
        var other = new NativeMethod(method.DeclaringType!, t, MethodAttributes.Public, []);
        _app.MethodsByAddress[Entry] = [method, new ConcreteGenericMethodAnalysisContext(other, [marker], [])];
        Assert.That(Arm64FullySharedBody.Find(method), Is.Null);
    }

    [Test]
    public void VoidAndReferenceReturnsDoNotConsumeAnExtraArgument()
    {
        var (method, _, _) = Make(true, 3);
        foreach (var type in new[] { _app.SystemTypes.SystemVoidType, _app.SystemTypes.SystemObjectType })
        {
            method.ReturnType = type;
            var marker = ((ConcreteGenericMethodAnalysisContext)_app.MethodsByAddress[Entry][1]).TypeGenericParameters[0];
            _app.MethodsByAddress[Entry] = [method, new ConcreteGenericMethodAnalysisContext(method, [marker], [])];
            Assert.That(_abi.NativeBodyReturnBuffer(method), Is.Null);
            Assert.That(Location(_abi.ResolveForNativeBody(method)[^1]), Is.EqualTo("X4"));
        }
    }

    [Test]
    public void InlineGenericValueFieldsDetermineVariableSizeButReferencesAndStaticsDoNot()
    {
        var (method, t, marker) = Make(false, 0);
        var value = new InjectedTypeAnalysisContext(method.DeclaringType!.DeclaringAssembly, "Independent", "Container",
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        var u = new GenericParameterTypeAnalysisContext("U", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, value);
        value.GenericParameters.Add(u);
        value.InjectFieldContext("Static", u, FieldAttributes.Public | FieldAttributes.Static);
        value.InjectFieldContext("Ref", new ByRefTypeAnalysisContext(u), FieldAttributes.Public);
        var instance = new GenericInstanceTypeAnalysisContext(value, [marker]);
        Assert.That(Arm64FullySharedBody.VariableSize(instance), Is.False);
        value.InjectFieldContext("Value", u, FieldAttributes.Public);
        Assert.That(Arm64FullySharedBody.VariableSize(instance), Is.True);
        Assert.That(Arm64FullySharedBody.VariableSize(new GenericInstanceTypeAnalysisContext(value, [_app.SystemTypes.SystemInt32Type])), Is.False);
        Assert.That(Arm64FullySharedBody.VariableSize(new SzArrayTypeAnalysisContext(t)), Is.False);
        Assert.That(Arm64FullySharedBody.VariableSize(new ByRefTypeAnalysisContext(t)), Is.False);
        t.Attributes = GenericParameterAttributes.ReferenceTypeConstraint;
        Assert.That(Arm64FullySharedBody.VariableSize(t), Is.False);
    }

    [TestCase(0)] [TestCase(8)]
    public void SsaKeepsReturnStorageSeparateFromMethodInfoAndReusedScratch(int count)
    {
        var (method, t, _) = Make(false, count);
        var previous = _app.InstructionSet;
        try
        {
            _app.InstructionSet = new NewArmV8InstructionSet();
            IOperand Normalize(IOperand operand) => operand is StackOffset ? new Register(null, Location(operand)) : operand;
            method.ParameterOperands = _abi.ResolveForNativeBody(method).Select(Normalize).ToList();
            var buffer = Normalize(_abi.NativeBodyReturnBuffer(method)!);
            var metadata = method.ParameterOperands[^1];
            var saved = new Instruction(0, OpCode.Move, new Register(null, "X19"), buffer) { IntegerMoveWidth = 64 };
            var read = new Instruction(1, OpCode.Move, new Register(null, "X20"), new MemoryOperand(metadata, addend: 32));
            var overwritten = new Instruction(2, OpCode.Move, buffer, new Immediate(17));
            method.ControlFlowGraph = new([saved, read, overwritten, new(3, OpCode.Return, new Register(null, "X19"))]);
            method.DominatorInfo = new(method.ControlFlowGraph); method.AnalysisWarnings = [];
            SsaForm.Build(method); LocalVariables.CreateAll(method);
            var storage = method.Locals.Single(l => l.Name == "returnBuffer");
            Assert.That(storage.Type, Is.SameAs(t));
            Assert.That(saved.Operands[1], Is.TypeOf<AddressOf>());
            Assert.That(((AddressOf)saved.Operands[1]).Target, Is.SameAs(storage));
            Assert.That(method.ParameterLocals.Single(l => l.IsMethodInfo).Register.Name, Is.EqualTo(Location(metadata)));
            Assert.That(overwritten.Destination, Is.Not.SameAs(storage));
        }
        finally { _app.InstructionSet = previous; }
    }

    private static string Location(IOperand operand) => operand is Register register ? register.Name
        : operand is StackOffset stack ? "stack_" + stack.Offset.ToString("X") : throw new ArgumentException("Not a native location");

    [Test]
    public void NoReadInRawImplementationDoesNotEraseAnAdapterArgument()
    {
        var (target, _, _) = Make(false, 1);
        var caller = new NativeMethod(target.DeclaringType!, _app.SystemTypes.SystemVoidType, MethodAttributes.Static, []);
        var call = new Instruction(0, OpCode.Call, target, new LocalVariable("result", new Register(null, "RESULT")),
            new Immediate(123), new Immediate(0)) { CallArgumentLayout = CallArgumentLayout.Signature };
        caller.ControlFlowGraph = new([call, new(1, OpCode.Return)]);
        Assert.That(UnusedArgumentRecovery.Run(caller, _abi, (_, _) => true), Is.False);
        Assert.That(call.Operands[2], Is.EqualTo(new Immediate(123)));
    }
}
