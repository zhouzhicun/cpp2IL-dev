using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

[NonParallelizable]
public class VoidInvokerOutputTests
{
    private const int Sentinel = 0x1234567;
    private ApplicationAnalysisContext _app = null!;
    [SetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private static Instruction MemoryMove(IOperand destination, IOperand source) => new(-1, OpCode.Move, destination, source)
        { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
    private sealed record Case(InjectedMethodAnalysisContext Method, InjectedMethodAnalysisContext Callee,
        MethodAnalysisContext Target, LocalVariable Input, LocalVariable SentinelSlot, LocalVariable Info,
        Instruction InfoMove, Instruction MethodLoad, Instruction InvokerLoad, Instruction Store, Instruction Call,
        List<Instruction> Code);

    private void Attach(int abi = 2) => RuntimeLayoutContract.Attach(_app, new Dictionary<string, int>
        { ["MethodInfo.methodPointer"] = 0, ["MethodInfo.invoker_method"] = 16 },
        nativeAbis: new Dictionary<string, int> { ["InvokerMethod.signature"] = abi });

    private Case Make(string output, bool generic = false)
    {
        Attach();
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "VoidInvoker" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", _app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static);
        var callee = owner.InjectMethodContext("Observe", _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static);
        TypeAnalysisContext inputType = _app.SystemTypes.SystemObjectType, targetType = inputType;
        GenericParameterTypeAnalysisContext? t = null;
        if (generic)
        {
            t = new("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, method);
            var u = new GenericParameterTypeAnalysisContext("U", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, callee);
            method.GenericParameters.Add(t); callee.GenericParameters.Add(u);
            inputType = new SzArrayTypeAnalysisContext(t); targetType = new SzArrayTypeAnalysisContext(u);
        }
        method.Parameters.Add(new InjectedParameterAnalysisContext("input", inputType, ParameterAttributes.None, 0, method));
        method.Parameters.Add(new InjectedParameterAnalysisContext("residue", _app.SystemTypes.SystemObjectType, ParameterAttributes.None, 1, method));
        method.Parameters.Add(new InjectedParameterAnalysisContext("unknownFrame", _app.SystemTypes.SystemIntPtrType, ParameterAttributes.None, 2, method));
        callee.Parameters.Add(new InjectedParameterAnalysisContext("input", targetType, ParameterAttributes.None, 0, callee));
        MethodAnalysisContext target = generic ? new ConcreteGenericMethodAnalysisContext(callee, [], [t!]) : callee;
        var input = Local("input", inputType); input.ParameterIndex = 0;
        var residue = Local("residue", _app.SystemTypes.SystemObjectType); residue.ParameterIndex = 1;
        var unknownFrame = Local("unknownFrame", _app.SystemTypes.SystemIntPtrType); unknownFrame.ParameterIndex = 2;
        var sentinel = Local("stack_-40", _app.SystemTypes.SystemInt32Type);
        var args = Local("stack_-20");
        var info = Local("info", new RuntimeMethodInfoAnalysisContext(target, owner.DeclaringAssembly));
        var pointer = Local("pointer"); var invoker = Local("invoker"); var nativeReturn = Local("nativeReturn");
        var store = MemoryMove(args, input);
        var infoMove = new Instruction(-1, OpCode.Move, info, info.Type!);
        var methodLoad = MemoryMove(pointer, new MemoryOperand(info));
        var invokerLoad = MemoryMove(invoker, new MemoryOperand(info, addend: 16));
        IOperand returnAddress = output switch
        {
            "zero" => new Immediate(0),
            "nonzero" => new Immediate(0x7654321),
            "typed-object" => residue,
            "frame" => new AddressOf(sentinel),
            "unknown-frame" => new AddressOf(new MemoryOperand(unknownFrame, addend: 24)),
            "argument-alias" => new AddressOf(args),
            _ => throw new ArgumentOutOfRangeException(nameof(output))
        };
        var call = new Instruction(-1, OpCode.IndirectCall, invoker, nativeReturn, pointer, info,
            new Immediate(0), new AddressOf(args), returnAddress)
            { CallArgumentLayout = CallArgumentLayout.NativeRegisters, Address = 0x1000 };
        List<Instruction> code = [new(-1, OpCode.WriteLocal, sentinel, new Immediate(Sentinel)), store, infoMove,
            methodLoad, invokerLoad, call, new(-1, OpCode.Return, sentinel)];
        method.ParameterLocals = [input, residue, unknownFrame];
        method.Locals = [input, residue, unknownFrame, sentinel, args, info, pointer, invoker, nativeReturn];
        method.AnalysisWarnings = []; method.ControlFlowGraph = new(code);
        return new(method, callee, target, input, sentinel, info, infoMove, methodLoad, invokerLoad, store, call, code);
    }

    [TestCase("zero", false)] [TestCase("nonzero", false)] [TestCase("typed-object", false)]
    [TestCase("frame", false)] [TestCase("unknown-frame", false)] [TestCase("argument-alias", false)]
    [TestCase("zero", true)] [TestCase("nonzero", true)] [TestCase("typed-object", true)]
    [TestCase("frame", true)] [TestCase("unknown-frame", true)] [TestCase("argument-alias", true)]
    public void VoidCallExecutesAndDoesNotWriteThroughUnusedOutput(string output, bool generic)
    {
        var f = Make(output, generic);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.Nop));
        var managed = f.Method.ControlFlowGraph!.Instructions.Single(i => i.IsCall);
        Assert.That(managed.OpCode, Is.EqualTo(OpCode.CallVoid));
        Assert.That(managed.Operands, Is.EqualTo(new IOperand[] { f.Target, f.Input }));
        Assert.That(f.Method.ControlFlowGraph.Instructions.Count(i => i.OpCode == OpCode.WriteLocal), Is.EqualTo(1),
            "Only the original output sentinel initialization may remain; a void invoker has no result write.");
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.False);
        SsaSimplifier.Run(f.Method); Simplifier.Simplify(f.Method);
        var harness = new AggregateExecutionHarness(_app);
        f.Callee.DeclaringType!.PutExtraData("AsmResolverType", harness.Owner);
        if (generic)
        {
            // A generic member reference rebuilds the base signature instead of using
            // AsmResolverMethod. Map that fixture signature, including System.Void.
            // The already-instantiated target keeps its canonical void return identity.
            f.Callee.ReturnType = harness.Map(f.Callee.ReturnType);
            foreach (var parameter in f.Callee.Parameters) parameter.ParameterType = harness.Map(parameter.ParameterType);
            Assert.That(f.Target.IsVoid, Is.True);
        }
        var observe = harness.Method(f.Callee); observe.CilMethodBody = new CilMethodBody();
        var attributes = AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Static;
        var calls = new FieldDefinition("Calls", attributes, new FieldSignature(harness.Signature(_app.SystemTypes.SystemInt32Type)));
        var seen = new FieldDefinition("Seen", attributes, new FieldSignature(harness.Signature(_app.SystemTypes.SystemObjectType)));
        harness.Owner.Fields.Add(calls); harness.Owner.Fields.Add(seen);
        var il = observe.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldsfld, calls); il.Add(CilOpCodes.Ldc_I4_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, calls);
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Stsfld, seen); il.Add(CilOpCodes.Ret);
        var generated = harness.Emit(f.Method); var run = generated.GetMethod("Run")!;
        var count = 0;
        foreach (var element in generic ? new[] { typeof(int), typeof(Guid), typeof(string) } : new[] { typeof(object) })
        {
            var closed = generic ? run.MakeGenericMethod(element) : run;
            foreach (var input in new object?[] { generic ? Array.CreateInstance(element, 2) : new object(), null })
            {
                Assert.That(closed.Invoke(null, [input, new object(), new IntPtr(0x1230)]), Is.EqualTo(Sentinel));
                Assert.That(generated.GetField("Calls")!.GetValue(null), Is.EqualTo(++count));
                Assert.That(generated.GetField("Seen")!.GetValue(null), Is.SameAs(input));
            }
        }
    }

    [TestCase("wrong-method-pointer")] [TestCase("wrong-invoker-pointer")]
    [TestCase("wrong-method-offset")] [TestCase("wrong-invoker-offset")]
    [TestCase("narrow-method-pointer")] [TestCase("ordered-invoker-pointer")]
    [TestCase("legacy-abi")] [TestCase("unknown-abi")] [TestCase("unknown-target")]
    [TestCase("partial-target")] [TestCase("wrong-receiver")] [TestCase("pointer-parameter")]
    [TestCase("missing-argument")] [TestCase("erased-open-argument")]
    [TestCase("native-return-read")] [TestCase("signature-layout")]
    [TestCase("nonvoid-output-unproved")] [TestCase("byref-return")]
    public void IgnoredVoidOutputDoesNotRelaxOtherProofRequirements(string variant)
    {
        var f = Make("typed-object", variant is "partial-target" or "erased-open-argument");
        var otherInfo = new RuntimeMethodInfoAnalysisContext(f.Method, f.Method.DeclaringType!.DeclaringAssembly);
        switch (variant)
        {
            case "wrong-method-pointer": f.MethodLoad.SetOperand(1, new MemoryOperand(otherInfo)); break;
            case "wrong-invoker-pointer": f.InvokerLoad.SetOperand(1, new MemoryOperand(otherInfo, addend: 16)); break;
            case "wrong-method-offset": f.MethodLoad.SetOperand(1, new MemoryOperand(f.Info, addend: 8)); break;
            case "wrong-invoker-offset": f.InvokerLoad.SetOperand(1, new MemoryOperand(f.Info, addend: 8)); break;
            case "narrow-method-pointer": f.MethodLoad.MemoryAccessSize = 4; f.MethodLoad.NativeMemoryAccess = new(4, 32, false, false, false); break;
            case "ordered-invoker-pointer": f.InvokerLoad.NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "legacy-abi": Attach(1); break;
            case "unknown-abi": Attach(0); break;
            case "unknown-target": f.InfoMove.SetOperand(1, new Immediate(123)); break;
            case "partial-target":
                var partial = new RuntimeMethodInfoAnalysisContext(new ConcreteGenericMethodAnalysisContext(f.Callee, [], []), f.Method.DeclaringType.DeclaringAssembly);
                f.Info.Type = partial; f.InfoMove.SetOperand(1, partial); break;
            case "wrong-receiver": f.Callee.OverrideAttributes = MethodAttributes.Public; break;
            case "pointer-parameter": f.Callee.Parameters[0].ParameterType = new PointerTypeAnalysisContext(_app.SystemTypes.SystemInt32Type); break;
            case "missing-argument":
                f.Callee.Parameters.Add(new InjectedParameterAnalysisContext("missing", _app.SystemTypes.SystemObjectType, ParameterAttributes.None, 1, f.Callee)); break;
            case "erased-open-argument": f.Method.Parameters[0].ParameterType = _app.SystemTypes.SystemObjectType; break;
            case "native-return-read": f.Code[^1].SetOperand(0, f.Call.Destination!); break;
            case "signature-layout": f.Call.CallArgumentLayout = CallArgumentLayout.Signature; break;
            case "nonvoid-output-unproved": f.Callee.ReturnType = _app.SystemTypes.SystemStringType; break;
            case "byref-return": f.Callee.ReturnType = new ByRefTypeAnalysisContext(_app.SystemTypes.SystemInt32Type); break;
        }
        f.Method.ControlFlowGraph = new(f.Code);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.False);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.IndirectCall));
        Assert.That(f.Method.ControlFlowGraph.Instructions.Count(i => i.OpCode == OpCode.WriteLocal), Is.EqualTo(1));
    }
}
