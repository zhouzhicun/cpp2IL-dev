using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Utils.AsmResolver;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

[NonParallelizable]
public class RuntimeInvokerTests
{
    private ApplicationAnalysisContext _app = null!;
    [SetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private sealed record Case(InjectedMethodAnalysisContext Method, InjectedMethodAnalysisContext Callee, List<Instruction> Code,
        Instruction Call, Instruction Copy, LocalVariable Buffer, LocalVariable Storage, LocalVariable ArgFrame, LocalVariable Info,
        Instruction PointerLoad, Instruction InvokerLoad);

    private Case Make(bool dynamic = true, bool reference = false)
    {
        RuntimeLayoutContract.Attach(_app, new Dictionary<string, int> { ["MethodInfo.methodPointer"] = 0, ["MethodInfo.invoker_method"] = 16 },
            nativeAbis: new Dictionary<string, int> { ["InvokerMethod.signature"] = 2 });
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Invoker" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var type = reference ? _app.SystemTypes.SystemStringType : _app.SystemTypes.SystemInt32Type;
        var target = owner.InjectMethodContext("Identity", type, MethodAttributes.Public | MethodAttributes.Static, type);
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static, type);
        var input = Local(method.Parameters[0].ParameterName, type); input.ParameterIndex = 0;
        var storage = Local("storage", type); var buffer = Local("buffer", _app.SystemTypes.SystemIntPtrType);
        var frame = Local("stack_-40"); var arg = Local("stack_-10", type);
        var args = Local("stack_-20");
        var info = Local("info", new RuntimeMethodInfoAnalysisContext(target, owner.DeclaringAssembly));
        var fn = Local("fn"); var invoker = Local("invoker");
        var size = Local("size", _app.SystemTypes.SystemUInt32Type);
        var sum = Local("sum", _app.SystemTypes.SystemUInt64Type); var aligned = Local("aligned", _app.SystemTypes.SystemUInt64Type);
        List<Instruction> code = [new(0, OpCode.Move, size, new RuntimeTypeSize(type)),
            new(1, OpCode.Add, sum, size, new Immediate(15)) { IntegerArithmeticWidth = 64 },
            new(2, OpCode.And, aligned, sum, new Immediate(0x1FFFFFFF0)) { IntegerArithmeticWidth = 64 },
            new(3, OpCode.Subtract, buffer, new AddressOf(frame), aligned) { IntegerArithmeticWidth = 64 },
            new(4, OpCode.Move, arg, input) { MemoryAccessSize = reference ? 8 : 4, NativeMemoryAccess = new(reference ? 8 : 4, reference ? 64 : 32, false, false, false) },
            new(5, OpCode.Move, args, reference ? input : new AddressOf(arg)) { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) },
            new(6, OpCode.Move, info, info.Type!)];
        var pointerLoad = new Instruction(7, OpCode.Move, fn, new MemoryOperand(info)) { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
        var invokerLoad = new Instruction(8, OpCode.Move, invoker, new MemoryOperand(info, addend: 16)) { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
        code.Add(pointerLoad); code.Add(invokerLoad);
        var call = new Instruction(9, OpCode.IndirectCall, invoker, Local("nativeReturn"), fn, info, new Immediate(0), new AddressOf(args), dynamic ? buffer : new AddressOf(storage))
            { CallArgumentLayout = CallArgumentLayout.NativeRegisters, Address = 0x1000 };
        var copy = new Instruction(10, OpCode.Call, new Immediate(1), Local("copyReturn"), new AddressOf(storage), buffer, size)
            { NativePrototype = NativeCallPrototype.Find("memcpy"), Address = 0x1004 };
        code.Add(call); if (dynamic) code.Add(copy); code.Add(new(11, OpCode.Return, storage));
        method.Locals = [input, storage, buffer, frame, arg, args, info, fn, invoker, size, sum, aligned]; method.ParameterLocals = [input]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new(code);
        return new(method, target, code, call, copy, buffer, storage, arg, info, pointerLoad, invokerLoad);
    }

    [Test]
    public void ActualManagedCallPreservesValueAndReferenceArguments([Values] bool dynamic, [Values] bool reference, [Values] bool crossBlock,
        [Values] bool resolvedNativeLoad)
    {
        var f = Make(dynamic, reference);
        if (resolvedNativeLoad)
        {
            f.Code[6].MemoryAccessSize = 8;
            f.Code[6].NativeMemoryAccess = new(8, 64, false, false, false);
        }
        if (crossBlock) { f.Code.Insert(f.Code.IndexOf(f.Call), new(90, OpCode.Jump, f.Call)); f.Method.ControlFlowGraph = new(f.Code); }
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.False);
        if (dynamic) Assert.That(f.Copy.OpCode, Is.EqualTo(OpCode.WriteLocal));
        SsaSimplifier.Run(f.Method);
        Simplifier.Simplify(f.Method);
        var harness = new AggregateExecutionHarness(_app);
        var identity = harness.Method(f.Callee); identity.CilMethodBody = new CilMethodBody();
        identity.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); identity.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Method).GetMethod("Run")!;
        foreach (var value in reference ? new object[] { "first", "second", "" } : new object[] { 0, -1, int.MaxValue, int.MinValue })
            Assert.That(run.Invoke(null, [value]), Is.EqualTo(value), string.Join("\n", f.Method.ControlFlowGraph!.Instructions)
                + "\nCIL:\n" + string.Join("\n", f.Method.GetExtraData<AsmResolver.DotNet.MethodDefinition>("AsmResolverMethod")!.CilMethodBody!.Instructions));
    }

    [Test]
    public void ArgumentUsesWriteAtCallInsteadOfAddressTakingTime()
    {
        var f = Make();
        f.Code.Insert(f.Code.IndexOf(f.Call), new(90, OpCode.Move, f.ArgFrame, new Immediate(73))
            { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) });
        f.Method.ControlFlowGraph = new(f.Code);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        var call = f.Method.ControlFlowGraph.Instructions.Single(i => i.OpCode == OpCode.Call);
        Assert.That(call.Operands[2], Is.TypeOf<Immediate>());
        Assert.That(((Immediate)call.Operands[2]).Value, Is.EqualTo(73));
    }

    [Test]
    public void BufferedAbiDoesNotRequireModernVirtualPointerField()
    {
        var f = Make();
        RuntimeLayoutContract.Attach(_app, new Dictionary<string, int> { ["MethodInfo.methodPointer"] = 0, ["MethodInfo.invoker_method"] = 8 },
            nativeAbis: new Dictionary<string, int> { ["InvokerMethod.signature"] = 2 });
        f.InvokerLoad.SetOperand(1, new MemoryOperand(f.Info, addend: 8));
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
    }

    [Test]
    public void ByRefArgumentRemainsAnAddressAndExposesTheCalleesWrite()
    {
        var f = Make(false); var type = _app.SystemTypes.SystemInt32Type;
        f.Callee.Parameters[0].ParameterType = new ByRefTypeAnalysisContext(type);
        var argument = Local("managedArgument", type); f.Method.Locals.Add(argument);
        f.Code[5].SetOperand(1, new AddressOf(argument));
        f.Code.Insert(0, new(90, OpCode.WriteLocal, argument, new Immediate(7)));
        f.Method.ControlFlowGraph = new(f.Code);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        SsaSimplifier.Run(f.Method); Simplifier.Simplify(f.Method);
        var harness = new AggregateExecutionHarness(_app); var update = harness.Method(f.Callee);
        update.CilMethodBody = new CilMethodBody();
        update.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); update.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4, 42);
        update.CilMethodBody.Instructions.Add(CilOpCodes.Stind_I4); update.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        update.CilMethodBody.Instructions.Add(CilOpCodes.Ldind_I4); update.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Method).GetMethod("Run")!;
        Assert.That(run.Invoke(null, [73]), Is.EqualTo(42));
    }

    [Test]
    public void TwoArgumentSlotsRetainTheirOrderAndIndependentValues()
    {
        var f = Make(); var type = _app.SystemTypes.SystemInt32Type;
        f.Callee.Parameters.Add(new InjectedParameterAnalysisContext("second", type, ParameterAttributes.None, 1, f.Callee));
        var second = Local("stack_-C", type); var secondPointer = Local("stack_-18");
        f.Code.InsertRange(f.Code.IndexOf(f.Call), [
            new(91, OpCode.Move, second, new Immediate(11)) { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) },
            new(92, OpCode.Move, secondPointer, new AddressOf(second)) { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) }]);
        f.Method.Locals.AddRange([second, secondPointer]); f.Method.ControlFlowGraph = new(f.Code);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        SsaSimplifier.Run(f.Method); Simplifier.Simplify(f.Method);
        var harness = new AggregateExecutionHarness(_app);
        var subtract = harness.Method(f.Callee); subtract.CilMethodBody = new CilMethodBody();
        subtract.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); subtract.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
        subtract.CilMethodBody.Instructions.Add(CilOpCodes.Sub); subtract.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Method).GetMethod("Run")!;
        Assert.That(run.Invoke(null, [73]), Is.EqualTo(62));
    }

    [Test]
    public void BufferedGenericResultExecutesForValueAndReferenceInstantiations()
    {
        var f = Make();
        var t = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, f.Method);
        var u = new GenericParameterTypeAnalysisContext("U", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, f.Callee);
        f.Method.GenericParameters.Add(t); f.Callee.GenericParameters.Add(u);
        f.Method.ReturnType = t; f.Callee.ReturnType = u; f.Storage.Type = t;
        f.Code[0].SetOperand(1, new RuntimeTypeSize(t));
        var target = new ConcreteGenericMethodAnalysisContext(f.Callee, [], [t]);
        var info = new RuntimeMethodInfoAnalysisContext(target, f.Method.DeclaringType!.DeclaringAssembly);
        f.Info.Type = info; f.Code[6].SetOperand(1, info);
        f.Method.ControlFlowGraph = new(f.Code);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        SsaSimplifier.Run(f.Method); Simplifier.Simplify(f.Method);
        var harness = new AggregateExecutionHarness(_app);
        f.Callee.DeclaringType!.PutExtraData("AsmResolverType", harness.Owner);
        f.Callee.Parameters[0].ParameterType = harness.Map(f.Callee.Parameters[0].ParameterType);
        var factory = harness.Method(f.Callee);
        factory.CilMethodBody = new CilMethodBody();
        var result = new CilLocalVariable(harness.Signature(u)); factory.CilMethodBody.LocalVariables.Add(result);
        factory.CilMethodBody.Instructions.Add(CilOpCodes.Ldloca, result);
        factory.CilMethodBody.Instructions.Add(CilOpCodes.Initobj, u.ToTypeSignature().ToTypeDefOrRef());
        factory.CilMethodBody.Instructions.Add(CilOpCodes.Ldloc, result); factory.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Method).GetMethod("Run")!;
        foreach (var type in new[] { typeof(int), typeof(Guid), typeof(string), typeof((long, long, long)) })
            Assert.That(run.MakeGenericMethod(type).Invoke(null, [7]), Is.EqualTo(type.IsValueType ? Activator.CreateInstance(type) : null));
    }

    [TestCase("legacy-abi")] [TestCase("wrong-method")] [TestCase("wrong-offset")] [TestCase("narrow-pointer")]
    [TestCase("ordered-pointer")] [TestCase("native-return-used")] [TestCase("unknown-between")]
    [TestCase("escaped-buffer")] [TestCase("overlap-frame")] [TestCase("wrong-size")]
    [TestCase("truncated-alignment")] [TestCase("checked-copy")] [TestCase("overwritten-argument")]
    [TestCase("overwritten-metadata")] [TestCase("metadata-type-conflict")]
    [TestCase("copy-reentered-without-producer")]
    [TestCase("truncated-methodinfo")]
    [TestCase("resolved-info-narrow")] [TestCase("resolved-info-ordered")]
    [TestCase("resolved-info-conflict")] [TestCase("resolved-info-floating")]
    public void MissingProofLeavesNativeInstructionsUnmodified(string variant)
    {
        var f = Make();
        switch (variant)
        {
            case "legacy-abi": RuntimeLayoutContract.Attach(_app, new Dictionary<string, int> { ["MethodInfo.methodPointer"] = 0, ["MethodInfo.invoker_method"] = 16 }, nativeAbis: new Dictionary<string, int> { ["InvokerMethod.signature"] = 1 }); break;
            case "wrong-method": f.Call.SetOperand(3, new RuntimeMethodInfoAnalysisContext(f.Method, f.Method.DeclaringType!.DeclaringAssembly)); break;
            case "wrong-offset": f.InvokerLoad.SetOperand(1, new MemoryOperand(f.Info, addend: 8)); break;
            case "narrow-pointer": f.InvokerLoad.MemoryAccessSize = 4; f.InvokerLoad.NativeMemoryAccess = new(4, 32, false, false, false); break;
            case "ordered-pointer": f.InvokerLoad.NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "native-return-used": f.Code[^1].SetOperand(0, f.Call.Operands[1]); break;
            case "unknown-between": f.Code.Insert(f.Code.IndexOf(f.Copy), new(90, OpCode.CallVoid, new Immediate(123))); break;
            case "escaped-buffer": f.Code.Insert(f.Code.IndexOf(f.Call), new(90, OpCode.Move, new MemoryOperand(Local("global")), f.Buffer)); break;
            case "overlap-frame": f.Code.Insert(0, new(90, OpCode.Move, Local("stack_-50"), new Immediate(0))); break;
            case "wrong-size": f.Copy.SetOperand(4, new RuntimeTypeSize(_app.SystemTypes.SystemInt64Type)); break;
            case "truncated-alignment": f.Code[2].SetOperand(2, new Immediate(0xFFFFFFF0)); break;
            case "checked-copy": f.Copy.NativePrototype = NativeCallPrototype.Find("__memcpy_chk"); break;
            case "overwritten-argument": f.Code.Insert(f.Code.IndexOf(f.Call), new(90, OpCode.Move, Local("stack_-F"), new Immediate(0)) { MemoryAccessSize = 1 }); break;
            case "overwritten-metadata": f.Code.Insert(f.Code.IndexOf(f.Call), new(90, OpCode.Move, new MemoryOperand(f.Info), new Immediate(0)) { MemoryAccessSize = 8 }); break;
            case "metadata-type-conflict": f.Code[6].SetOperand(1, new Immediate(123)); break;
            case "truncated-methodinfo": f.Code[6].IntegerMoveWidth = 32; break;
            case "resolved-info-narrow":
                f.Code[6].MemoryAccessSize = 4; f.Code[6].NativeMemoryAccess = new(4, 32, false, false, false); break;
            case "resolved-info-ordered":
                f.Code[6].MemoryAccessSize = 8; f.Code[6].NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "resolved-info-floating":
                f.Code[6].MemoryAccessSize = 8; f.Code[6].NativeMemoryAccess = new(8, 64, false, true, false); break;
            case "resolved-info-conflict":
                // The source handle disagrees with the stale propagated type and call's MethodInfo.
                f.Code[6].MemoryAccessSize = 8; f.Code[6].NativeMemoryAccess = new(8, 64, false, false, false);
                f.Code[6].SetOperand(1, new RuntimeMethodInfoAnalysisContext(f.Method, f.Method.DeclaringType!.DeclaringAssembly));
                f.Call.SetOperand(3, f.Info.Type!); break;
            case "copy-reentered-without-producer":
                f.Code.InsertRange(f.Code.IndexOf(f.Copy) + 1, [
                    new(93, OpCode.Move, new MemoryOperand(Local("otherAddress")), new Immediate(0)),
                    new(94, OpCode.ConditionalJump, f.Copy, Local("repeat"))]); break;
        }
        f.Method.ControlFlowGraph = new(f.Code);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.False);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.IndirectCall));
        Assert.That(f.Copy.OpCode, Is.EqualTo(OpCode.Call));
    }

    [Test]
    public void NativeResultCapturesAreNeverRetargetedToManagedCall()
    {
        var f = Make(false);
        var read = new Instruction(90, OpCode.ReadCallResult, Local("lane"), f.Call, new Immediate(0));
        f.Code.Insert(f.Code.IndexOf(f.Call) + 1, read); f.Method.ControlFlowGraph = new(f.Code);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        Assert.That(read.Operands[1], Is.SameAs(f.Call));
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(CallResultRecovery.Run(f.Method), Is.False);
    }
}
