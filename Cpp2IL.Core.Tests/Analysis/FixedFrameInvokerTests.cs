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
public class FixedFrameInvokerTests
{
    private ApplicationAnalysisContext _app = null!;
    [SetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable Local(string name, TypeAnalysisContext? type = null)
        => new(name, new Register(null, name), type);
    private static LocalVariable Slot(string name, int version, TypeAnalysisContext? type = null)
        => new(name, new Register(null, name, version), type);
    private static Instruction MemoryMove(IOperand destination, IOperand source, int width, bool floating = false)
        => new(-1, OpCode.Move, destination, source)
        { MemoryAccessSize = width, NativeMemoryAccess = new(width, width <= 4 ? 32 : 64, false, floating, false) };

    private sealed record Case(InjectedMethodAnalysisContext Method, InjectedMethodAnalysisContext Callee,
        List<Instruction> Code, Instruction Call, Instruction Read, Instruction ArgsStore, Instruction InfoMove,
        LocalVariable Input, LocalVariable Args, LocalVariable Frame, LocalVariable Info, LocalVariable Result);

    private Case Make(string kind = "reference")
    {
        RuntimeLayoutContract.Attach(_app, new Dictionary<string, int>
            { ["MethodInfo.methodPointer"] = 0, ["MethodInfo.invoker_method"] = 16 },
            nativeAbis: new Dictionary<string, int> { ["InvokerMethod.signature"] = 2 });
        var type = kind switch
        {
            "integer" => _app.SystemTypes.SystemInt32Type,
            "float" => _app.SystemTypes.SystemSingleType,
            _ => _app.SystemTypes.SystemStringType
        };
        var width = kind == "reference" ? 8 : 4;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "FixedInvoker" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var target = owner.InjectMethodContext("Identity", type, MethodAttributes.Public | MethodAttributes.Static, type);
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static, type);
        var input = Local(method.Parameters[0].ParameterName, type); input.ParameterIndex = 0;
        var inputFrame = Slot("stack_-10", 1, type);
        var args = Slot("stack_-20", 2);
        var frame = Slot("stack_-40", 3);
        var result = Local("loadedResult", type);
        var info = Local("info", new RuntimeMethodInfoAnalysisContext(target, owner.DeclaringAssembly));
        var fn = Local("fn"); var invoker = Local("invoker"); var nativeReturn = Local("nativeReturn");
        var argument = MemoryMove(args, kind == "reference" ? input : new AddressOf(inputFrame), 8);
        var infoMove = new Instruction(-1, OpCode.Move, info, info.Type!);
        List<Instruction> code = [];
        if (kind != "reference") code.Add(MemoryMove(inputFrame, input, width, kind == "float"));
        code.Add(argument); code.Add(infoMove);
        code.Add(MemoryMove(fn, new MemoryOperand(info), 8));
        code.Add(MemoryMove(invoker, new MemoryOperand(info, addend: 16), 8));
        var call = new Instruction(-1, OpCode.IndirectCall, invoker, nativeReturn, fn, info,
            new Immediate(0), new AddressOf(args), new AddressOf(frame))
        { CallArgumentLayout = CallArgumentLayout.NativeRegisters, NativeStackPointerOffset = -0x80, Address = 0x1000 };
        var read = MemoryMove(result, frame, width, kind == "float"); read.Address = 0x1004;
        code.Add(call); code.Add(read); code.Add(new(-1, OpCode.Return, result));
        method.Locals = [input, inputFrame, args, frame, result, info, fn, invoker, nativeReturn];
        method.ParameterLocals = [input]; method.AnalysisWarnings = []; method.ControlFlowGraph = new(code);
        return new(method, target, code, call, read, argument, infoMove, input, args, frame, info, result);
    }

    private static void Rebuild(Case f) => f.Method.ControlFlowGraph = new(f.Code);
    private static void Simplify(Case f)
    {
        SsaSimplifier.Run(f.Method);
        Simplifier.Simplify(f.Method);
    }
    private static void Identity(AggregateExecutionHarness harness, MethodAnalysisContext method)
    {
        var target = harness.Method(method); target.CilMethodBody = new CilMethodBody();
        target.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        target.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
    }

    [TestCase(false)] [TestCase(true)]
    public void ReferenceOutputExecutesWithNullAndPreservesIdentity(bool crossBlock)
    {
        var f = Make();
        if (crossBlock) f.Code.Insert(f.Code.IndexOf(f.Read), new(-1, OpCode.Jump, f.Read));
        Rebuild(f);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.False);
        Simplify(f);
        var harness = new AggregateExecutionHarness(_app); Identity(harness, f.Callee);
        var run = harness.Emit(f.Method).GetMethod("Run")!;
        foreach (var input in new object?[] { null, new string('a', 3), new string('b', 2), "" })
            Assert.That(run.Invoke(null, [input]), Is.SameAs(input));
    }

    [TestCase("integer")] [TestCase("float")]
    public void CompleteScalarOutputRetainsItsActualValue(string kind)
    {
        var f = Make(kind);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        Simplify(f);
        var harness = new AggregateExecutionHarness(_app); Identity(harness, f.Callee);
        var run = harness.Emit(f.Method).GetMethod("Run")!;
        object[] inputs = kind == "integer" ? [0, -1, int.MinValue, int.MaxValue] : [0f, -1.5f, float.Epsilon, float.PositiveInfinity];
        foreach (var input in inputs) Assert.That(run.Invoke(null, [input]), Is.EqualTo(input));
    }

    [TestCase("array")] [TestCase("wrapper")]
    public void OpenGenericReferenceReturnStillHasOnePointerStorage(string shape)
    {
        var f = Make();
        var t = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, f.Method);
        var u = new GenericParameterTypeAnalysisContext("U", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, f.Callee);
        f.Method.GenericParameters.Add(t); f.Callee.GenericParameters.Add(u); f.Callee.Parameters.Clear();
        var wrapper = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Wrapper`1",
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        wrapper.GenericParameters.Add(new GenericParameterTypeAnalysisContext("V", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR,
            GenericParameterAttributes.None, wrapper));
        TypeAnalysisContext Result(TypeAnalysisContext argument) => shape == "array"
            ? new SzArrayTypeAnalysisContext(argument) : new GenericInstanceTypeAnalysisContext(wrapper, [argument]);
        f.Method.ReturnType = Result(t); f.Callee.ReturnType = Result(u); f.Result.Type = f.Method.ReturnType;
        var target = new ConcreteGenericMethodAnalysisContext(f.Callee, [], [t]);
        var info = new RuntimeMethodInfoAnalysisContext(target, f.Method.DeclaringType!.DeclaringAssembly);
        f.Info.Type = info; f.InfoMove.SetOperand(1, info); f.Call.SetOperand(5, new Immediate(0));
        Rebuild(f);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.Nop));
        var managedCall = f.Method.ControlFlowGraph!.Instructions.Single(i => i.OpCode == OpCode.Call);
        Assert.That(managedCall.Operands[0], Is.SameAs(target));
        Assert.That(((LocalVariable)managedCall.Operands[1]).Type!.FullName, Is.EqualTo(f.Method.ReturnType.FullName));
    }

    [Test]
    public void SameFrameOffsetUsedByTwoCallsPreservesBothSnapshotsAndCallOrder()
    {
        var f = Make(); var type = _app.SystemTypes.SystemStringType;
        var secondTarget = ((InjectedTypeAnalysisContext)f.Method.DeclaringType!).InjectMethodContext("Second", type,
            MethodAttributes.Public | MethodAttributes.Static, type);
        f.Method.Parameters.Add(new InjectedParameterAnalysisContext("secondInput", type, ParameterAttributes.None, 1, f.Method));
        var secondInput = Local("secondInput", type); secondInput.ParameterIndex = 1;
        f.Method.ParameterLocals.Add(secondInput);
        var args = Slot("stack_-20", 20); var frame = Slot("stack_-40", 21);
        var info = Local("secondInfo", new RuntimeMethodInfoAnalysisContext(secondTarget, f.Method.DeclaringType.DeclaringAssembly));
        var fn = Local("secondFn"); var invoker = Local("secondInvoker"); var secondResult = Local("secondResult", type);
        var nativeReturn = Local("secondNativeReturn");
        var secondCall = new Instruction(-1, OpCode.IndirectCall, invoker, nativeReturn, fn, info,
            new Immediate(0), new AddressOf(args), new AddressOf(frame))
        { CallArgumentLayout = CallArgumentLayout.NativeRegisters, NativeStackPointerOffset = -0x80, Address = 0x2000 };
        var secondRead = MemoryMove(secondResult, frame, 8); secondRead.Address = 0x2004;
        f.Code.InsertRange(f.Code.Count - 1, [MemoryMove(args, secondInput, 8), new(-1, OpCode.Move, info, info.Type!),
            MemoryMove(fn, new MemoryOperand(info), 8), MemoryMove(invoker, new MemoryOperand(info, addend: 16), 8), secondCall, secondRead]);
        f.Method.Locals.AddRange([secondInput, args, frame, info, fn, invoker, secondResult, nativeReturn]);
        Rebuild(f);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(secondCall.OpCode, Is.EqualTo(OpCode.Nop));
        var managedCalls = f.Method.ControlFlowGraph!.Instructions.Where(i => i.OpCode == OpCode.Call).ToArray();
        Assert.That(managedCalls, Has.Length.EqualTo(2));
        Assert.That(managedCalls[0].Operands[1], Is.Not.SameAs(managedCalls[1].Operands[1]));
        Simplify(f);
        var harness = new AggregateExecutionHarness(_app);
        var firstDefinition = harness.Method(f.Callee); var secondDefinition = harness.Method(secondTarget);
        var order = new FieldDefinition("Order", AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public
            | AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Static, new FieldSignature(harness.Signature(_app.SystemTypes.SystemInt32Type)));
        harness.Owner.Fields.Add(order);
        void Body(MethodDefinition method, int digit)
        {
            method.CilMethodBody = new CilMethodBody(); var il = method.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldsfld, order); il.Add(CilOpCodes.Ldc_I4, 10); il.Add(CilOpCodes.Mul);
            il.Add(CilOpCodes.Ldc_I4, digit); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stsfld, order);
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ret);
        }
        Body(firstDefinition, 1); Body(secondDefinition, 2);
        var generated = harness.Emit(f.Method); var run = generated.GetMethod("Run")!;
        var first = new string('a', 5); var second = new string('b', 7);
        Assert.That(run.Invoke(null, [first, second]), Is.SameAs(first));
        Assert.That(generated.GetField("Order")!.GetValue(null), Is.EqualTo(12));
    }

    [Test]
    public void NativeCapturesKeepTheirOriginalVoidProducer()
    {
        var f = Make();
        var captures = Enumerable.Range(0, 4).Select(lane => new Instruction(-1, OpCode.ReadCallResult, Local("V" + lane), f.Call, new Immediate(lane))).ToArray();
        f.Code.InsertRange(f.Code.IndexOf(f.Read), captures); Rebuild(f);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        foreach (var capture in captures) Assert.That(capture.Operands[1], Is.SameAs(f.Call));
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(CallResultRecovery.Run(f.Method), Is.False);
    }

    [TestCase("partial-read")] [TestCase("wide-read")] [TestCase("input-output-overlap")]
    [TestCase("output-escape-memory")] [TestCase("output-escape-call")] [TestCase("partial-overwrite")]
    [TestCase("unknown-call-before-read")] [TestCase("unknown-call-after-good-read")]
    [TestCase("ordered-read")] [TestCase("narrow-output-pointer")]
    [TestCase("floating-reference-read")] [TestCase("signed-reference-read")]
    public void MissingOutputProofLeavesEveryNativeOperationUnchanged(string variant)
    {
        var f = Make();
        switch (variant)
        {
            case "partial-read": f.Read.MemoryAccessSize = 4; f.Read.NativeMemoryAccess = new(4, 32, false, false, false); break;
            case "wide-read": f.Read.MemoryAccessSize = 16; f.Read.NativeMemoryAccess = new(16, 128, false, false, false); break;
            case "input-output-overlap": f.Call.SetOperand(6, new AddressOf(f.Args)); f.Read.SetOperand(1, f.Args); break;
            case "output-escape-memory":
                // Escape before fresh argument/metadata setup so the output proof,
                // rather than a stale call-argument fact, has to reject this case.
                f.Code.Insert(0, MemoryMove(new MemoryOperand(Local("global")), new AddressOf(f.Frame), 8)); break;
            case "output-escape-call":
                f.Code.Insert(0, new(-1, OpCode.CallVoid, new Immediate(123), new AddressOf(f.Frame))); break;
            case "partial-overwrite":
                f.Code.Insert(f.Code.IndexOf(f.Read), MemoryMove(Slot("stack_-3E", 99), new Immediate(0), 2)); break;
            case "unknown-call-before-read":
                f.Code.Insert(f.Code.IndexOf(f.Read), new(-1, OpCode.CallVoid, new Immediate(123))); break;
            case "unknown-call-after-good-read":
                f.Code.InsertRange(f.Code.Count - 1, [new(-1, OpCode.CallVoid, new Immediate(123)),
                    MemoryMove(Local("laterResult", f.Result.Type), Slot("stack_-40", 99), 8)]); break;
            case "ordered-read": f.Read.NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "narrow-output-pointer":
                var pointer = Local("outPointer");
                f.Code.Insert(f.Code.IndexOf(f.Call), new(-1, OpCode.Move, pointer, new AddressOf(f.Frame)) { IntegerMoveWidth = 32 });
                f.Call.SetOperand(6, pointer); break;
            case "floating-reference-read": f.Read.NativeMemoryAccess = new(8, 64, false, true, false); break;
            case "signed-reference-read": f.Read.NativeMemoryAccess = new(8, 64, true, false, false); break;
        }
        Rebuild(f);
        var oldOperands = f.Call.Operands.ToArray(); var oldRead = f.Read.Operands.ToArray();
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.False);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.IndirectCall));
        Assert.That(f.Call.Operands, Is.EqualTo(oldOperands));
        Assert.That(f.Read.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(f.Read.Operands, Is.EqualTo(oldRead));
    }

    [TestCase(false)] [TestCase(true)]
    public void AReadAtAJoinCannotUseAProducerMissingOnAnotherPath(bool alternateStore)
    {
        var f = Make(); var condition = Local("condition", _app.SystemTypes.SystemBooleanType);
        f.Method.Parameters.Add(new InjectedParameterAnalysisContext("condition", condition.Type!, ParameterAttributes.None, 1, f.Method));
        condition.ParameterIndex = 1; f.Method.ParameterLocals.Add(condition); f.Method.Locals.Add(condition);
        var other = alternateStore ? MemoryMove(Slot("stack_-40", 70), new Immediate(0), 8) : new Instruction(-1, OpCode.Nop);
        f.Code.InsertRange(f.Code.IndexOf(f.Call), [new(-1, OpCode.ConditionalJump, other, condition)]);
        f.Code.InsertRange(f.Code.IndexOf(f.Read), [new(-1, OpCode.Jump, f.Read), other, new(-1, OpCode.Jump, f.Read)]);
        Rebuild(f);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.False);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.IndirectCall));
    }

    [Test]
    public void UnconstrainedGenericReturnCannotAcquireAnEightByteExtentFromItsRead()
    {
        var f = Make();
        var t = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, f.Method);
        var u = new GenericParameterTypeAnalysisContext("U", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, f.Callee);
        f.Method.GenericParameters.Add(t); f.Callee.GenericParameters.Add(u); f.Callee.Parameters.Clear();
        f.Method.ReturnType = t; f.Callee.ReturnType = u; f.Result.Type = t;
        var info = new RuntimeMethodInfoAnalysisContext(new ConcreteGenericMethodAnalysisContext(f.Callee, [], [t]), f.Method.DeclaringType!.DeclaringAssembly);
        f.Info.Type = info; f.InfoMove.SetOperand(1, info); f.Call.SetOperand(5, new Immediate(0)); Rebuild(f);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.False);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.IndirectCall));
    }

    [Test]
    public void FloatingResultNeedsAFloatingNativeLoad()
    {
        var f = Make("float"); f.Read.NativeMemoryAccess = new(4, 32, false, false, false); Rebuild(f);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.False);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.IndirectCall));
    }

    [Test]
    public void EarlierTypedLifetimeOfTheSameOffsetIsNotRetypedOrReplaced()
    {
        var f = Make(); var old = Slot("stack_-40", 1, _app.SystemTypes.SystemInt32Type);
        var snapshot = Local("oldSnapshot", old.Type); var store = MemoryMove(old, new Immediate(73), 4);
        var read = MemoryMove(snapshot, old, 4); f.Code.InsertRange(0, [store, read]);
        f.Method.Locals.AddRange([old, snapshot]); Rebuild(f);
        Assert.That(RuntimeInvokerRecovery.Run(f.Method), Is.True);
        Assert.That(old.Type, Is.SameAs(_app.SystemTypes.SystemInt32Type));
        Assert.That(read.Operands[1], Is.SameAs(old));
        Assert.That(read.MemoryAccessSize, Is.EqualTo(4));
        Assert.That(store.Operands[0], Is.SameAs(old));
    }
}
