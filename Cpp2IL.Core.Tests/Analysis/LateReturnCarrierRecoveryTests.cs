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

namespace Cpp2IL.Core.Tests.Analysis;

public static class ReturnCarrierObserver
{
    public static int Calls;
    public static Exception? Failure;
    public static object? Produce(object? value) { Calls++; if (Failure != null) throw Failure; return value; }
}

public class LateReturnCarrierRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext type) => new(name, new Register(null, name), type);
    private sealed record Fixture(MethodAnalysisContext Method, MethodAnalysisContext Callee, LocalVariable Carrier,
        LocalVariable Source, LocalVariable Parameter, Instruction Call, Instruction Copy, Instruction Return, List<Instruction> Body);
    private Fixture Build(bool deadInput = false)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "LateReturn", "Owner" + Guid.NewGuid().ToString("N"),
            t.SystemObjectType, TypeAttributes.Public);
        var callee = owner.InjectMethodContext("Produce", t.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static, t.SystemObjectType);
        var method = owner.InjectMethodContext("Run", t.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static, t.SystemObjectType);
        var parameter = L("value", t.SystemObjectType); parameter.ParameterIndex = 0;
        var source = L("callResult", t.SystemObjectType);
        var carrier = L("returnCarrier", new ByRefTypeAnalysisContext(t.SystemInt32Type));
        var call = new Instruction(-1, OpCode.Call, callee, source, parameter) { CallArgumentLayout = CallArgumentLayout.Signature };
        var copy = new Instruction(-1, OpCode.Move, carrier, source);
        var ret = new Instruction(-1, OpCode.Return, carrier);
        List<Instruction> body = [call, copy, ret];
        if (deadInput)
        {
            var dead = new Instruction(-1, OpCode.Move, carrier, new AddressOf(L("oldValue", t.SystemInt32Type)));
            body = [new(-1, OpCode.ConditionalJump, dead, new Immediate(0)), call, copy, new(-1, OpCode.Jump, ret), dead, ret];
        }
        var fixture = new Fixture(method, callee, carrier, source, parameter, call, copy, ret, body);
        Refresh(fixture); return fixture;
    }
    private static void Refresh(Fixture f)
    {
        for (var i = 0; i < f.Body.Count; i++) f.Body[i].Index = i;
        f.Method.ControlFlowGraph = new(f.Body);
        f.Method.ParameterLocals = [f.Parameter];
        f.Method.Locals = f.Body.SelectMany(i => i.Operands).OfType<LocalVariable>().Append(f.Carrier).Append(f.Source).Distinct().ToList();
    }

    [TestCase(false)] [TestCase(true)]
    public void PrunedReturnInputKeepsCallIdentityNullAndExceptionBehavior(bool rawCopy)
    {
        var f = Build(deadInput: true); var old = f.Carrier.Type;
        if (rawCopy) { f.Copy.IntegerMoveWidth = 64; f.Copy.Address = 0x1234; }
        Assert.That(LateReturnCarrierRecovery.Run(f.Method), Is.False);
        Assert.That(f.Carrier.Type, Is.SameAs(old));
        ConstantBranchFolder.RunPostSsa(f.Method);
        var instructions = f.Method.ControlFlowGraph!.Instructions.ToArray();
        Assert.That(LateReturnCarrierRecovery.Run(f.Method), Is.True);
        Assert.That(f.Method.ControlFlowGraph.Instructions, Is.EqualTo(instructions));
        Assert.That(f.Carrier.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(LateReturnCarrierRecovery.Run(f.Method), Is.False);

        var harness = new AggregateExecutionHarness(_app);
        var callee = harness.Method(f.Callee); callee.CilMethodBody = new CilMethodBody();
        callee.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        callee.CilMethodBody.Instructions.Add(CilOpCodes.Call, callee.DeclaringModule!.DefaultImporter.ImportMethod(
            typeof(ReturnCarrierObserver).GetMethod(nameof(ReturnCarrierObserver.Produce))!));
        callee.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Method).GetMethod("Run")!;
        foreach (var value in new object?[] { null, new object(), "identity" })
        {
            ReturnCarrierObserver.Calls = 0; ReturnCarrierObserver.Failure = null;
            Assert.That(run.Invoke(null, [value]), Is.SameAs(value));
            Assert.That(ReturnCarrierObserver.Calls, Is.EqualTo(1));
        }
        var failure = new InvalidOperationException("producer");
        ReturnCarrierObserver.Calls = 0; ReturnCarrierObserver.Failure = failure;
        try
        {
            var caught = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [new object()]));
            Assert.That(caught!.InnerException, Is.SameAs(failure));
            Assert.That(ReturnCarrierObserver.Calls, Is.EqualTo(1));
        }
        finally { ReturnCarrierObserver.Failure = null; }
    }

    [TestCase("extra-write")] [TestCase("source-rewritten")] [TestCase("address-carrier")] [TestCase("address-source")]
    [TestCase("extra-read")] [TestCase("width32")] [TestCase("unknown-native-width")]
    [TestCase("memory-lane")] [TestCase("simd-lane")] [TestCase("bit-move")] [TestCase("aggregate-copy")]
    [TestCase("memory-copy")] [TestCase("unknown-producer")] [TestCase("source-type")]
    [TestCase("carrier-conflict")] [TestCase("source-conflict")] [TestCase("pending")]
    [TestCase("parameter-carrier")] [TestCase("value-return")]
    public void IncompleteOrConflictingProofDoesNotChangeType(string invalid)
    {
        var f = Build(); var t = _app.SystemTypes;
        switch (invalid)
        {
            case "extra-write": f.Body.Insert(1, new(-1, OpCode.Move, f.Carrier, new Immediate(0))); break;
            case "source-rewritten": f.Body.Insert(1, new(-1, OpCode.Move, f.Source, new Immediate(0))); break;
            case "address-carrier": f.Body.Insert(2, new(-1, OpCode.CallVoid, new Immediate(0x1000), new AddressOf(f.Carrier))); break;
            case "address-source": f.Body.Insert(2, new(-1, OpCode.CallVoid, new Immediate(0x1000), new AddressOf(f.Source))); break;
            case "extra-read": f.Body.Insert(2, new(-1, OpCode.Move, L("alias", f.Carrier.Type!), f.Carrier)); break;
            case "width32": f.Copy.IntegerMoveWidth = 32; break;
            case "unknown-native-width": f.Copy.Address = 0x1234; break;
            case "memory-lane": f.Copy.NativeMemoryLane = new(16, 0, 8, false); break;
            case "simd-lane": f.Copy.NativeSimdOperation = new(2, 64, null, null); break;
            case "bit-move": f.Copy.IntegerToFloatBitMoveWidth = 64; break;
            case "aggregate-copy": f.Copy.AggregateStoreSize = 8; break;
            case "memory-copy": f.Copy.NativeMemoryAccess = new(8, 64, false, false, false); break;
            case "unknown-producer": f.Call.SetOperand(0, new Immediate(0x1000)); break;
            case "source-type": f.Source.Type = t.SystemStringType; break;
            case "carrier-conflict": f.Carrier.ReferenceTypeResolution = new(t.SystemObjectType, true, []); break;
            case "source-conflict": f.Source.ReferenceTypeResolution = new(t.SystemObjectType, true, []); break;
            case "pending": f.Carrier.ReferenceTypeResolution = new(t.SystemObjectType, false, [], true); break;
            case "parameter-carrier": f.Carrier.ParameterIndex = 1; break;
            case "value-return": f.Method.OverrideReturnType = t.SystemInt64Type; break;
        }
        Refresh(f); var old = f.Carrier.Type; var instructions = f.Method.ControlFlowGraph!.Instructions.ToArray();
        Assert.That(LateReturnCarrierRecovery.Run(f.Method), Is.False);
        Assert.That(f.Carrier.Type, Is.SameAs(old));
        Assert.That(f.Method.ControlFlowGraph.Instructions, Is.EqualTo(instructions));
    }

    [TestCase("bypass-call")] [TestCase("bypass-copy")] [TestCase("reversed")]
    public void ProducerAndCopyMustDominateTheirUses(string shape)
    {
        var f = Build();
        if (shape == "reversed") (f.Body[0], f.Body[1]) = (f.Body[1], f.Body[0]);
        else f.Body.Insert(0, new(-1, OpCode.ConditionalJump, shape == "bypass-call" ? f.Copy : f.Return,
            L("condition", _app.SystemTypes.SystemBooleanType)));
        Refresh(f); var old = f.Carrier.Type;
        Assert.That(LateReturnCarrierRecovery.Run(f.Method), Is.False);
        Assert.That(f.Carrier.Type, Is.SameAs(old));
    }
}
