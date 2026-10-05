using System;
using System.Linq;
using System.Reflection;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public partial class InlinedConstructorRecoveryTests
{
    private (Fixture Fixture, MethodAnalysisContext Target, Instruction Native, Instruction Actual) WithPostCall(bool isStatic = false)
    {
        var f = Build();
        var types = isStatic ? new[] { (TypeAnalysisContext)f.Owner, _app.SystemTypes.SystemInt32Type }
            : new[] { _app.SystemTypes.SystemInt32Type };
        var target = f.Owner.InjectMethodContext("Finish", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | (isStatic ? MethodAttributes.Static : 0), types);
        var native = new Instruction(-1, OpCode.CallVoid, target, R("X22"), R("X19"));
        var lastStore = f.Native.FindLastIndex(i => i.Operands.FirstOrDefault() is MemoryOperand);
        f.Native.Insert(lastStore + 1, native);
        var actual = new Instruction(-1, OpCode.CallVoid, target, f.Allocation.Destination!, f.Parameters[0]);
        f.Body.Insert(f.Body.Count - 1, actual);
        Refresh(f);
        return (f, target, native, actual);
    }

    [TestCase(false)] [TestCase(true)]
    public void ConstructorPostCallIsReplayedExactlyOnceWithItsOriginalException(bool isStatic)
    {
        var (f, _, _, actual) = WithPostCall(isStatic);
        var summary = Summary(f);
        Assert.That(summary, Is.Not.Null);
        Assert.That(summary!.PostInitializationCalls, Has.Length.EqualTo(1));
        Assert.That(ObjectConstructionRecovery.Run(f.Caller, _ => summary), Is.True);
        Assert.That(actual.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(ObjectConstructionRecovery.Run(f.Caller, _ => summary), Is.False);
        var harness = new AggregateExecutionHarness(_app);
        var ctor = harness.Constructor(f.Ctor);
        for (var n = 0; n < 3; n++)
        {
            ctor.CilMethodBody!.Instructions.Add(CilOpCodes.Ldarg_0);
            ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, ctor.Parameters[n]);
            ctor.CilMethodBody.Instructions.Add(CilOpCodes.Stfld, ctor.DeclaringType!.Fields.Single(field => field.Name == f.Fields[n].Name));
        }
        ctor.CilMethodBody!.Instructions.Add(CilOpCodes.Ldarg_0);
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Call, ctor.DeclaringModule!.DefaultImporter.ImportMethod(typeof(InlineConstructorObserver).GetMethod("Record")!));
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Caller).GetMethod("Run")!;
        foreach (var number in new[] { int.MinValue, -1, 0, int.MaxValue })
        foreach (var throws in new[] { false, true })
        {
            InlineConstructorObserver.Calls = 0;
            InlineConstructorObserver.Failure = throws ? new InvalidOperationException("initializer") : null;
            var marker = new object();
            object? result = null; Exception? caught = null;
            try { result = run.Invoke(null, [number, long.MinValue, marker]); }
            catch (TargetInvocationException e) { caught = e.InnerException; }
            Assert.That(caught, Is.SameAs(InlineConstructorObserver.Failure));
            Assert.That(InlineConstructorObserver.Calls, Is.EqualTo(1));
            Assert.That(InlineConstructorObserver.Snapshot, Is.EqualTo(new object[] { number, long.MinValue, marker }));
            if (!throws) Assert.That(result, Is.SameAs(InlineConstructorObserver.Receiver));
        }
        InlineConstructorObserver.Failure = null;
    }

    [TestCase("missing")] [TestCase("target")] [TestCase("receiver")] [TestCase("argument")]
    [TestCase("hidden")] [TestCase("intervening")] [TestCase("before-store")]
    public void IncompleteOrDifferentPostCallNeverConsumesTheAllocation(string mismatch)
    {
        var (f, target, _, actual) = WithPostCall();
        var summary = Summary(f)!;
        switch (mismatch)
        {
            case "missing": f.Body.Remove(actual); break;
            case "target": actual.SetOperand(0, f.Owner.InjectMethodContext("Other", _app.SystemTypes.SystemVoidType, MethodAttributes.Public, _app.SystemTypes.SystemInt32Type)); break;
            case "receiver": actual.SetOperand(1, f.Parameters[2]); break;
            case "argument": actual.SetOperand(2, new Immediate(73)); break;
            case "hidden": actual.SetOperands(target, f.Allocation.Destination!, f.Parameters[0], new Immediate(17)); break;
            case "intervening": f.Body.Insert(f.Body.IndexOf(actual), new(-1, OpCode.CallVoid, f.Base, f.Allocation.Destination!)); break;
            case "before-store": f.Body.Remove(actual); f.Body.Insert(f.Body.IndexOf(f.Call) + 1, actual); break;
        }
        Refresh(f);
        var before = string.Join("\n", f.Caller.ControlFlowGraph!.Instructions);
        Assert.That(ObjectConstructionRecovery.Run(f.Caller, _ => summary), Is.False);
        Assert.That(string.Join("\n", f.Caller.ControlFlowGraph.Instructions), Is.EqualTo(before));
    }

    [TestCase("unknown")] [TestCase("volatile")] [TestCase("partial-this")] [TestCase("hidden")]
    [TestCase("store-after")] [TestCase("double-base")]
    public void PostCallSummaryRequiresProvenArgumentsAndCompleteOrderedEffects(string mismatch)
    {
        var (f, target, native, _) = WithPostCall();
        switch (mismatch)
        {
            case "unknown": native.SetOperand(0, new Immediate(1234)); break;
            case "volatile": native.SetOperand(2, R("X1")); break;
            case "partial-this": f.Native.Insert(f.Native.IndexOf(native), Copy(R("X22"), R("X22"), 32)); break;
            case "hidden": native.SetOperands(target, R("X22"), R("X19"), new Immediate(17)); break;
            case "store-after":
                var store = f.Native.First(i => i.Operands.FirstOrDefault() is MemoryOperand);
                f.Native.Remove(store); f.Native.Insert(f.Native.IndexOf(native) + 1, store); break;
            case "double-base": native.SetOperands(f.Base, R("X22")); break;
        }
        Assert.That(Summary(f), Is.Null);
    }

    [Test]
    public void MultiplePostCallsRetainOrderAndKillVolatileArguments()
    {
        var (f, _, native, actual) = WithPostCall();
        var second = f.Owner.InjectMethodContext("Then", _app.SystemTypes.SystemVoidType, MethodAttributes.Public);
        var extra = new Instruction(-1, OpCode.CallVoid, second, R("X22"));
        f.Native.Insert(f.Native.IndexOf(native) + 1, extra);
        var extraActual = new Instruction(-1, OpCode.CallVoid, second, f.Allocation.Destination!);
        f.Body.Insert(f.Body.IndexOf(actual) + 1, extraActual);
        Refresh(f);
        var summary = Summary(f)!;
        Assert.That(summary.PostInitializationCalls, Has.Length.EqualTo(2));
        Assert.That(InlinedConstructorRecovery.Find(f.Caller, f.Owner, f.Call, _ => summary), Is.Not.Null);
        var at = f.Body.IndexOf(actual);
        (f.Body[at], f.Body[at + 1]) = (f.Body[at + 1], f.Body[at]);
        Refresh(f);
        Assert.That(InlinedConstructorRecovery.Find(f.Caller, f.Owner, f.Call, _ => summary), Is.Null);
        extra.SetOperand(1, R("X0"));
        Assert.That(Summary(f), Is.Null);
    }

    [TestCase(false)] [TestCase(true)]
    public void UnknownHiddenPayloadRequiresAnIndependentCalleeUseProof(bool unused)
    {
        var (f, target, native, _) = WithPostCall();
        native.SetOperands(target, R("X22"), R("X19"), R("X7"));
        var queries = 0;
        var summary = ConstructorInitializationSummary.Read(f.Ctor, f.Native, f.NativeParameters, (m, value) =>
        {
            queries++;
            Assert.That(m, Is.SameAs(target));
            Assert.That(value, Is.TypeOf<Register>());
            return unused;
        });
        Assert.That(queries, Is.EqualTo(1));
        Assert.That(summary != null, Is.EqualTo(unused));
    }

    [TestCase("V0_L", false)] [TestCase("V16_L", false)] [TestCase("V8_H", false)]
    [TestCase("X30", false)] [TestCase("V8_L", true)]
    public void APostCallCannotReuseClobberedLinkOrVectorLaneAliases(string register, bool preserved)
    {
        var (f, target, native, _) = WithPostCall();
        f.Native.Insert(f.Native.IndexOf(native), Copy(R(register), R("X19"), 32));
        var second = new Instruction(-1, OpCode.CallVoid, target, R("X22"), R(register));
        f.Native.Insert(f.Native.IndexOf(native) + 1, second);
        Assert.That(Summary(f) != null, Is.EqualTo(preserved));
    }

    [TestCase("same", true)] [TestCase("different", false)] [TestCase("unknown", false)] [TestCase("outside", false)]
    public void ObservableInitializationCallsCannotMoveAcrossExceptionScopes(string shape, bool accepted)
    {
        var (f, _, _, actual) = WithPostCall();
        for (var n = 0; n < f.Body.Count; n++) f.Body[n].Address = 0x1000UL + (ulong)n * 4;
        var end = f.Body[^1].Address + 4;
        var sites = shape == "different" ? new[] {
            new ElfUnwindIndex.CallSite(0x1000, actual.Address, 0x1800, 1),
            new ElfUnwindIndex.CallSite(actual.Address, end, 0x1900, 2) }
            : new[] { new ElfUnwindIndex.CallSite(0x1000, end, 0x1800, 1) };
        f.Caller.NativeUnwindInfo = new(0, 0x1000, 0x2000, 0, sites, shape == "unknown" ? "unreadable" : null);
        if (shape == "outside") f.Allocation.Address = 0;
        var summary = Summary(f);
        Assert.That(ObjectConstructionRecovery.Run(f.Caller, _ => summary), Is.EqualTo(accepted));
        Assert.That(actual.OpCode, Is.EqualTo(accepted ? OpCode.Nop : OpCode.CallVoid));
    }
}
