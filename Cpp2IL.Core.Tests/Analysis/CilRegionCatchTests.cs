using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Utils;
using AMethod = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using AType = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;

namespace Cpp2IL.Core.Tests.Analysis;

public class CilRegionCatchTests
{
    [TestCase(false)] [TestCase(true)]
    public void RejectedHandlerRemovalPreservesIdenticalNormalReturnsAndTheirLabels(bool early)
    {
        var fixture = Create();
        var body = fixture.Method.CilMethodBody!;
        Assert.That(fixture.HandlerReturn.Equals(fixture.NormalReturn), Is.True);
        var discarded = CilRegionCatch.DiscardDetached(body, fixture.Handler);
        Assert.That(discarded.Contains(fixture.HandlerReturn), Is.True);
        Assert.That(discarded.Contains(fixture.NormalReturn), Is.False);
        Assert.That(body.Instructions.Any(i => ReferenceEquals(i, fixture.NormalReturn)), Is.True);
        Assert.That(body.Instructions.Any(i => ReferenceEquals(i, fixture.EarlyReturn)), Is.True);
        body.VerifyLabels(calculateOffsets: true);
        body.MaxStack = body.ComputeMaxStack();
        var assembly = new AssemblyDefinition("DiscardCatch" + Guid.NewGuid().ToString("N"), new Version(1, 0));
        assembly.Modules.Add(fixture.Module);
        using var stream = new MemoryStream(); fixture.Module.Write(stream);
        var run = Assembly.Load(stream.ToArray()).GetType("Generated.RegionCatch")!.GetMethod("Run")!;
        var before = 0; var work = 0; var caught = 0;
        run.Invoke(null, [new Action(() => before++), new Action(() => work++), new Action<Exception>(_ => caught++), 3, false, early]);
        Assert.That(before, Is.EqualTo(1));
        Assert.That(work, Is.EqualTo(early ? 0 : 3));
        Assert.That(caught, Is.Zero);
    }

    private sealed record Fixture(ModuleDefinition Module, MethodDefinition Method, ITypeDefOrRef CatchType,
        CilInstruction Gate, CilInstruction TryStart, CilInstruction HandlerStart,
        List<CilInstruction> Try, List<CilInstruction> Handler,
        CilInstruction Work, CilInstruction ColdBranch, CilInstruction ColdThrow,
        CilInstruction NormalReturn, CilInstruction EarlyReturn, CilInstruction HandlerReturn);

    private static Fixture Create(Type? catchType = null)
    {
        catchType ??= typeof(InvalidOperationException);
        var module = new ModuleDefinition("region-catch.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var owner = new TypeDefinition("Generated", "RegionCatch", AType.Public | AType.Abstract | AType.Sealed,
            module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var importer = module.DefaultImporter;
        var method = new MethodDefinition("Run", AMethod.Public | AMethod.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void,
                [importer.ImportTypeSignature(typeof(Action)), importer.ImportTypeSignature(typeof(Action)),
                    importer.ImportTypeSignature(typeof(Action<Exception>)), module.CorLibTypeFactory.Int32,
                    module.CorLibTypeFactory.Boolean, module.CorLibTypeFactory.Boolean]));
        owner.Methods.Add(method); method.CilMethodBody = new CilMethodBody { InitializeLocals = true };
        var body = method.CilMethodBody;
        var count = new CilLocalVariable(module.CorLibTypeFactory.Int32);
        var exception = new CilLocalVariable(importer.ImportTypeSignature(catchType));
        body.LocalVariables.Add(count); body.LocalVariables.Add(exception);
        var gate = new CilInstruction(CilOpCodes.Nop);
        var start = new CilInstruction(CilOpCodes.Ldc_I4_0);
        var condition = new CilInstruction(CilOpCodes.Ldloc, count);
        var work = new CilInstruction(CilOpCodes.Ldarg_1);
        var normalReturn = new CilInstruction(CilOpCodes.Ret);
        var earlyReturn = new CilInstruction(CilOpCodes.Ret);
        var handler = new CilInstruction(CilOpCodes.Stloc, exception);
        var handlerReturn = new CilInstruction(CilOpCodes.Ret);
        var cold = new CilInstruction(CilOpCodes.Ldstr, "cold protected throw");
        var coldBranch = new CilInstruction(CilOpCodes.Brtrue_S, new CilInstructionLabel(cold));
        List<CilInstruction> protectedInstructions = [start,
            new(CilOpCodes.Stloc, count), condition, new(CilOpCodes.Ldarg_3),
            new(CilOpCodes.Bge, new CilInstructionLabel(normalReturn)),
            new(CilOpCodes.Ldarg, method.Parameters[5]), new(CilOpCodes.Brtrue, new CilInstructionLabel(earlyReturn)),
            work, new(CilOpCodes.Callvirt, importer.ImportMethod(typeof(Action).GetMethod("Invoke")!)),
            new(CilOpCodes.Ldarg, method.Parameters[4]), coldBranch,
            new(CilOpCodes.Ldloc, count), new(CilOpCodes.Ldc_I4_1), new(CilOpCodes.Add),
            new(CilOpCodes.Stloc, count), new(CilOpCodes.Br, new CilInstructionLabel(condition)), normalReturn, earlyReturn];
        List<CilInstruction> handlerInstructions = [handler, new(CilOpCodes.Ldarg_2), new(CilOpCodes.Ldloc, exception),
            new(CilOpCodes.Callvirt, importer.ImportMethod(typeof(Action<Exception>).GetMethod("Invoke")!)), handlerReturn];
        body.Instructions.Add(CilOpCodes.Ldarg_0);
        body.Instructions.Add(CilOpCodes.Callvirt, importer.ImportMethod(typeof(Action).GetMethod("Invoke")!));
        body.Instructions.Add(gate);
        body.Instructions.Add(CilOpCodes.Br, new CilInstructionLabel(start));
        body.Instructions.AddRange(protectedInstructions);
        body.Instructions.AddRange(handlerInstructions);
        // A physically cold block after the handler still belongs to the protected CFG.
        var coldBody = new[] { cold, new CilInstruction(CilOpCodes.Newobj,
            importer.ImportMethod(typeof(InvalidOperationException).GetConstructor([typeof(string)])!)), new CilInstruction(CilOpCodes.Throw) };
        body.Instructions.AddRange(coldBody); protectedInstructions.AddRange(coldBody);
        return new(module, method, importer.ImportType(catchType), gate, start, handler,
            protectedInstructions, handlerInstructions, work, coldBranch, cold, normalReturn, earlyReturn, handlerReturn);
    }

    private static MethodInfo Compile(Fixture fixture)
    {
        var body = fixture.Method.CilMethodBody!; var original = body.Instructions.ToArray();
        IReadOnlyList<CilInstruction>? additional = null;
        Assert.That(CilRegionCatch.TryApply(body, fixture.Gate, fixture.TryStart, fixture.HandlerStart,
            fixture.CatchType, fixture.Try, fixture.Handler, a => additional = a), Is.True);
        var handler = body.ExceptionHandlers.Single();
        Assert.That(handler.HandlerType, Is.EqualTo(CilExceptionHandlerType.Exception));
        Assert.That(handler.ExceptionType, Is.SameAs(fixture.CatchType));
        Assert.That(original.All(i => body.Instructions.Count(j => ReferenceEquals(i, j)) == 1), Is.True);
        Assert.That(additional, Is.Not.Null);
        Assert.That(body.Instructions.Count, Is.EqualTo(original.Length + additional!.Count));
        Assert.That(additional.All(i => !original.Any(j => ReferenceEquals(i, j))), Is.True);
        Assert.That(fixture.NormalReturn.OpCode, Is.EqualTo(CilOpCodes.Leave));
        Assert.That(fixture.EarlyReturn.OpCode, Is.EqualTo(CilOpCodes.Leave));
        body.MaxStack = body.ComputeMaxStack();
        var assembly = new AssemblyDefinition("RegionCatch" + Guid.NewGuid().ToString("N"), new Version(1, 0));
        assembly.Modules.Add(fixture.Module);
        using var stream = new MemoryStream(); fixture.Module.Write(stream);
        return Assembly.Load(stream.ToArray()).GetType("Generated.RegionCatch")!.GetMethod("Run")!;
    }

    [TestCase(0)] [TestCase(1)] [TestCase(5)]
    public void NormalLoopReturnsWithoutEnteringTheHandler(int iterations)
    {
        var run = Compile(Create()); var before = 0; var work = 0; var caught = 0;
        run.Invoke(null, [new Action(() => before++), new Action(() => work++), new Action<Exception>(_ => caught++), iterations, false, false]);
        Assert.That(before, Is.EqualTo(1)); Assert.That(work, Is.EqualTo(iterations)); Assert.That(caught, Is.Zero);
    }

    [TestCase(false)] [TestCase(true)]
    public void InertReturnAfterColdThrowDoesNotPreventACompleteCatch(bool throwCold)
    {
        var fixture = Create();
        var padding = new CilInstruction(CilOpCodes.Ret);
        fixture.Method.CilMethodBody!.Instructions.Add(padding);
        fixture.Try.Add(padding);
        var run = Compile(fixture); var caught = 0; var work = 0;
        run.Invoke(null, [new Action(() => { }), new Action(() => work++), new Action<Exception>(_ => caught++), 1, throwCold, false]);
        Assert.That(work, Is.EqualTo(1)); Assert.That(caught, Is.EqualTo(throwCold ? 1 : 0));
        Assert.That(fixture.Method.CilMethodBody.Instructions.Any(i => ReferenceEquals(i, padding)), Is.True);
    }

    [Test]
    public void EveryProtectedVoidReturnLeavesTheRegion()
    {
        var run = Compile(Create()); var work = 0; var caught = 0;
        run.Invoke(null, [new Action(() => { }), new Action(() => work++), new Action<Exception>(_ => caught++), 5, false, true]);
        Assert.That(work, Is.Zero); Assert.That(caught, Is.Zero);
    }

    [Test]
    public void MatchingExceptionIsCapturedByIdentityAndHandledOnce()
    {
        var run = Compile(Create()); var error = new InvalidOperationException("original"); Exception? captured = null; var caught = 0;
        run.Invoke(null, [new Action(() => { }), new Action(() => ThrowOriginal(error)),
            new Action<Exception>(e => { captured = e; caught++; }), 3, false, false]);
        Assert.That(captured, Is.SameAs(error)); Assert.That(caught, Is.EqualTo(1));
    }

    [Test]
    public void DerivedExceptionMatchesItsDeclaredBaseCatch()
    {
        var run = Compile(Create(typeof(ArgumentException))); var error = new ArgumentOutOfRangeException("argument"); Exception? captured = null;
        run.Invoke(null, [new Action(() => { }), new Action(() => ThrowOriginal(error)), new Action<Exception>(e => captured = e), 1, false, false]);
        Assert.That(captured, Is.SameAs(error));
    }

    [Test]
    public void MismatchingExceptionPropagatesUnchanged()
    {
        var run = Compile(Create()); var error = new ArgumentException("not matched"); var caught = 0;
        var wrapper = Assert.Throws<TargetInvocationException>(() => run.Invoke(null,
            [new Action(() => { }), new Action(() => ThrowOriginal(error)), new Action<Exception>(_ => caught++), 1, false, false]));
        Assert.That(wrapper!.InnerException, Is.SameAs(error)); Assert.That(caught, Is.Zero);
        Assert.That(error.StackTrace, Does.Contain(nameof(ThrowOriginal)));
    }

    [Test]
    public void ExceptionBeforeTheAnalysisGateIsNotCaught()
    {
        var run = Compile(Create()); var error = new InvalidOperationException("before try"); var work = 0; var caught = 0;
        var wrapper = Assert.Throws<TargetInvocationException>(() => run.Invoke(null,
            [new Action(() => ThrowOriginal(error)), new Action(() => work++), new Action<Exception>(_ => caught++), 1, false, false]));
        Assert.That(wrapper!.InnerException, Is.SameAs(error)); Assert.That(work, Is.Zero); Assert.That(caught, Is.Zero);
    }

    [Test]
    public void HandlerExceptionEscapesWithoutRecatchingOrRerunning()
    {
        var run = Compile(Create()); var handlerError = new InvalidOperationException("handler failed"); var caught = 0;
        var wrapper = Assert.Throws<TargetInvocationException>(() => run.Invoke(null,
            [new Action(() => { }), new Action(() => throw new InvalidOperationException("try")),
                new Action<Exception>(_ => { caught++; ThrowOriginal(handlerError); }), 1, false, false]));
        Assert.That(wrapper!.InnerException, Is.SameAs(handlerError)); Assert.That(caught, Is.EqualTo(1));
    }

    [Test]
    public void RethrowPreservesTheOriginalExceptionAndStack()
    {
        var fixture = Create(); fixture.HandlerReturn.OpCode = CilOpCodes.Rethrow;
        var run = Compile(fixture); var error = new InvalidOperationException("rethrow"); var caught = 0;
        var wrapper = Assert.Throws<TargetInvocationException>(() => run.Invoke(null,
            [new Action(() => { }), new Action(() => ThrowOriginal(error)), new Action<Exception>(_ => caught++), 1, false, false]));
        Assert.That(wrapper!.InnerException, Is.SameAs(error)); Assert.That(caught, Is.EqualTo(1));
        Assert.That(error.StackTrace, Does.Contain(nameof(ThrowOriginal)));
    }

    [Test]
    public void ColdThrowAfterOriginalHandlerBecomesProtected()
    {
        var fixture = Create(); var run = Compile(fixture); Exception? captured = null;
        run.Invoke(null, [new Action(() => { }), new Action(() => { }), new Action<Exception>(e => captured = e), 1, true, false]);
        Assert.That(captured, Is.TypeOf<InvalidOperationException>());
        Assert.That(captured!.Message, Is.EqualTo("cold protected throw"));
        var code = fixture.Method.CilMethodBody!.Instructions.ToList();
        Assert.That(code.IndexOf(fixture.ColdThrow), Is.LessThan(code.IndexOf(fixture.HandlerStart)));
        Assert.That(fixture.ColdBranch.OpCode, Is.EqualTo(CilOpCodes.Brtrue));
    }

    [Test]
    public void ThrowNullProducesTheClrNullReferenceExceptionAndMatchesItsCatch()
    {
        var fixture = Create(typeof(NullReferenceException));
        fixture.ColdThrow.OpCode = CilOpCodes.Ldnull; fixture.ColdThrow.Operand = null;
        var newobj = fixture.Try.Single(i => i.OpCode == CilOpCodes.Newobj);
        newobj.OpCode = CilOpCodes.Nop; newobj.Operand = null;
        var run = Compile(fixture); Exception? captured = null;
        run.Invoke(null, [new Action(() => { }), new Action(() => { }), new Action<Exception>(e => captured = e), 1, true, false]);
        Assert.That(captured, Is.TypeOf<NullReferenceException>());
    }

    [Test]
    public void PhysicallyTrailingUnprotectedCallRemainsOutsideTheCatch()
    {
        var fixture = Create(); var body = fixture.Method.CilMethodBody!;
        var tail = new CilInstruction(CilOpCodes.Ldarg_0);
        body.Instructions.Insert(0, new CilInstruction(CilOpCodes.Ldarg, fixture.Method.Parameters[4]));
        body.Instructions.Insert(1, new CilInstruction(CilOpCodes.Brtrue, new CilInstructionLabel(tail)));
        body.Instructions.Add(tail);
        body.Instructions.Add(CilOpCodes.Callvirt, fixture.Module.DefaultImporter.ImportMethod(typeof(Action).GetMethod("Invoke")!));
        body.Instructions.Add(CilOpCodes.Ret);
        var run = Compile(fixture); var error = new InvalidOperationException("outside tail"); var caught = 0;
        var wrapper = Assert.Throws<TargetInvocationException>(() => run.Invoke(null,
            [new Action(() => ThrowOriginal(error)), new Action(() => { }), new Action<Exception>(_ => caught++), 1, true, false]));
        Assert.That(wrapper!.InnerException, Is.SameAs(error)); Assert.That(caught, Is.Zero);
    }

    [Test]
    public void ShortBranchBecomesLongWhenRelocatedColdCodeIsFarAway()
    {
        var fixture = Create(); var code = fixture.Method.CilMethodBody!.Instructions;
        var at = code.ToList().IndexOf(fixture.ColdBranch) + 1;
        for (var n = 0; n < 256; n++)
        {
            var nop = new CilInstruction(CilOpCodes.Nop); code.Insert(at++, nop); fixture.Try.Add(nop);
        }
        var run = Compile(fixture); var caught = 0;
        run.Invoke(null, [new Action(() => { }), new Action(() => { }), new Action<Exception>(_ => caught++), 1, true, false]);
        Assert.That(caught, Is.EqualTo(1)); Assert.That(fixture.ColdBranch.OpCode, Is.EqualTo(CilOpCodes.Brtrue));
    }

    [TestCase(false)] [TestCase(true)]
    public void SwitchEdgesAndProtectedEarlyExitSurviveRelayout(bool throws)
    {
        var fixture = Create(); fixture.ColdBranch.OpCode = CilOpCodes.Switch;
        fixture.ColdBranch.Operand = new ICilLabel[] { new CilInstructionLabel(fixture.EarlyReturn), new CilInstructionLabel(fixture.ColdThrow) };
        var run = Compile(fixture); var work = 0; var caught = 0;
        run.Invoke(null, [new Action(() => { }), new Action(() => work++), new Action<Exception>(_ => caught++), 5, throws, false]);
        Assert.That(work, Is.EqualTo(1)); Assert.That(caught, Is.EqualTo(throws ? 1 : 0));
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static void ThrowOriginal(Exception error) => throw error;

    [TestCase("existing-eh")] [TestCase("non-void")] [TestCase("normal-handler-entry")]
    [TestCase("interior-try-entry")] [TestCase("bypass-gate")] [TestCase("cross-region")]
    [TestCase("external-region-exit")] [TestCase("nonempty-entry")] [TestCase("handler-extra-stack")]
    [TestCase("wrong-capture-type")] [TestCase("no-exception-capture")] [TestCase("try-rethrow")]
    [TestCase("missing-member")] [TestCase("extra-member")] [TestCase("shared-member")]
    [TestCase("duplicate-member")] [TestCase("duplicate-instruction")] [TestCase("unknown-target")]
    [TestCase("switch-single-target")] [TestCase("branch-target-list")] [TestCase("fallthrough-handler")]
    [TestCase("gate-side-effect")] [TestCase("shared-normal-exit")]
    [TestCase("tail-prefix")] [TestCase("constrained-prefix")]
    [TestCase("unreachable-side-effect")]
    public void InvalidOrUnprovedRegionIsRejectedWithoutAnyMutation(string scenario)
    {
        var f = Create(); var body = f.Method.CilMethodBody!; var code = body.Instructions;
        switch (scenario)
        {
            case "existing-eh": body.ExceptionHandlers.Add(new CilExceptionHandler { HandlerType = CilExceptionHandlerType.Finally }); break;
            case "non-void": f.Method.Signature!.ReturnType = f.Module.CorLibTypeFactory.Int32; break;
            case "normal-handler-entry": code.Insert(0, new CilInstruction(CilOpCodes.Br, new CilInstructionLabel(f.HandlerStart))); break;
            case "interior-try-entry": code.Insert(0, new CilInstruction(CilOpCodes.Br, new CilInstructionLabel(f.Work))); break;
            case "bypass-gate": code.Insert(0, new CilInstruction(CilOpCodes.Br, new CilInstructionLabel(f.TryStart))); break;
            case "cross-region": f.ColdBranch.Operand = new CilInstructionLabel(f.HandlerStart); break;
            case "external-region-exit":
                var outside = new CilInstruction(CilOpCodes.Ret); code.Add(outside); f.ColdBranch.Operand = new CilInstructionLabel(outside); break;
            case "shared-normal-exit":
                f.HandlerReturn.OpCode = CilOpCodes.Br; f.HandlerReturn.Operand = new CilInstructionLabel(f.NormalReturn); break;
            case "nonempty-entry": code.Insert(0, new CilInstruction(CilOpCodes.Ldc_I4_1)); break;
            case "handler-extra-stack":
                var push = new CilInstruction(CilOpCodes.Ldc_I4_1); code.Insert(code.ToList().IndexOf(f.HandlerReturn), push); f.Handler.Add(push); break;
            case "wrong-capture-type": ((CilLocalVariable)f.HandlerStart.Operand!).VariableType = f.Module.CorLibTypeFactory.Int32; break;
            case "no-exception-capture": f.HandlerStart.OpCode = CilOpCodes.Nop; f.HandlerStart.Operand = null; break;
            case "try-rethrow": f.NormalReturn.OpCode = CilOpCodes.Rethrow; break;
            case "missing-member": f.Try.Remove(f.Work); break;
            case "extra-member": f.Try.Add(f.Gate); break;
            case "shared-member": f.Handler.Add(f.Work); break;
            case "duplicate-member": f.Try.Add(f.Work); break;
            case "duplicate-instruction": code.Add(f.Work); break;
            case "unknown-target": f.ColdBranch.Operand = new CilInstructionLabel(new CilInstruction(CilOpCodes.Ret)); break;
            case "switch-single-target": f.ColdBranch.OpCode = CilOpCodes.Switch; break;
            case "branch-target-list": f.ColdBranch.Operand = new ICilLabel[] { new CilInstructionLabel(f.ColdThrow) }; break;
            case "fallthrough-handler": f.EarlyReturn.OpCode = CilOpCodes.Nop; break;
            case "gate-side-effect": f.Gate.OpCode = CilOpCodes.Break; break;
            case "tail-prefix": f.Work.OpCode = CilOpCodes.Tailcall; break;
            case "constrained-prefix": f.Work.OpCode = CilOpCodes.Constrained; f.Work.Operand = f.CatchType; break;
            case "unreachable-side-effect":
                var unproved = new CilInstruction(CilOpCodes.Break); code.Add(unproved); f.Try.Add(unproved); break;
        }
        var before = code.ToArray(); var opcodes = before.Select(i => i.OpCode).ToArray();
        var operands = before.Select(i => i.Operand).ToArray(); var handlers = body.ExceptionHandlers.ToArray();
        var callback = false;
        Assert.That(CilRegionCatch.TryApply(body, f.Gate, f.TryStart, f.HandlerStart, f.CatchType, f.Try, f.Handler, _ => callback = true), Is.False);
        Assert.That(callback, Is.False); Assert.That(code.Count, Is.EqualTo(before.Length));
        Assert.That(code.Select((i, n) => ReferenceEquals(i, before[n]) && i.OpCode == opcodes[n]
            && ReferenceEquals(i.Operand, operands[n])).All(b => b), Is.True);
        Assert.That(body.ExceptionHandlers, Is.EqualTo(handlers));
    }
}
