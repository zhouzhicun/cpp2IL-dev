using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Threading;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Utils;
using AMethod = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using AType = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;

namespace Cpp2IL.Core.Tests.Analysis;

public class CilRegionFinallyTests
{
    public sealed class CleanupState { public bool Active; }

    [TestCase(false,false,false)] [TestCase(true,false,false)]
    [TestCase(false,true,false)] [TestCase(true,true,false)]
    [TestCase(false,false,true)] [TestCase(true,false,true)]
    public void AutoEntryIncludesEarlyGuardAndColdThrowButExcludesPrefix(bool guard,bool workThrows,bool prefixThrows)
    {
        var module=new ModuleDefinition("auto-finally.dll",new AssemblyReference("mscorlib",new Version(4,0,0,0)));
        var owner=new TypeDefinition("Generated","AutoFinally",AType.Public|AType.Abstract|AType.Sealed,module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);var importer=module.DefaultImporter;
        var action=importer.ImportTypeSignature(typeof(Action));
        var method=new MethodDefinition("Run",AMethod.Public|AMethod.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void,[action,action,action,module.CorLibTypeFactory.Boolean]));
        owner.Methods.Add(method);method.CilMethodBody=new CilMethodBody();var body=method.CilMethodBody;var code=body.Instructions;
        var invoke=importer.ImportMethod(typeof(Action).GetMethod("Invoke")!);
        code.Add(CilOpCodes.Ldarg_0);code.Add(CilOpCodes.Callvirt,invoke);
        var start=new CilInstruction(CilOpCodes.Ldarg_3);var tail=new CilInstruction(CilOpCodes.Ldstr,"cold guard");
        code.Add(start);code.Add(CilOpCodes.Brtrue_S,new CilInstructionLabel(tail));
        var work=new CilInstruction(CilOpCodes.Ldarg_1);code.Add(work);code.Add(CilOpCodes.Callvirt,invoke);
        var cleanup=new CilInstruction(CilOpCodes.Ldarg_2);code.Add(cleanup);code.Add(CilOpCodes.Callvirt,invoke);
        var next=new CilInstruction(CilOpCodes.Ret);code.Add(next);
        code.Add(tail);code.Add(CilOpCodes.Newobj,importer.ImportMethod(typeof(InvalidOperationException).GetConstructor([typeof(string)])!));code.Add(CilOpCodes.Throw);
        var selected=CilRegionFinally.FindProtectedEntry(body,[work,tail]);Assert.That(selected,Is.SameAs(start));
        Assert.That(CilRegionFinally.TryApply(body,selected!,cleanup,next),Is.True);
        body.MaxStack=body.ComputeMaxStack();
        var assembly=new AssemblyDefinition("AutoFinally"+Guid.NewGuid().ToString("N"),new Version(1,0,0,0));assembly.Modules.Add(module);
        using var stream=new MemoryStream();module.Write(stream);
        var run=Assembly.Load(stream.ToArray()).GetType("Generated.AutoFinally")!.GetMethod("Run")!;
        var prefixes=0;var works=0;var cleanups=0;
        var beforeError=new ArgumentException("prefix");var workError=new ArgumentException("work");
        Action prefix=()=>{prefixes++;if(prefixThrows)throw beforeError;};
        Action task=()=>{works++;if(workThrows)throw workError;};
        Action finish=()=>cleanups++;
        if(prefixThrows||guard||workThrows)
        {
            var error=Assert.Throws<TargetInvocationException>(()=>run.Invoke(null,[prefix,task,finish,guard]))!.InnerException;
            if(prefixThrows)Assert.That(error,Is.SameAs(beforeError));
            else if(guard)Assert.That(error,Is.TypeOf<InvalidOperationException>());
            else Assert.That(error,Is.SameAs(workError));
        }
        else run.Invoke(null,[prefix,task,finish,guard]);
        Assert.That(prefixes,Is.EqualTo(1));Assert.That(works,Is.EqualTo(prefixThrows||guard?0:1));
        Assert.That(cleanups,Is.EqualTo(prefixThrows?0:1));
    }

    [TestCase(false)] [TestCase(true)]
    public void FieldCleanupPreservesReturnValueAndOriginalException(bool throws)
    {
        var module = new ModuleDefinition("field-finally.dll", new AssemblyReference("mscorlib", new Version(4,0,0,0)));
        var owner = new TypeDefinition("Generated", "FieldFinally", AType.Public | AType.Abstract | AType.Sealed, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(owner);
        var importer = module.DefaultImporter;
        var method = new MethodDefinition("Run", AMethod.Public | AMethod.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32,
                [importer.ImportTypeSignature(typeof(Action)), importer.ImportTypeSignature(typeof(CleanupState))]));
        owner.Methods.Add(method); method.CilMethodBody = new CilMethodBody { InitializeLocals = true };
        var body = method.CilMethodBody; var code = body.Instructions;
        var result = new CilLocalVariable(module.CorLibTypeFactory.Int32); body.LocalVariables.Add(result);
        var field = importer.ImportField(typeof(CleanupState).GetField(nameof(CleanupState.Active))!);
        code.Add(CilOpCodes.Ldarg_1); code.Add(CilOpCodes.Ldc_I4_1); code.Add(CilOpCodes.Stfld, field);
        var start = new CilInstruction(CilOpCodes.Ldarg_0); code.Add(start);
        code.Add(CilOpCodes.Callvirt, importer.ImportMethod(typeof(Action).GetMethod("Invoke")!));
        code.Add(CilOpCodes.Ldc_I4, 42); code.Add(CilOpCodes.Stloc, result);
        var cleanup = new CilInstruction(CilOpCodes.Ldarg_1); code.Add(cleanup);
        code.Add(CilOpCodes.Ldc_I4_0); code.Add(CilOpCodes.Stfld, field);
        var next = new CilInstruction(CilOpCodes.Ldloc, result); code.Add(next); code.Add(CilOpCodes.Ret);
        Assert.That(CilRegionFinally.TryApply(body, start, cleanup, next), Is.True);
        body.MaxStack = body.ComputeMaxStack();
        var assembly = new AssemblyDefinition("FieldFinally"+Guid.NewGuid().ToString("N"),new Version(1,0,0,0)); assembly.Modules.Add(module);
        using var stream = new MemoryStream(); module.Write(stream);
        var run = Assembly.Load(stream.ToArray()).GetType("Generated.FieldFinally")!.GetMethod("Run")!;
        var state = new CleanupState(); var original = new ArgumentException("original");
        Action work = () => { Assert.That(state.Active, Is.True); if (throws) throw original; };
        if (throws) Assert.That(Assert.Throws<TargetInvocationException>(() => run.Invoke(null,[work,state]))!.InnerException, Is.SameAs(original));
        else Assert.That(run.Invoke(null,[work,state]), Is.EqualTo(42));
        Assert.That(state.Active, Is.False);
    }

    [Test]
    public void NativeCoverageRejectionLeavesInstructionsAndBranchesUntouched()
    {
        var fixture = Create(); var body = fixture.Method.CilMethodBody!;
        var code = body.Instructions.ToArray(); var operands = code.Select(i => i.Operand).ToArray();
        var called = false;
        Assert.That(CilRegionFinally.TryApply(body, fixture.Try, fixture.Cleanup, fixture.Continuation,
            validateProtected: (region, reachable) => { called = true; Assert.That(region, Does.Contain(fixture.TailThrow));
                Assert.That(reachable, Does.Contain(fixture.TailThrow)); return false; }), Is.False);
        Assert.That(called, Is.True);
        Assert.That(body.Instructions, Is.EqualTo(code));
        Assert.That(body.Instructions.Select(i => i.Operand), Is.EqualTo(operands));
        Assert.That(body.ExceptionHandlers, Is.Empty);
    }

    [Test]
    public void UnreachableSyntheticReturnIsPreservedWithoutPretendingItIsProtected()
    {
        var fixture = Create(); var body = fixture.Method.CilMethodBody!;
        var dead = new CilInstruction(CilOpCodes.Ret); body.Instructions.Add(dead);
        Assert.That(CilRegionFinally.TryApply(body, fixture.Try, fixture.Cleanup, fixture.Continuation,
            validateProtected: (region, reachable) =>
            {
                Assert.That(region.Any(i => ReferenceEquals(i, dead)), Is.False);
                Assert.That(reachable.Any(i => ReferenceEquals(i, dead)), Is.False);
                return true;
            }), Is.True);
        Assert.That(body.Instructions.Count(i => ReferenceEquals(i, dead)), Is.EqualTo(1));
    }

    private sealed record Fixture(ModuleDefinition Module, MethodDefinition Method,
        CilInstruction Try, CilInstruction Cleanup, CilInstruction Continuation,
        CilInstruction Work, CilInstruction TailThrow, CilInstruction TailBranch,
        CilInstruction CleanupBranch);

    private static Fixture Create()
    {
        var module = new ModuleDefinition("region-finally.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var owner = new TypeDefinition("Generated", "RegionFinally", AType.Public | AType.Abstract | AType.Sealed,
            module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var importer = module.DefaultImporter;
        var method = new MethodDefinition("Run", AMethod.Public | AMethod.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void,
                [importer.ImportTypeSignature(typeof(Action)), importer.ImportTypeSignature(typeof(Action)),
                    module.CorLibTypeFactory.Object, module.CorLibTypeFactory.Boolean,
                    module.CorLibTypeFactory.Boolean, module.CorLibTypeFactory.Int32]));
        owner.Methods.Add(method); method.CilMethodBody = new CilMethodBody { InitializeLocals = true };
        var body = method.CilMethodBody; var code = body.Instructions;
        var taken = new CilLocalVariable(module.CorLibTypeFactory.Boolean);
        var captured = new CilLocalVariable(module.CorLibTypeFactory.Object);
        var count = new CilLocalVariable(module.CorLibTypeFactory.Int32);
        body.LocalVariables.Add(taken); body.LocalVariables.Add(captured); body.LocalVariables.Add(count);
        var start = new CilInstruction(CilOpCodes.Ldarg_3);
        var initialize = new CilInstruction(CilOpCodes.Ldc_I4_0);
        var condition = new CilInstruction(CilOpCodes.Ldloc, count);
        var work = new CilInstruction(CilOpCodes.Ldarg_0);
        var cleanup = new CilInstruction(CilOpCodes.Ldloc, taken);
        var continuation = new CilInstruction(CilOpCodes.Ret);
        var tail = new CilInstruction(CilOpCodes.Ldstr, "cold throw");
        var tailBranch = new CilInstruction(CilOpCodes.Brtrue_S, new CilInstructionLabel(tail));
        var cleanupBranch = new CilInstruction(CilOpCodes.Brfalse_S, new CilInstructionLabel(continuation));
        code.Add(CilOpCodes.Ldc_I4_0); code.Add(CilOpCodes.Stloc, taken);
        code.Add(CilOpCodes.Ldarg_2); code.Add(CilOpCodes.Stloc, captured);
        code.Add(start);
        code.Add(CilOpCodes.Brfalse, new CilInstructionLabel(initialize));
        code.Add(CilOpCodes.Ldloc, captured); code.Add(CilOpCodes.Ldloca, taken);
        code.Add(CilOpCodes.Call, importer.ImportMethod(typeof(Monitor).GetMethod("Enter", [typeof(object), typeof(bool).MakeByRefType()])!));
        code.Add(initialize); code.Add(CilOpCodes.Stloc, count);
        code.Add(condition); code.Add(CilOpCodes.Ldarg, method.Parameters[5]);
        code.Add(CilOpCodes.Bge, new CilInstructionLabel(cleanup));
        code.Add(work); code.Add(CilOpCodes.Callvirt, importer.ImportMethod(typeof(Action).GetMethod("Invoke")!));
        code.Add(CilOpCodes.Ldarg, method.Parameters[4]); code.Add(tailBranch);
        code.Add(CilOpCodes.Ldloc, count); code.Add(CilOpCodes.Ldc_I4_1); code.Add(CilOpCodes.Add);
        code.Add(CilOpCodes.Stloc, count); code.Add(CilOpCodes.Br, new CilInstructionLabel(condition));
        code.Add(cleanup); code.Add(cleanupBranch);
        code.Add(CilOpCodes.Ldloc, captured);
        code.Add(CilOpCodes.Call, importer.ImportMethod(typeof(Monitor).GetMethod("Exit", [typeof(object)])!));
        code.Add(CilOpCodes.Ldarg_1); code.Add(CilOpCodes.Callvirt, importer.ImportMethod(typeof(Action).GetMethod("Invoke")!));
        code.Add(continuation);
        // A native null/throw path commonly appears after the normal cleanup and return.
        code.Add(tail); code.Add(CilOpCodes.Newobj, importer.ImportMethod(typeof(InvalidOperationException).GetConstructor([typeof(string)])!));
        code.Add(CilOpCodes.Throw);
        return new Fixture(module, method, start, cleanup, continuation, work, tail, tailBranch, cleanupBranch);
    }

    private static MethodInfo Compile(Fixture fixture)
    {
        var body = fixture.Method.CilMethodBody!; var original = body.Instructions.ToArray();
        IReadOnlyList<CilInstruction>? added = null;
        Assert.That(CilRegionFinally.TryApply(body, fixture.Try, fixture.Cleanup, fixture.Continuation, i => added = i), Is.True);
        Assert.That(body.ExceptionHandlers.Single().HandlerType, Is.EqualTo(CilExceptionHandlerType.Finally));
        Assert.That(original.All(i => body.Instructions.Count(j => ReferenceEquals(i, j)) == 1), Is.True,
            "Keep every existing instruction identity for native source mapping.");
        Assert.That(added, Is.Not.Null);
        Assert.That(body.Instructions.Count, Is.EqualTo(original.Length + added!.Count));
        Assert.That(added.All(i => !original.Any(j => ReferenceEquals(i, j))), Is.True);
        body.MaxStack = body.ComputeMaxStack();
        var assembly = new AssemblyDefinition("RegionFinally" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        assembly.Modules.Add(fixture.Module);
        using var stream = new MemoryStream(); fixture.Module.Write(stream);
        return Assembly.Load(stream.ToArray()).GetType("Generated.RegionFinally")!.GetMethod("Run")!;
    }

    [TestCase(0)] [TestCase(1)] [TestCase(7)]
    public void NormalLoopExecutesCleanupExactlyOnce(int iterations)
    {
        var run = Compile(Create()); var gate = new object(); var work = 0; var cleanup = 0;
        run.Invoke(null, [new Action(() => { Assert.That(Monitor.IsEntered(gate), Is.True); work++; }),
            new Action(() => { Assert.That(Monitor.IsEntered(gate), Is.False); cleanup++; }), gate, true, false, iterations]);
        Assert.That(work, Is.EqualTo(iterations)); Assert.That(cleanup, Is.EqualTo(1));
        Assert.That(Monitor.IsEntered(gate), Is.False);
    }

    [Test]
    public void ExceptionFromProtectedCallRunsCleanupAndPreservesOriginalException()
    {
        var run = Compile(Create()); var gate = new object(); var cleanup = 0;
        var original = new ArgumentException("original");
        var error = Assert.Throws<TargetInvocationException>(() => run.Invoke(null,
            [new Action(() => ThrowOriginal(original)), new Action(() => cleanup++), gate, true, false, 1]));
        Assert.That(error!.InnerException, Is.SameAs(original)); Assert.That(cleanup, Is.EqualTo(1));
        Assert.That(Monitor.IsEntered(gate), Is.False);
        Assert.That(original.StackTrace, Does.Contain(nameof(ThrowOriginal)));
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static void ThrowOriginal(Exception error) => throw error;

    [TestCase(false)] [TestCase(true)]
    public void ConditionalLockTakenFalseSkipsCleanupEvenOnException(bool throws)
    {
        var run = Compile(Create()); var gate = new object(); var work = 0; var cleanup = 0;
        Action invoke = () => run.Invoke(null, [new Action(() => { work++; if (throws) throw new ArgumentException(); }),
            new Action(() => cleanup++), gate, false, false, 1]);
        if (throws) Assert.Throws<TargetInvocationException>(() => invoke()); else invoke();
        Assert.That(work, Is.EqualTo(1)); Assert.That(cleanup, Is.Zero); Assert.That(Monitor.IsEntered(gate), Is.False);
    }

    [Test]
    public void FailureInMonitorEnterDoesNotRunExitWithLockTakenFalse()
    {
        var run = Compile(Create()); var work = 0; var cleanup = 0;
        var error = Assert.Throws<TargetInvocationException>(() => run.Invoke(null,
            [new Action(() => work++), new Action(() => cleanup++), null, true, false, 1]));
        Assert.That(error!.InnerException, Is.TypeOf<ArgumentNullException>());
        Assert.That(work, Is.Zero); Assert.That(cleanup, Is.Zero);
    }

    [TestCase(false)] [TestCase(true)]
    public void CleanupExceptionReplacesOriginalExceptionWithoutRepeatingCleanup(bool protectedThrows)
    {
        var run = Compile(Create()); var gate = new object(); var cleanup = 0;
        var cleanupError = new ApplicationException("cleanup");
        var error = Assert.Throws<TargetInvocationException>(() => run.Invoke(null,
            [new Action(() => { if (protectedThrows) throw new ArgumentException(); }),
                new Action(() => { cleanup++; throw cleanupError; }), gate, true, false, 1]));
        Assert.That(error!.InnerException, Is.SameAs(cleanupError)); Assert.That(cleanup, Is.EqualTo(1));
        Assert.That(Monitor.IsEntered(gate), Is.False);
    }

    [Test]
    public void ColdThrowAfterOriginalReturnIsMovedIntoTry()
    {
        var fixture = Create(); var run = Compile(fixture); var cleanup = 0; var gate = new object();
        var error = Assert.Throws<TargetInvocationException>(() => run.Invoke(null,
            [new Action(() => { }), new Action(() => cleanup++), gate, true, true, 1]));
        Assert.That(error!.InnerException, Is.TypeOf<InvalidOperationException>());
        Assert.That(error.InnerException!.Message, Is.EqualTo("cold throw")); Assert.That(cleanup, Is.EqualTo(1));
        Assert.That(Monitor.IsEntered(gate), Is.False);
        var code = fixture.Method.CilMethodBody!.Instructions.ToArray();
        Assert.That(Array.FindIndex(code, i => ReferenceEquals(i, fixture.TailThrow)),
            Is.LessThan(Array.FindIndex(code, i => ReferenceEquals(i, fixture.Cleanup))));
    }

    [Test]
    public void ExternalEntryGateAndSwitchCleanupEdgesProduceLegalRegions()
    {
        var fixture = Create(); var code = fixture.Method.CilMethodBody!.Instructions;
        var at = code.ToList().FindIndex(i => ReferenceEquals(i, fixture.Try));
        code.Insert(at, new CilInstruction(CilOpCodes.Br, new CilInstructionLabel(fixture.Try)));
        fixture.TailBranch.OpCode = CilOpCodes.Switch;
        fixture.TailBranch.Operand = new ICilLabel[] { new CilInstructionLabel(fixture.TailThrow), new CilInstructionLabel(fixture.Cleanup) };
        var run = Compile(fixture); var cleanup = 0; var gate = new object();
        run.Invoke(null, [new Action(() => { }), new Action(() => cleanup++), gate, true, true, 4]);
        Assert.That(cleanup, Is.EqualTo(1)); Assert.That(Monitor.IsEntered(gate), Is.False);
        Assert.Throws<TargetInvocationException>(() => run.Invoke(null,
            [new Action(() => { }), new Action(() => cleanup++), gate, true, false, 4]));
        Assert.That(cleanup, Is.EqualTo(2)); Assert.That(Monitor.IsEntered(gate), Is.False);
    }

    [Test]
    public void ReorderingColdBlockPreservesFallthroughIntoCleanup()
    {
        var fixture = Create(); var code = fixture.Method.CilMethodBody!.Instructions;
        var cleanupAt = code.ToList().FindIndex(i => ReferenceEquals(i, fixture.Cleanup));
        var oldBackEdge = code[cleanupAt - 1];
        Assert.That(oldBackEdge.OpCode, Is.EqualTo(CilOpCodes.Br));
        oldBackEdge.OpCode = CilOpCodes.Nop; oldBackEdge.Operand = null;
        var run = Compile(fixture); var gate = new object(); var calls = 0; var cleanups = 0;
        run.Invoke(null, [new Action(() => calls++), new Action(() => cleanups++), gate, true, false, 10]);
        Assert.That(calls, Is.EqualTo(1)); Assert.That(cleanups, Is.EqualTo(1));
        Assert.That(Monitor.IsEntered(gate), Is.False);
        var at = code.ToList().FindIndex(i => ReferenceEquals(i, oldBackEdge));
        Assert.That(code[at + 1].OpCode, Is.EqualTo(CilOpCodes.Br),
            "The relocated cold throw must not intercept the original cleanup fallthrough.");
    }

    [Test]
    public void ColdThrowBelongingToCleanupStaysInsideFinally()
    {
        var fixture = Create(); var code = fixture.Method.CilMethodBody!.Instructions;
        var coldCleanup = new CilInstruction(CilOpCodes.Ldstr, "cleanup cold throw");
        var cleanupAt = code.ToList().FindIndex(i => ReferenceEquals(i, fixture.Cleanup));
        // The Exit call has already released the lock before this conditional throw.
        code.Insert(cleanupAt + 4, new CilInstruction(CilOpCodes.Ldarg, fixture.Method.Parameters[4]));
        code.Insert(cleanupAt + 5, new CilInstruction(CilOpCodes.Brtrue, new CilInstructionLabel(coldCleanup)));
        code.Add(coldCleanup);
        code.Add(CilOpCodes.Newobj, fixture.Module.DefaultImporter.ImportMethod(typeof(ApplicationException).GetConstructor([typeof(string)])!));
        code.Add(CilOpCodes.Throw);
        var run = Compile(fixture); var gate = new object();
        var error = Assert.Throws<TargetInvocationException>(() => run.Invoke(null,
            [new Action(() => { }), new Action(() => { }), gate, true, true, 1]));
        Assert.That(error!.InnerException, Is.TypeOf<ApplicationException>());
        Assert.That(error.InnerException!.Message, Is.EqualTo("cleanup cold throw"));
        Assert.That(Monitor.IsEntered(gate), Is.False);
    }

    [TestCase("interior-entry")] [TestCase("cleanup-entry")] [TestCase("ret-in-try")]
    [TestCase("direct-continuation")] [TestCase("nonempty-entry")] [TestCase("handler-back-to-try")]
    [TestCase("unknown-target")] [TestCase("existing-handler")] [TestCase("stack-underflow")]
    [TestCase("ret-in-cleanup")] [TestCase("duplicate-instruction")]
    [TestCase("conditional-list-operand")] [TestCase("unconditional-list-operand")]
    [TestCase("switch-single-operand")] [TestCase("nonbranch-label-operand")]
    public void RejectsUnprovenRegionWithoutMutation(string scenario)
    {
        var f = Create(); var body = f.Method.CilMethodBody!; var code = body.Instructions;
        switch (scenario)
        {
            case "interior-entry": code.Insert(0, new CilInstruction(CilOpCodes.Br, new CilInstructionLabel(f.Work))); break;
            case "cleanup-entry": code.Insert(0, new CilInstruction(CilOpCodes.Br, new CilInstructionLabel(f.Cleanup))); break;
            case "ret-in-try": f.Work.OpCode = CilOpCodes.Ret; break;
            case "direct-continuation": f.TailBranch.Operand = new CilInstructionLabel(f.Continuation); break;
            case "nonempty-entry":
                code.Insert(0, new CilInstruction(CilOpCodes.Ldc_I4_7));
                // Keep even the cold throw path balanced, so rejection is about entry.
                code.Insert(code.ToList().FindIndex(i => ReferenceEquals(i, f.TailThrow)), new CilInstruction(CilOpCodes.Pop));
                f.TailBranch.Operand = new CilInstructionLabel(code[code.ToList().FindIndex(i => ReferenceEquals(i, f.TailThrow)) - 1]);
                code.Insert(code.ToList().FindIndex(i => ReferenceEquals(i, f.Continuation)), new CilInstruction(CilOpCodes.Pop));
                f.CleanupBranch.Operand = new CilInstructionLabel(code[code.ToList().FindIndex(i => ReferenceEquals(i, f.Continuation)) - 1]);
                break;
            case "handler-back-to-try": f.CleanupBranch.Operand = new CilInstructionLabel(f.Try); break;
            case "unknown-target": f.TailBranch.Operand = new CilInstructionLabel(new CilInstruction(CilOpCodes.Nop)); break;
            case "existing-handler": body.ExceptionHandlers.Add(new CilExceptionHandler { HandlerType = CilExceptionHandlerType.Finally }); break;
            case "stack-underflow": code.Insert(0, new CilInstruction(CilOpCodes.Pop)); break;
            case "ret-in-cleanup": f.Cleanup.OpCode = CilOpCodes.Ret; f.Cleanup.Operand = null; break;
            case "duplicate-instruction": code.Add(f.TailThrow); break;
            case "conditional-list-operand": f.TailBranch.Operand = new ICilLabel[] { new CilInstructionLabel(f.TailThrow) }; break;
            case "unconditional-list-operand":
                code.First(i => i.OpCode == CilOpCodes.Br).Operand = new ICilLabel[] { new CilInstructionLabel(f.Work) }; break;
            case "switch-single-operand": f.TailBranch.OpCode = CilOpCodes.Switch; break;
            case "nonbranch-label-operand": f.Work.Operand = new CilInstructionLabel(f.TailThrow); break;
        }
        var before = code.ToArray(); var opcodes = before.Select(i => i.OpCode).ToArray();
        var operands = before.Select(i => i.Operand).ToArray(); var handlers = body.ExceptionHandlers.Count;
        var callback = false;
        Assert.That(CilRegionFinally.TryApply(body, f.Try, f.Cleanup, f.Continuation, _ => callback = true), Is.False);
        Assert.That(callback, Is.False); Assert.That(code.Count, Is.EqualTo(before.Length));
        Assert.That(code.Select((i, n) => ReferenceEquals(i, before[n]) && i.OpCode == opcodes[n]
            && ReferenceEquals(i.Operand, operands[n])).All(x => x), Is.True);
        Assert.That(body.ExceptionHandlers.Count, Is.EqualTo(handlers));
    }
}
