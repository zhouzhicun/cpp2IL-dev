using System;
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

public sealed class FinallyObserver
{
    public int Value = 7;
    public Action? Callback;
}

public class CilCallFinallyTests
{
    private static (ModuleDefinition Module, MethodDefinition Method, CilInstruction[] Call, CilInstruction[] Cleanup) Create(bool fieldArgument = false)
    {
        var module = new ModuleDefinition("finally.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var owner = new TypeDefinition("Generated", "Finally", AType.Public | AType.Abstract | AType.Sealed, module.CorLibTypeFactory.Object.Type); module.TopLevelTypes.Add(owner);
        var importer = module.DefaultImporter;
        var method = new MethodDefinition("Run", AMethod.Public | AMethod.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [importer.ImportTypeSignature(typeof(Action)),
                importer.ImportTypeSignature(fieldArgument ? typeof(FinallyObserver) : typeof(Action)), importer.ImportTypeSignature(typeof(FinallyObserver))]));
        owner.Methods.Add(method); method.CilMethodBody = new CilMethodBody { InitializeLocals = true };
        var instructions = method.CilMethodBody.Instructions;
        // Equal opcodes/operands at earlier positions must not alias this call's source objects.
        instructions.Add(CilOpCodes.Ldarg_1); instructions.Add(CilOpCodes.Pop);
        instructions.Add(CilOpCodes.Ldarg_2); instructions.Add(CilOpCodes.Pop);
        instructions.Add(CilOpCodes.Ldarg_0);
        instructions.Add(CilOpCodes.Callvirt, importer.ImportMethod(typeof(Action).GetMethod("Invoke")!));
        var call = fieldArgument
            ? new[] { new CilInstruction(CilOpCodes.Ldarg_1), new CilInstruction(CilOpCodes.Ldfld, importer.ImportField(typeof(FinallyObserver).GetField("Callback")!)),
                new CilInstruction(CilOpCodes.Callvirt, importer.ImportMethod(typeof(Action).GetMethod("Invoke")!)) }
            : new[] { new CilInstruction(CilOpCodes.Ldarg_1), new CilInstruction(CilOpCodes.Callvirt, importer.ImportMethod(typeof(Action).GetMethod("Invoke")!)) };
        var cleanup = new[] { new CilInstruction(CilOpCodes.Ldarg_2), new CilInstruction(CilOpCodes.Ldc_I4_0),
            new CilInstruction(CilOpCodes.Stfld, importer.ImportField(typeof(FinallyObserver).GetField("Value")!)) };
        foreach (var i in call.Concat(cleanup)) instructions.Add(i);
        instructions.Add(CilOpCodes.Ret);
        return (module, method, call, cleanup);
    }

    private static MethodInfo Compile(bool fieldArgument = false)
    {
        var f = Create(fieldArgument);
        Assert.That(CilCallFinally.TryApply(f.Method.CilMethodBody!, f.Call, f.Cleanup, f.Module.DefaultImporter.ImportTypeSignature(typeof(Action))), Is.True);
        Assert.That(f.Cleanup.All(i => i.OpCode == CilOpCodes.Nop), Is.True, "Preserve old labels and source identities.");
        Assert.That(f.Method.CilMethodBody!.ExceptionHandlers.Single().HandlerType, Is.EqualTo(CilExceptionHandlerType.Finally));
        f.Method.CilMethodBody.MaxStack = f.Method.CilMethodBody.ComputeMaxStack();
        var assembly = new AssemblyDefinition("Finally" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0)); assembly.Modules.Add(f.Module);
        using var stream = new MemoryStream(); f.Module.Write(stream);
        return Assembly.Load(stream.ToArray()).GetType("Generated.Finally")!.GetMethod("Run")!;
    }

    [Test] public void CleanupRunsOnNormalReturnAndOriginalExceptionPropagation()
    {
        var run = Compile(); var observer = new FinallyObserver(); var invoked = 0;
        run.Invoke(null, [new Action(() => { }), new Action(() => invoked++), observer]);
        Assert.That(invoked, Is.EqualTo(1)); Assert.That(observer.Value, Is.Zero);
        observer.Value = 7; var original = new InvalidOperationException("original");
        var error = Assert.Throws<TargetInvocationException>(() => run.Invoke(null,
            [new Action(() => { }), new Action(() => ThrowOriginal(original)), observer]));
        Assert.That(error!.InnerException, Is.SameAs(original)); Assert.That(observer.Value, Is.Zero);
        Assert.That(original.StackTrace, Does.Contain(nameof(ThrowOriginal)));
    }

    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    private static void ThrowOriginal(Exception error) => throw error;

    [Test] public void EarlierCallsAndArgumentEvaluationRemainOutsideTheProtectedRange()
    {
        var run = Compile(); var observer = new FinallyObserver();
        Assert.Throws<TargetInvocationException>(() => run.Invoke(null,
            [new Action(() => throw new InvalidOperationException()), new Action(() => { }), observer]));
        Assert.That(observer.Value, Is.EqualTo(7));
        run = Compile(true);
        var error = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [new Action(() => { }), null, observer]));
        Assert.That(error!.InnerException, Is.TypeOf<NullReferenceException>()); Assert.That(observer.Value, Is.EqualTo(7));
        error = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [new Action(() => { }), new FinallyObserver(), observer]));
        Assert.That(error!.InnerException, Is.TypeOf<NullReferenceException>()); Assert.That(observer.Value, Is.Zero);
    }

    [Test] public void RejectsAlternateCleanupEntryWithoutMutatingBody()
    {
        var f = Create(); var body = f.Method.CilMethodBody!;
        body.Instructions.Insert(0, new CilInstruction(CilOpCodes.Br, new CilInstructionLabel(f.Cleanup[0])));
        var before = body.Instructions.ToArray();
        Assert.That(CilCallFinally.TryApply(body, f.Call, f.Cleanup, f.Module.DefaultImporter.ImportTypeSignature(typeof(Action))), Is.False);
        Assert.That(body.ExceptionHandlers, Is.Empty); Assert.That(body.Instructions, Is.EqualTo(before));
        Assert.That(f.Cleanup[^1].OpCode, Is.EqualTo(CilOpCodes.Stfld));
    }

    [Test] public void RejectsUnbalancedCallGroupAndExistingHandler()
    {
        var f = Create(); var body = f.Method.CilMethodBody!;
        Assert.That(CilCallFinally.TryApply(body, f.Call.Skip(1).ToArray(), f.Cleanup, f.Module.DefaultImporter.ImportTypeSignature(typeof(Action))), Is.False);
        body.ExceptionHandlers.Add(new CilExceptionHandler { HandlerType = CilExceptionHandlerType.Finally });
        Assert.That(CilCallFinally.TryApply(body, f.Call, f.Cleanup, f.Module.DefaultImporter.ImportTypeSignature(typeof(Action))), Is.False);
        Assert.That(f.Cleanup[^1].OpCode, Is.EqualTo(CilOpCodes.Stfld));
    }

    [TestCase("intervening-write")]
    [TestCase("carried-value")]
    [TestCase("padding-entry")]
    [TestCase("inconsistent-merge")]
    public void RejectsReorderingOrStackLossBeforeAnyMutation(string scenario)
    {
        var f = Create(); var body = f.Method.CilMethodBody!; var code = body.Instructions;
        var cleanAt = code.Select((i, n) => (i, n)).Single(x => ReferenceEquals(x.i, f.Cleanup[0])).n;
        if (scenario == "intervening-write")
        {
            // A balanced, observable write between the call and original cleanup.
            code.Insert(cleanAt++, new CilInstruction(CilOpCodes.Ldarg_2));
            code.Insert(cleanAt++, new CilInstruction(CilOpCodes.Ldc_I4_1));
            code.Insert(cleanAt, new CilInstruction(CilOpCodes.Stfld, f.Cleanup[^1].Operand));
        }
        else if (scenario == "carried-value")
        {
            code.Insert(0, new CilInstruction(CilOpCodes.Ldc_I4_7));
            code.Insert(code.Count - 1, new CilInstruction(CilOpCodes.Pop));
            // This original method has valid IL, but leave would discard the saved value.
            Assert.That(body.ComputeMaxStack(), Is.GreaterThan(0));
        }
        else if (scenario == "padding-entry")
        {
            var padding = new CilInstruction(CilOpCodes.Nop); code.Insert(cleanAt, padding);
            code.Insert(0, new CilInstruction(CilOpCodes.Br, new CilInstructionLabel(padding)));
        }
        else
        {
            // The two paths enter the same call group at different stack heights.
            code.Insert(0, new CilInstruction(CilOpCodes.Ldc_I4_1));
            code.Insert(1, new CilInstruction(CilOpCodes.Brtrue, new CilInstructionLabel(f.Call[0])));
            code.Insert(2, new CilInstruction(CilOpCodes.Ldc_I4_7));
        }
        var before = code.ToArray(); var locals = body.LocalVariables.Count;
        Assert.That(CilCallFinally.TryApply(body, f.Call, f.Cleanup,
            f.Module.DefaultImporter.ImportTypeSignature(typeof(Action))), Is.False);
        Assert.That(code.Count, Is.EqualTo(before.Length));
        Assert.That(code.Select((i, n) => ReferenceEquals(i, before[n])).All(x => x), Is.True);
        Assert.That(body.LocalVariables.Count, Is.EqualTo(locals));
        Assert.That(body.ExceptionHandlers, Is.Empty);
        Assert.That(f.Cleanup[^1].OpCode, Is.EqualTo(CilOpCodes.Stfld));
    }

    [Test] public void AcceptsEmptyStackMergeAndUnreferencedPadding()
    {
        var f = Create(); var body = f.Method.CilMethodBody!; var code = body.Instructions;
        code.Insert(0, new CilInstruction(CilOpCodes.Ldc_I4_0));
        code.Insert(1, new CilInstruction(CilOpCodes.Brtrue, new CilInstructionLabel(f.Call[0])));
        var cleanAt = code.Select((i, n) => (i, n)).Single(x => ReferenceEquals(x.i, f.Cleanup[0])).n;
        code.Insert(cleanAt, new CilInstruction(CilOpCodes.Nop));
        Assert.That(CilCallFinally.TryApply(body, f.Call, f.Cleanup,
            f.Module.DefaultImporter.ImportTypeSignature(typeof(Action))), Is.True);
        Assert.That(body.ComputeMaxStack(), Is.GreaterThan(0));
    }
}
