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
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using AField = AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes;
using AMethod = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using AType = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;

namespace Cpp2IL.Core.Tests.Analysis;

[NonParallelizable]
public class PrivateFrameReferenceProofTests
{
    private ApplicationAnalysisContext _app = null!;
    [SetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private sealed class Fixture
    {
        internal MethodAnalysisContext Method = null!;
        internal LocalVariable Root = null!, Address = null!, Saved = null!, Reloaded = null!, Result = null!, Flag = null!;
        internal Instruction Take = null!, Save = null!, Capture = null!, Enter = null!, Work = null!, Cleanup = null!, Reload = null!, Read = null!, Exit = null!, Return = null!;
        internal Block Prefix = null!, Protected = null!, CleanupBlock = null!, ExitBlock = null!;
        internal FieldReference Source = null!;
        internal ModuleDefinition Module = null!;
        internal MethodDefinition Definition = null!;
        internal FieldDefinition SourceField = null!;
        internal Dictionary<Instruction, List<CilInstruction>> Generated = [];
        internal MonitorFinallyProof Native => new(Enter.Address, Cleanup.Address, Exit.Address, Return.Address, 0x2000, -16, -32);
        internal PrivateFrameReferenceCapture? Prove() => PrivateFrameReferenceProof.Find(Method, Enter, Cleanup, Exit, Result,
            new PrivateFrameAddressUse(Enter, Flag, 1));
        internal bool Apply() => Arm64MonitorFinally.TryApplyManaged(Method, Definition, Generated, Native);
    }

    private static LocalVariable L(string name, TypeAnalysisContext type, string? register = null, int version = 1)
        => new(name, new Register(null, register ?? name, version), type);
    private static Instruction Copy(LocalVariable destination, IOperand source, int bytes = 0)
        => new(-1, OpCode.Move, destination, source)
        {
            IntegerMoveWidth = bytes == 0 ? 64 : 0,
            MemoryAccessSize = bytes,
            NativeMemoryAccess = bytes == 0 ? null : new(bytes, bytes * 8, false, false, false)
        };
    private static void Edge(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }

    private Fixture Create()
    {
        var f = new Fixture(); var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "SavedReference", t.SystemObjectType, TypeAttributes.Public);
        f.Method = owner.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static);
        f.Method.ParameterLocals = [];
        var monitor = new InjectedTypeAnalysisContext(owner.DeclaringAssembly, "System.Threading", "Monitor", t.SystemObjectType, TypeAttributes.Public);
        var enter = monitor.InjectMethodContext("Enter", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static,
            t.SystemObjectType, new ByRefTypeAnalysisContext(t.SystemBooleanType));
        var exit = monitor.InjectMethodContext("Exit", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, t.SystemObjectType);
        var work = owner.InjectMethodContext("Work", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static);
        var field = owner.InjectFieldContext("Gate", t.SystemObjectType, FieldAttributes.Public | FieldAttributes.Static);
        f.Source = new(field, L("metadataOwner", owner), 0);
        f.Root = L("captured", t.SystemObjectType, "stack_-18");
        f.Address = L("address", new ByRefTypeAnalysisContext(t.SystemObjectType));
        f.Saved = L("saved", new ByRefTypeAnalysisContext(t.SystemObjectType), "stack_-30");
        f.Reloaded = L("reloaded", new ByRefTypeAnalysisContext(t.SystemObjectType));
        f.Result = L("result", t.SystemObjectType);
        f.Flag = L("flag", t.SystemBooleanType, "stack_-24");
        var flagRead = L("flagRead", t.SystemBooleanType);
        var skip = L("skip", t.SystemBooleanType);
        var initialize = Copy(f.Flag, new Immediate(0), 1);
        f.Take = Copy(f.Address, new AddressOf(f.Root));
        f.Save = Copy(f.Saved, f.Address, 8);
        f.Capture = Copy(f.Root, f.Source, 8);
        f.Enter = new(-1, OpCode.CallVoid, enter, f.Source, new AddressOf(f.Flag)) { CallArgumentLayout = CallArgumentLayout.Signature };
        f.Work = new(-1, OpCode.CallVoid, work) { CallArgumentLayout = CallArgumentLayout.Signature };
        f.Cleanup = Copy(flagRead, f.Flag, 1);
        f.Reload = Copy(f.Reloaded, f.Saved, 8);
        f.Read = Copy(f.Result, new MemoryOperand(f.Reloaded), 8);
        f.Exit = new(-1, OpCode.CallVoid, exit, f.Result) { CallArgumentLayout = CallArgumentLayout.Signature };
        f.Return = new(-1, OpCode.Return);
        var finish = new Block { Instructions = [f.Return] };
        var condition = new Instruction(-1, OpCode.CheckEqual, skip, flagRead, new Immediate(0));
        var branch = new Instruction(-1, OpCode.ConditionalJump, finish, skip);
        f.Prefix = new() { Instructions = [initialize, f.Take, f.Save, f.Capture, f.Enter] };
        f.Protected = new() { Instructions = [f.Work] };
        f.CleanupBlock = new() { Instructions = [f.Cleanup, condition, branch] };
        f.ExitBlock = new() { Instructions = [f.Reload, f.Read, f.Exit] };
        var graph = f.Method.ControlFlowGraph = new([]);
        graph.EntryBlock.Successors.Clear(); graph.ExitBlock.Predecessors.Clear();
        graph.Blocks = [graph.EntryBlock, f.Prefix, f.Protected, f.CleanupBlock, f.ExitBlock, finish, graph.ExitBlock];
        Edge(graph.EntryBlock, f.Prefix); Edge(f.Prefix, f.Protected); Edge(f.Protected, f.CleanupBlock);
        Edge(f.CleanupBlock, f.ExitBlock); Edge(f.CleanupBlock, finish); Edge(f.ExitBlock, finish); Edge(finish, graph.ExitBlock);
        var number = 0;
        foreach (var block in graph.Blocks)
        {
            block.ID = number++;
            block.CalculateBlockType();
        }
        number = 0;
        foreach (var instruction in graph.Blocks.SelectMany(b => b.Instructions))
        {
            instruction.Index = number; instruction.Address = 0x1000UL + (ulong)number++ * 4;
        }
        f.Method.Locals = graph.Instructions.SelectMany(i => i.Operands.SelectMany(OperandLocals.Read)).Distinct().ToList();

        f.Module = new("private-reference.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var emittedOwner = new TypeDefinition("Generated", "SavedReference", AType.Public | AType.Abstract | AType.Sealed, f.Module.CorLibTypeFactory.Object.Type);
        f.Module.TopLevelTypes.Add(emittedOwner);
        var factory = f.Module.CorLibTypeFactory; var importer = f.Module.DefaultImporter;
        f.SourceField = new("Gate", AField.Public | AField.Static, new FieldSignature(factory.Object));
        emittedOwner.Fields.Add(f.SourceField);
        f.Definition = new("Run", AMethod.Public | AMethod.Static,
            MethodSignature.CreateStatic(factory.Void, [importer.ImportTypeSignature(typeof(Action))]));
        emittedOwner.Methods.Add(f.Definition); f.Definition.CilMethodBody = new() { InitializeLocals = true };
        var body = f.Definition.CilMethodBody;
        var captured = new CilLocalVariable(factory.Object);
        var address = new CilLocalVariable(new ByReferenceTypeSignature(factory.Object));
        var saved = new CilLocalVariable(new ByReferenceTypeSignature(factory.Object));
        var reloaded = new CilLocalVariable(new ByReferenceTypeSignature(factory.Object));
        var result = new CilLocalVariable(factory.Object);
        var flag = new CilLocalVariable(factory.Boolean); var tested = new CilLocalVariable(factory.Boolean);
        var skipLocal = new CilLocalVariable(factory.Boolean);
        body.LocalVariables.Add(captured); body.LocalVariables.Add(address); body.LocalVariables.Add(saved);
        body.LocalVariables.Add(reloaded); body.LocalVariables.Add(result); body.LocalVariables.Add(flag); body.LocalVariables.Add(tested);
        body.LocalVariables.Add(skipLocal);
        var ret = new CilInstruction(CilOpCodes.Ret);
        void Emit(Instruction instruction, params CilInstruction[] code)
        {
            f.Generated.Add(instruction, code.ToList()); body.Instructions.AddRange(code);
        }
        Emit(initialize, new(CilOpCodes.Ldc_I4_0), new(CilOpCodes.Stloc, flag));
        Emit(f.Take, new(CilOpCodes.Ldloca, captured), new(CilOpCodes.Stloc, address));
        Emit(f.Save, new(CilOpCodes.Ldloc, address), new(CilOpCodes.Stloc, saved));
        Emit(f.Capture, new(CilOpCodes.Ldsfld, f.SourceField), new(CilOpCodes.Stloc, captured));
        Emit(f.Enter, new(CilOpCodes.Ldsfld, f.SourceField), new(CilOpCodes.Ldloca, flag),
            new(CilOpCodes.Call, importer.ImportMethod(typeof(Monitor).GetMethod("Enter", [typeof(object), typeof(bool).MakeByRefType()])!)));
        Emit(f.Work, new(CilOpCodes.Ldarg_0), new(CilOpCodes.Callvirt, importer.ImportMethod(typeof(Action).GetMethod("Invoke")!)));
        Emit(f.Cleanup, new(CilOpCodes.Ldloc, flag), new(CilOpCodes.Stloc, tested));
        Emit(condition, new(CilOpCodes.Ldloc, tested), new(CilOpCodes.Ldc_I4_0), new(CilOpCodes.Ceq), new(CilOpCodes.Stloc, skipLocal));
        Emit(branch, new(CilOpCodes.Ldloc, skipLocal), new(CilOpCodes.Brtrue, new CilInstructionLabel(ret)));
        Emit(f.Reload, new(CilOpCodes.Ldloc, saved), new(CilOpCodes.Stloc, reloaded));
        Emit(f.Read, new(CilOpCodes.Ldloc, reloaded), new(CilOpCodes.Ldind_Ref), new(CilOpCodes.Stloc, result));
        Emit(f.Exit, new(CilOpCodes.Ldloc, result), new(CilOpCodes.Call, importer.ImportMethod(typeof(Monitor).GetMethod("Exit", [typeof(object)])!)));
        Emit(f.Return, ret);
        return f;
    }

    [Test]
    public void ResolvesSavedFrameReferenceAcrossManagedCallsWithoutRewritingEvidence()
    {
        var f = Create(); var before = f.Method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray();
        var proof = f.Prove();
        Assert.That(proof, Is.Not.Null);
        Assert.That(proof!.Storage, Is.SameAs(f.Root)); Assert.That(proof.Capture, Is.SameAs(f.Capture));
        Assert.That(f.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }

    [TestCase(false)] [TestCase(true)]
    public void FinallyReleasesOriginallyCapturedObjectWhenProtectedCallChangesSourceField(bool throws)
    {
        var f = Create(); var originalCil = f.Definition.CilMethodBody!.Instructions.ToArray();
        var originalIsil = f.Method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(f.Apply(), Is.True);
        Assert.That(f.Definition.CilMethodBody.ExceptionHandlers.Single().HandlerType, Is.EqualTo(CilExceptionHandlerType.Finally));
        Assert.That(originalCil.All(i => f.Definition.CilMethodBody.Instructions.Count(j => ReferenceEquals(i, j)) == 1), Is.True);
        Assert.That(f.Generated[f.Read].Any(i => i.OpCode == CilOpCodes.Ldind_Ref), Is.True, "Retain the proved cleanup reload.");
        Assert.That(f.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(originalIsil));
        var (run, field) = Compile(f); var original = new object(); var replacement = new object(); var error = new ApplicationException("body");
        field.SetValue(null, original);
        Action work = () =>
        {
            Assert.That(Monitor.IsEntered(original), Is.True);
            field.SetValue(null, replacement);
            GC.Collect(); GC.WaitForPendingFinalizers(); GC.Collect();
            if (throws) throw error;
        };
        try
        {
            if (throws)
                Assert.That(Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [work]))!.InnerException, Is.SameAs(error));
            else run.Invoke(null, [work]);
            Assert.That(field.GetValue(null), Is.SameAs(replacement));
            Assert.That(Monitor.IsEntered(original), Is.False);
            Assert.That(Monitor.IsEntered(replacement), Is.False);
        }
        finally { if (Monitor.IsEntered(original)) Monitor.Exit(original); }
    }

    [TestCase(false)] [TestCase(true)]
    public void DirectContractUsesCapturedReceiverForEnterAndExit(bool throws)
    {
        var f = Create();
        foreach (var instruction in new[] { f.Take, f.Save, f.Reload, f.Read })
        {
            foreach (var block in f.Method.ControlFlowGraph!.Blocks) block.Instructions.Remove(instruction);
            foreach (var cil in f.Generated[instruction]) f.Definition.CilMethodBody!.Instructions.Remove(cil);
            f.Generated.Remove(instruction);
        }
        f.Exit.SetOperand(1, f.Root);
        f.Generated[f.Exit][0].Operand = f.Definition.CilMethodBody!.LocalVariables[0];
        Assert.That(Arm64MonitorFinally.TryApplyManaged(f.Method, f.Definition, f.Generated,
            f.Native with { CompleteNativeContract = true }), Is.True);
        Assert.That(f.Generated[f.Enter][0].Operand, Is.SameAs(f.Generated[f.Exit][0].Operand));
        var (run, field) = Compile(f);
        var original = new object(); var replacement = new object(); var error = new ApplicationException("body");
        field.SetValue(null, original);
        Action work = () =>
        {
            Assert.That(Monitor.IsEntered(original), Is.True);
            field.SetValue(null, replacement);
            if (throws) throw error;
        };
        try
        {
            if (throws) Assert.That(Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [work]))!.InnerException, Is.SameAs(error));
            else run.Invoke(null, [work]);
            Assert.That(Monitor.IsEntered(original), Is.False);
            Assert.That(Monitor.IsEntered(replacement), Is.False);
        }
        finally { if (Monitor.IsEntered(original)) Monitor.Exit(original); }
    }

    [Test]
    public void DirectContractRejectsReceiverOnlyLoadedInsideCleanup()
    {
        var f = Create();
        Assert.That(Arm64MonitorFinally.TryApplyManaged(f.Method, f.Definition, f.Generated,
            f.Native with { CompleteNativeContract = true }), Is.False);
        Assert.That(f.Definition.CilMethodBody!.ExceptionHandlers, Is.Empty);
    }

    [Test]
    public void FailureInEnterUsesAlreadyInitializedSavedPointerAndFalseFlag()
    {
        var f = Create(); Assert.That(f.Apply(), Is.True);
        var (run, _) = Compile(f); var called = false;
        var error = Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [new Action(() => called = true)]));
        Assert.That(error!.InnerException, Is.TypeOf<ArgumentNullException>()); Assert.That(called, Is.False);
    }

    private static (MethodInfo Run, FieldInfo Field) Compile(Fixture f)
    {
        f.Definition.CilMethodBody!.MaxStack = f.Definition.CilMethodBody.ComputeMaxStack();
        var assembly = new AssemblyDefinition("SavedReference" + Guid.NewGuid().ToString("N"), new Version(1, 0));
        assembly.Modules.Add(f.Module);
        using var stream = new MemoryStream(); f.Module.Write(stream);
        var type = Assembly.Load(stream.ToArray()).GetType("Generated.SavedReference")!;
        return (type.GetMethod("Run")!, type.GetField("Gate")!);
    }

    [TestCase("object-call")] [TestCase("pointer-call")] [TestCase("pointer-return")]
    [TestCase("pointer-address")] [TestCase("field-store")] [TestCase("unknown-store")]
    [TestCase("overwrite-object")] [TestCase("overwrite-address")] [TestCase("phi")]
    [TestCase("other-version")] [TestCase("overlapping-byte")] [TestCase("unknown-effect")]
    [TestCase("aggregate-overwrite")] [TestCase("implicit-overwrite")]
    [TestCase("implicit-register-overwrite")] [TestCase("wide-byte-store")]
    public void RejectsEscapesAmbiguousDefinitionsAndPhysicalOverwrites(string reason)
    {
        var f = Create(); var t = _app.SystemTypes;
        Instruction extra = reason switch
        {
            "object-call" => new(-1, OpCode.CallVoid, f.Work.Operands[0], new AddressOf(f.Root)),
            "pointer-call" => new(-1, OpCode.CallVoid, f.Work.Operands[0], f.Saved),
            "pointer-return" => new(-1, OpCode.Return, f.Saved),
            "pointer-address" => Copy(L("doubleRef", new ByRefTypeAnalysisContext(f.Saved.Type!)), new AddressOf(f.Saved)),
            "field-store" => new(-1, OpCode.Move, f.Source, f.Saved),
            "unknown-store" => new(-1, OpCode.Move, new MemoryOperand(L("raw", t.SystemIntPtrType)), new Immediate(0)),
            "overwrite-object" => Copy(f.Root, f.Source, 8),
            "overwrite-address" => Copy(f.Saved, f.Address, 8),
            "phi" => new(-1, OpCode.Phi, f.Saved, f.Address, f.Address),
            "other-version" => Copy(L("newLifetime", t.SystemObjectType, "stack_-18", 2), f.Source, 8),
            "overlapping-byte" => Copy(L("byteWrite", t.SystemByteType, "stack_-17"), new Immediate(0), 1),
            "aggregate-overwrite" => new(-1, OpCode.Move, L("aggregate", t.SystemInt64Type), new Immediate(0))
                { AggregateFrameDefinitions = [f.Root.Register.Copy(9)], AggregateStoreSize = 8 },
            "implicit-overwrite" => new(-1, OpCode.Nop) { ImplicitDefinition = f.Saved.Register.Copy(9) },
            "implicit-register-overwrite" => new(-1, OpCode.Nop) { ImplicitDefinition = f.Reloaded.Register.Copy(9) },
            "wide-byte-store" => Copy(L("byteBeforeSaved", t.SystemByteType, "stack_-31"), new Immediate(0), 8),
            _ => new(-1, OpCode.NotImplemented, new StringLiteral("unknown effect"))
        };
        extra.CallArgumentLayout = CallArgumentLayout.Signature;
        f.Protected.Instructions.Add(extra);
        var before = f.Definition.CilMethodBody!.Instructions.ToArray();
        Assert.That(f.Prove(), Is.Null); Assert.That(f.Apply(), Is.False);
        Assert.That(f.Definition.CilMethodBody.ExceptionHandlers, Is.Empty);
        Assert.That(f.Definition.CilMethodBody.Instructions, Is.EqualTo(before));
    }

    [TestCase("read-width")] [TestCase("copy-width")] [TestCase("ordered")]
    [TestCase("offset")] [TestCase("index")] [TestCase("numeric-pointer")]
    [TestCase("wrong-pointee")] [TestCase("body-only-pointer")]
    [TestCase("arithmetic-evidence")] [TestCase("aggregate-evidence")]
    public void RejectsIncompleteTypedOrExceptionalAvailabilityEvidence(string reason)
    {
        var f = Create();
        switch (reason)
        {
            case "read-width": f.Read.MemoryAccessSize = 4; f.Read.NativeMemoryAccess = new(4, 32, false, false, false); break;
            case "copy-width": f.Save.IntegerMoveWidth = 32; break;
            case "ordered": f.Read.NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "offset": f.Read.SetOperand(1, new MemoryOperand(f.Reloaded, addend: 8)); break;
            case "index": f.Read.SetOperand(1, new MemoryOperand(f.Reloaded, new Immediate(0))); break;
            case "numeric-pointer": f.Saved.Type = _app.SystemTypes.SystemInt64Type; break;
            case "wrong-pointee": f.Saved.Type = new ByRefTypeAnalysisContext(_app.SystemTypes.SystemStringType); break;
            case "body-only-pointer": f.Prefix.Instructions.Remove(f.Save); f.Protected.Instructions.Insert(0, f.Save); break;
            case "arithmetic-evidence": f.Take.IntegerArithmeticWidth = 32; break;
            case "aggregate-evidence": f.Save.PreserveAggregateLanes = true; break;
        }
        Assert.That(f.Prove(), Is.Null); Assert.That(f.Apply(), Is.False);
    }

    [Test]
    public void AFieldWriteBeforeEnterInvalidatesTheOwnerEqualityProof()
    {
        var f = Create();
        f.Prefix.Instructions.Insert(f.Prefix.Instructions.IndexOf(f.Enter), new(-1, OpCode.Move, f.Source, new Immediate(0)));
        Assert.That(f.Prove(), Is.Not.Null, "The private cell still contains its old object.");
        Assert.That(f.Apply(), Is.False, "Enter would now read a different field value.");
    }

    [TestCase(false)] [TestCase(true)]
    public void AnotherFrameAddressCannotReachCapturedStorageThroughArithmeticOrAnUnboundedCall(bool arithmetic)
    {
        var f = Create(); var t = _app.SystemTypes;
        var other = L("other", t.SystemInt64Type, "stack_-48");
        var pointer = L("unbounded", t.SystemIntPtrType);
        f.Protected.Instructions.Add(arithmetic
            ? new(-1, OpCode.Add, pointer, new AddressOf(other), new Immediate(0x30)) { IntegerArithmeticWidth = 64 }
            : Copy(pointer, new AddressOf(other)));
        f.Protected.Instructions.Add(new(-1, OpCode.CallVoid, f.Work.Operands[0], pointer)
            { CallArgumentLayout = CallArgumentLayout.Signature });
        Assert.That(f.Prove(), Is.Null); Assert.That(f.Apply(), Is.False);
    }
}
