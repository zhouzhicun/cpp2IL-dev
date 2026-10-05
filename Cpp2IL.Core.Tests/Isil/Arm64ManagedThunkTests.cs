using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Tests.Analysis;
using Cpp2IL.Core.Utils;
using Disarm;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Isil;

public class Arm64ManagedThunkTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private InjectedTypeAnalysisContext Owner() => new(_app.Assemblies.First(), "Tests",
        "ManagedThunk" + Guid.NewGuid().ToString("N"), _app.SystemTypes.SystemObjectType, TypeAttributes.Public);

    private MethodAnalysisContext Callee(bool generic = false)
    {
        var owner = Owner();
        if (generic) owner.GenericParameters.Add(new("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, 0, owner));
        var method = owner.InjectMethodContext("Decode", _app.SystemTypes.SystemStringType, MethodAttributes.Public | MethodAttributes.Static,
            new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemByteType), _app.SystemTypes.SystemInt32Type,
            _app.SystemTypes.SystemInt32Type, _app.SystemTypes.SystemInt32Type, _app.SystemTypes.SystemInt32Type);
        return generic ? new ConcreteGenericMethodAnalysisContext(method, [_app.SystemTypes.SystemObjectType], []) : method;
    }

    private static uint Branch(ulong from, ulong to) => 0x14000000U | (unchecked((uint)((long)to - (long)from)) >> 2 & 0x03FFFFFFU);

    private static Arm64ManagedThunkResolver.Entry Entry(ulong start, uint word, ulong size = 4)
    {
        var frame = new ElfUnwindIndex.Frame(start + 0x10000, start, start + size, 0, [], null);
        var boundary = new Arm64FunctionBoundaryProber.Boundary(start, start + size, 0, 0,
            Arm64FunctionBoundaryProber.BoundaryCutReason.UnwindCoverage) { Unwind = frame };
        return new(boundary, word);
    }

    private static Arm64ManagedThunkResolver.Proof? Resolve(MethodAnalysisContext method,
        Dictionary<ulong, Arm64ManagedThunkResolver.Entry>? entries = null,
        Func<ulong, IReadOnlyList<MethodAnalysisContext>>? metadata = null)
    {
        entries ??= new() { [0x1000] = Entry(0x1000, Branch(0x1000, 0x3000)), [0x3000] = Entry(0x3000, 0xD65F03C0) };
        return Arm64ManagedThunkResolver.Resolve(0x1000, a => entries.GetValueOrDefault(a),
            metadata ?? (a => a == 0x3000 ? [method] : Array.Empty<MethodAnalysisContext>()));
    }

    [TestCase(false)] [TestCase(true)]
    public void StandaloneSingleBranchSuppliesUniqueClosedPrototype(bool generic)
    {
        var target = Callee(generic);
        var proof = Resolve(target);
        Assert.That(proof, Is.Not.Null);
        Assert.That(proof!.Method, Is.SameAs(target));
        Assert.That(proof.Destination, Is.EqualTo(0x3000UL));
        Assert.That(proof.Links.Single().Entry.Boundary.Length, Is.EqualTo(4), "a 32-byte clone threshold is inapplicable to a complete tail thunk");
    }

    [Test]
    public void BranchChainCanRunForwardAndBackward()
    {
        var proof = Resolve(Callee(), new()
        {
            [0x1000] = Entry(0x1000, Branch(0x1000, 0x4000)),
            [0x4000] = Entry(0x4000, Branch(0x4000, 0x3000)),
            [0x3000] = Entry(0x3000, 0xD65F03C0)
        });
        Assert.That(proof!.Links.Select(l => l.Address), Is.EqualTo(new ulong[] { 0x1000, 0x4000 }));
    }

    [TestCase(0x10000000UL, 0x15FFFFFFU, 0x17FFFFFCUL)] // largest positive imm26
    [TestCase(0x10000000UL, 0x16000000U, 0x08000000UL)] // most negative imm26
    [TestCase(0x1000UL, 0x17FFFFFFU, 0xFFCUL)]
    [TestCase(0x1000UL, 0x14000001U, 0x1004UL)]
    public void BranchUsesSignedInstructionRelativeDisplacement(ulong pc, uint word, ulong expected)
    {
        Assert.That(Arm64ManagedThunkResolver.TryBranchTarget(pc, word, out var target), Is.True);
        Assert.That(target, Is.EqualTo(expected));
        Assert.That(Disassembler.Disassemble(BitConverter.GetBytes(word), pc).Single().BranchTarget, Is.EqualTo(expected));
    }

    [TestCase(0xFFFFFFFFFFFFFFFCUL, 0x14000001U)]
    [TestCase(0UL, 0x17FFFFFFU)]
    [TestCase(0x1001UL, 0x14000001U)]
    public void OverflowUnderflowAndUnalignedInstructionReject(ulong pc, uint word)
        => Assert.That(Arm64ManagedThunkResolver.TryBranchTarget(pc, word, out _), Is.False);

    [TestCase(0x94000800U)] // BL changes LR
    [TestCase(0x54010000U)] // B.EQ depends on flags
    [TestCase(0xB4010000U)] // CBZ
    [TestCase(0xD61F0000U)] // BR X0 lacks a proved target
    [TestCase(0xAA0103E0U)] // MOV X0,X1 changes the argument contract
    [TestCase(0xF9000001U)] // STR X1,[X0] has a side effect
    [TestCase(0xD503201FU)] // NOP is not a complete thunk
    public void OnlyUnconditionalImmediateTailBranchPreservesThePrototype(uint word)
        => Assert.That(Resolve(Callee(), new() { [0x1000] = Entry(0x1000, word), [0x3000] = Entry(0x3000, 0xD65F03C0) }), Is.Null);

    [TestCase("long-frame")] [TestCase("interior")] [TestCase("fallback-boundary")]
    [TestCase("no-fde")] [TestCase("overlap")] [TestCase("lsda")] [TestCase("interior-metadata")]
    public void IncompleteOrConflictingFunctionExtentCannotBorrowNearbyCode(string kind)
    {
        var entry = Entry(0x1000, Branch(0x1000, 0x3000));
        var b = entry.Boundary;
        entry = kind switch
        {
            "long-frame" => Entry(0x1000, entry.FirstWord, 8),
            "interior" => entry with { Boundary = b with { Unwind = b.Unwind! with { Start = 0xFFC } } },
            "fallback-boundary" => entry with { Boundary = b with { Reason = Arm64FunctionBoundaryProber.BoundaryCutReason.Reachability } },
            "no-fde" => entry with { Boundary = b with { Unwind = null } },
            "overlap" => entry with { Boundary = b with { UnwindIssue = "overlapping FDE coverage" } },
            "lsda" => entry with { Boundary = b with { Unwind = b.Unwind! with { Lsda = 0x5000 } } },
            "interior-metadata" => Entry(0x1000, entry.FirstWord, 8) with { Boundary = b with { End = 0x1008, NextKnownStart = 0x1004, Unwind = b.Unwind! with { End = 0x1008 } } },
            _ => throw new ArgumentException(kind)
        };
        Assert.That(Resolve(Callee(), new() { [0x1000] = entry, [0x3000] = Entry(0x3000, 0xD65F03C0) }), Is.Null);
    }

    [Test]
    public void CyclesAndUnboundedBranchChainsReject()
    {
        Assert.That(Resolve(Callee(), new() { [0x1000] = Entry(0x1000, Branch(0x1000, 0x2000)), [0x2000] = Entry(0x2000, Branch(0x2000, 0x1000)) }), Is.Null);
        var entries = Enumerable.Range(0, 20).ToDictionary(i => 0x1000UL + (ulong)i * 4,
            i => Entry(0x1000UL + (ulong)i * 4, 0x14000001U));
        Assert.That(Resolve(Callee(), entries), Is.Null);
    }

    [TestCase("ambiguous")] [TestCase("missing")] [TestCase("interior")]
    [TestCase("entry-detour")] [TestCase("register-detour")]
    public void TerminalMetadataAndBoundaryMustIndependentlyIdentifyOneFunction(string kind)
    {
        var target = Callee(); var entry = Entry(0x3000, 0xD65F03C0);
        if (kind == "interior") entry = entry with { Boundary = entry.Boundary with { Unwind = entry.Boundary.Unwind! with { Start = 0x2FFC } } };
        if (kind == "entry-detour") entry = Entry(0x3000, Branch(0x3000, 0x5000), 104);
        if (kind == "register-detour") entry = Entry(0x3000, 0xD61F0200, 104);
        Assert.That(Resolve(target, new() { [0x1000] = Entry(0x1000, Branch(0x1000, 0x3000)), [0x3000] = entry },
            a => a != 0x3000 || kind == "missing" ? [] : kind == "ambiguous" ? [target, target] : [target]), Is.Null);
    }

    [Test]
    public void PartialAndOpenGenericPrototypesRejectEvenWhenTheReturnTypeIsConcrete()
    {
        var owner = Owner();
        var definition = owner.InjectMethodContext("OpenMethod", _app.SystemTypes.SystemStringType, MethodAttributes.Static);
        definition.GenericParameters.Add(new("U", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, 0, definition));
        var partial = new ConcreteGenericMethodAnalysisContext(definition, [], []);
        Assert.That(Resolve(partial), Is.Null);
        Assert.That(Resolve(new ConcreteGenericMethodAnalysisContext(definition, [], [definition.GenericParameters[0]])), Is.Null);
        Assert.That(Resolve(new ConcreteGenericMethodAnalysisContext(definition, [], [_app.SystemTypes.SystemInt32Type])), Is.Not.Null);
        owner.GenericParameters.Add(new("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, 0, owner));
        Assert.That(Resolve(owner.InjectMethodContext("OpenOwner", _app.SystemTypes.SystemStringType, MethodAttributes.Static)), Is.Null);
    }

    [Test]
    public void AbstractAndUnboundSignatureTypesReject()
    {
        var owner = Owner();
        var abstractMethod = owner.InjectMethodContext("Abstract", _app.SystemTypes.SystemStringType, MethodAttributes.Abstract | MethodAttributes.Virtual);
        Assert.That(Resolve(abstractMethod), Is.Null);
        var parameter = new GenericParameterTypeAnalysisContext("U", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, 0, abstractMethod);
        Assert.That(Resolve(owner.InjectMethodContext("OpenReturn", parameter, MethodAttributes.Static)), Is.Null);
        Assert.That(Resolve(owner.InjectMethodContext("OpenArgument", _app.SystemTypes.SystemStringType, MethodAttributes.Static,
            new ByRefTypeAnalysisContext(parameter))), Is.Null);
    }

    [TestCase(false)] [TestCase(true)]
    public void ChangedInstructionOrMetadataSnapshotCannotPublishAPrototype(bool changeMetadata)
    {
        var target = Callee(); var reads = 0; var lookups = 0;
        var proof = Arm64ManagedThunkResolver.Resolve(0x1000,
            a => a == 0x3000 ? Entry(a, 0xD65F03C0) : Entry(a, ++reads == 1 || changeMetadata ? Branch(a, 0x3000) : 0xD503201F),
            a => a != 0x3000 ? [] : ++lookups == 1 || !changeMetadata ? [target] : [target, target]);
        Assert.That(proof, Is.Null);
    }

    [TestCase(false)] [TestCase(true)]
    public void ManagedArgumentDependencyMakesOnlyUnusedEarlierFpCapturesDead(bool observedFp)
    {
        var target = Callee(); var proof = Resolve(target)!;
        var caller = Owner().InjectMethodContext("Caller", _app.SystemTypes.SystemStringType, MethodAttributes.Static);
        var native = Disassembler.Disassemble(new[] { Branch(0x8000, 0x9000) | 0x80000000U,
            Branch(0x8004, 0x1000) | 0x80000000U, 0xD65F03C0U }.SelectMany(BitConverter.GetBytes).ToArray(), 0x8000).ToList();
        var preanalysis = Arm64CallPreanalysis.For(_app, native, caller);
        preanalysis.Calls[0x8000] = new(new(0x9000, null), []);
        preanalysis.Calls[0x8004] = new(new(0x1000, null), [proof.Method]) { ManagedThunk = proof };
        List<Instruction> lifted = [];
        var lifter = new NewArmV8InstructionSet();
        for (var n = 0; n < native.Count; n++) lifter.ConvertInstructionStatement(native[n], native, n, lifted, [], caller);
        var calls = lifted.Where(i => i.IsCall).ToArray();
        Assert.That(calls, Has.Length.EqualTo(2));
        var thunkCall = calls[1];
        Assert.That(thunkCall.PreResolvedMethod, Is.SameAs(target));
        Assert.That(thunkCall.Operands[0], Is.TypeOf<Immediate>());
        Assert.That(((Immediate)thunkCall.Operands[0]).UnsignedValue, Is.EqualTo(0x1000UL), "retain the original native target");
        Assert.That(thunkCall.CallArgumentLayout, Is.EqualTo(CallArgumentLayout.Signature));
        Assert.That(thunkCall.Operands.Skip(2).Cast<Register>().Select(r => r.Name),
            Is.EqualTo(new[] { "X0", "X1", "X2", "X3", "X4", "X5" }));
        var captures = lifted.Where(i => i.OpCode == OpCode.ReadCallResult).ToArray();
        Assert.That(captures, Has.Length.EqualTo(12));
        Assert.That(captures.All(i => ReferenceEquals(i.Operands[1], calls[0])), Is.True);
        if (observedFp)
        {
            var consume = Owner().InjectMethodContext("Consume", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, _app.SystemTypes.SystemSingleType);
            lifted.Insert(lifted.IndexOf(thunkCall), new Instruction(999, OpCode.CallVoid, consume, new Register(null, "V0"))
                { CallArgumentLayout = CallArgumentLayout.Signature });
        }
        caller.ControlFlowGraph = new ISILControlFlowGraph(lifted);
        SsaForm.Build(caller.ControlFlowGraph, new DominatorInfo(caller.ControlFlowGraph));
        LocalVariables.CreateAll(caller);
        EarlyCallRecovery.CaptureNativeEvidence(caller);
        DeadCodeEliminator.Run(caller);
        Assert.That(thunkCall.Operands[0], Is.SameAs(target));
        Assert.That(captures.Count(i => i.OpCode == OpCode.ReadCallResult), Is.EqualTo(observedFp ? 1 : 0));
        Assert.That(calls[0].IsCall && thunkCall.IsCall, Is.True, "the producer and string call are observable and remain");
    }

    [Test]
    public void ResolvedPrototypeEmitsARealManagedCallWithTheDeclaredArgumentOrder()
    {
        var target = Callee(); var proof = Resolve(target)!;
        var harness = new AggregateExecutionHarness(_app);
        var definition = harness.Method(proof.Method);
        definition.CilMethodBody = new CilMethodBody();
        var il = definition.CilMethodBody.Instructions;
        // All four Int32 arguments contribute at different decimal positions.
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldc_I4, 1000); il.Add(CilOpCodes.Mul);
        il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Ldc_I4, 100); il.Add(CilOpCodes.Mul); il.Add(CilOpCodes.Add);
        il.Add(CilOpCodes.Ldarg_3); il.Add(CilOpCodes.Ldc_I4, 10); il.Add(CilOpCodes.Mul); il.Add(CilOpCodes.Add);
        il.Add(CilOpCodes.Ldarg, definition.Parameters[4]); il.Add(CilOpCodes.Add);
        il.Add(CilOpCodes.Call, definition.DeclaringModule!.DefaultImporter.ImportMethod(typeof(Convert).GetMethod(nameof(Convert.ToString), [typeof(int)])!));
        il.Add(CilOpCodes.Ret);
        var caller = Owner().InjectMethodContext("Invoke", _app.SystemTypes.SystemStringType, MethodAttributes.Static);
        var result = new LocalVariable("text", new Register(null, "X0"), _app.SystemTypes.SystemStringType);
        var call = new Instruction(0, OpCode.Call, new Immediate(0x1000), result, new Immediate(0),
            new Immediate(1), new Immediate(2), new Immediate(3), new Immediate(4))
            { CallArgumentLayout = CallArgumentLayout.Signature, PreResolvedMethod = proof.Method };
        caller.ControlFlowGraph = new ISILControlFlowGraph([call, new Instruction(1, OpCode.Return, result)]);
        caller.Locals = [result];
        EarlyCallRecovery.CaptureNativeEvidence(caller);
        Assert.That(harness.Emit(caller).GetMethod("Invoke")!.Invoke(null, null), Is.EqualTo("1234"));
    }
}
