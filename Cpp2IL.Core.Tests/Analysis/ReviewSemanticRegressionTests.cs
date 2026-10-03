using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Pipeline;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class ReviewSemanticRegressionTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Load() => app = TestGameLoader.LoadSimple2019Game();
    private InjectedTypeAnalysisContext Owner(bool value = false) => new(app.Assemblies.First(), "Independent", "Review" + Guid.NewGuid().ToString("N"),
        value ? app.SystemTypes.SystemValueTypeType : app.SystemTypes.SystemObjectType, TypeAttributes.Public | TypeAttributes.SequentialLayout);

    [TestCase(false)] [TestCase(true)]
    public void CachedPassChecksumStillDetectsUnreportedStructuralChanges(bool previousReported)
    {
        var method = Owner().InjectMethodContext("Pipeline", app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var dead = new Instruction(0, OpCode.Nop); var ret = new Instruction(1, OpCode.Return);
        method.ControlFlowGraph = new([dead, ret]); var runs = 0; var consumerRuns = 0;
        var remove = new DelegatePass("remove", AnalysisPhase.Ssa, _ =>
        {
            runs++;
            foreach (var block in method.ControlFlowGraph.Blocks) block.Instructions.Remove(dead); // deliberately no mutation counter
            return false;
        });
        var producerRuns = 0;
        var prior = new DelegatePass("prior", AnalysisPhase.Ssa, _ => ++producerRuns == 1 && previousReported);
        var consumer = new DelegatePass("consumer", AnalysisPhase.Ssa, _ => { consumerRuns++; return false; });
        PassManager.Run(method, "test", [prior, remove, consumer]);
        Assert.That(runs, Is.EqualTo(2)); Assert.That(consumerRuns, Is.EqualTo(2));
        Assert.That(method.ControlFlowGraph.Instructions.Contains(dead), Is.False);
    }

    [TestCase("descriptor", false)] [TestCase("managed", true)] [TestCase("outside", true)]
    [TestCase("ordered", true)] [TestCase("indexed", true)] [TestCase("unconfigured", true)]
    public void OnlyValidatedRuntimeHeaderReadsAreKnownToHaveNoManagedEffect(string kind, bool retained)
    {
        var original = RuntimeLayoutContract.Get(app);
        try
        {
            app.PutExtraData<RuntimeLayoutContract>(RuntimeLayoutContract.ContextKey, null!);
            if (kind != "unconfigured") RuntimeLayoutContract.Attach(app, new Dictionary<string, int> { ["Il2CppClass.size"] = 32 });
            var owner = Owner(); var method = owner.InjectMethodContext("ReadHeader", app.SystemTypes.SystemVoidType, MethodAttributes.Static);
            var pointer = new LocalVariable("pointer", new(null, "P"), kind == "managed" ? owner : new RuntimeClassTypeAnalysisContext(owner, owner.DeclaringAssembly));
            var result = new LocalVariable("unused", new(null, "R"));
            var load = new Instruction(0, OpCode.Move, result, new MemoryOperand(pointer, kind == "indexed" ? Imm(0) : null, kind == "outside" ? 32 : 8))
                { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, kind == "ordered") };
            method.ControlFlowGraph = new([load, new(1, OpCode.Return)]); method.Locals = [pointer, result];
            DeadCodeEliminator.Run(method);
            Assert.That(load.OpCode == OpCode.Move, Is.EqualTo(retained));
        }
        finally { app.PutExtraData(RuntimeLayoutContract.ContextKey, original!); }
    }

    [Test]
    public void ClosedGenericPackedWriteUsesConcreteOffsetsAndPreservesUnwrittenFields()
    {
        var owner = Owner(true); var t = app.SystemTypes;
        var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, owner);
        owner.GenericParameters.Add(parameter);
        owner.InjectFieldContext("Head", parameter, FieldAttributes.Public);
        var vector = MetadataQueryIndex.GetOrCreate(app).FindType("UnityEngine.Vector3")!;
        owner.InjectFieldContext("Value", vector, FieldAttributes.Public); owner.InjectFieldContext("Tail", t.SystemInt32Type, FieldAttributes.Public);
        var closed = new GenericInstanceTypeAnalysisContext(owner, [t.SystemInt64Type]);
        var method = Owner().InjectMethodContext("Write", closed, MethodAttributes.Public | MethodAttributes.Static, closed, t.SystemUInt64Type);
        var value = new LocalVariable("value", new(null, "P0"), closed) { ParameterIndex = 0 };
        var bits = new LocalVariable("bits", new(null, "P1"), t.SystemUInt64Type) { ParameterIndex = 1 };
        var store = new Instruction(0, OpCode.Move, new MemoryOperand(value, addend: 8), bits)
            { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
        method.ControlFlowGraph = new([store, new(1, OpCode.Return, value)]); method.Locals = [value, bits]; method.ParameterLocals = [value, bits]; method.AnalysisWarnings = [];
        Assert.That(PackedFieldStoreRecovery.Run(method), Is.True);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Write")!;
        var at = 0; var input = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType, [123L, 10f, 20f, 30f, 456], ref at);
        var result = run.Invoke(null, [input, 0x3F80000080000000UL])!;
        var actual = AggregateExecutionHarness.Flatten(result).ToArray();
        Assert.That(actual[0], Is.EqualTo(123L)); Assert.That(actual[3], Is.EqualTo(30f)); Assert.That(actual[4], Is.EqualTo(456));
        Assert.That(BitConverter.SingleToInt32Bits((float)actual[1]), Is.EqualTo(int.MinValue)); Assert.That(actual[2], Is.EqualTo(1f));
    }

    [TestCase(1, false)] [TestCase(5, false)] [TestCase(10, false)] [TestCase(15, false)] [TestCase(15, true)]
    public void CoalescingCopiesExactlyTheFieldsWritten(int mask, bool swapFirstSource)
    {
        var owner = Owner(true);
        for (var n = 0; n < 4; n++) owner.InjectFieldContext("F" + n, app.SystemTypes.SystemSingleType, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var fields = GenericInstanceFieldLayout.Layout(type, 8).OrderBy(f => f.Offset).ToArray();
        var method = owner.InjectMethodContext("Copy", type, MethodAttributes.Public | MethodAttributes.Static, type, type);
        var dst = new LocalVariable("dst", new Register(null, "DST"), type) { ParameterIndex = 0 };
        var src = new LocalVariable("src", new Register(null, "SRC"), type) { ParameterIndex = 1 };
        var body = new Block();
        for (var n = 0; n < 4; n++)
            if ((mask & (1 << n)) != 0)
            {
                var from = swapFirstSource && n == 0 ? 1 : n;
                body.Instructions.Add(new(-1, OpCode.Move, new FieldReference(fields[n].Field, dst, (int)fields[n].Offset),
                    new FieldReference(fields[from].Field, src, (int)fields[from].Offset))
                { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) });
            }
        body.Instructions.Add(new(-1, OpCode.Return, dst));
        var cfg = new ISILControlFlowGraph([]); cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, body, cfg.ExitBlock];
        for (var n = 0; n < cfg.Blocks.Count; n++) cfg.Blocks[n].ID = n;
        cfg.EntryBlock.Successors.Add(body); body.Predecessors.Add(cfg.EntryBlock);
        body.Successors.Add(cfg.ExitBlock); cfg.ExitBlock.Predecessors.Add(body);
        method.ControlFlowGraph = cfg; method.ParameterLocals = [dst, src]; method.ParameterOperands = [dst.Register, src.Register];
        method.Locals = [dst, src]; method.AnalysisWarnings = [];
        StructSlotFieldTyping.CoalesceCopies(method);
        Assert.That(body.Instructions.Any(i => i.OpCode == OpCode.Move && ReferenceEquals(i.Destination, dst)), Is.EqualTo(mask == 15 && !swapFirstSource));
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Copy")!;
        var clr = run.GetParameters()[0].ParameterType;
        for (var sample = 0; sample < 64; sample++)
        {
            object Make(float start)
            {
                var item = Activator.CreateInstance(clr)!;
                for (var n = 0; n < 4; n++) clr.GetField("F" + n)!.SetValue(item, start + n);
                return item;
            }
            var result = run.Invoke(null, [Make(100 + sample), Make(sample)])!;
            for (var n = 0; n < 4; n++)
                Assert.That(clr.GetField("F" + n)!.GetValue(result), Is.EqualTo((float)((mask & (1 << n)) == 0 ? 100 + sample + n : sample + (swapFirstSource && n == 0 ? 1 : n))));
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void UnusedManagedArrayAccessKeepsItsExceptions(bool address)
    {
        var owner = Owner(); var arrayType = new SzArrayTypeAnalysisContext(app.SystemTypes.SystemInt32Type);
        var method = owner.InjectMethodContext("Read", app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, arrayType);
        var array = new LocalVariable("array", new Register(null, "ARRAY"), arrayType) { ParameterIndex = 0 };
        var unused = new LocalVariable("unused", new Register(null, "UNUSED"), app.SystemTypes.SystemInt32Type);
        IOperand element = new ArrayAccess(array, Imm(0));
        var load = new Instruction(0, OpCode.Move, unused, address ? new AddressOf(element) : element);
        LocalVariables.PropagateMove(load, app.Binary.PointerSizeBytes);
        method.ControlFlowGraph = new([load, new(1, OpCode.Return, Imm(7))]); method.ParameterLocals = [array]; method.ParameterOperands = [array.Register];
        method.Locals = [array, unused]; method.AnalysisWarnings = [];
        DeadCodeEliminator.Run(method);
        Assert.That(load.OpCode, Is.EqualTo(OpCode.Move));
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Read")!;
        Assert.That(Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [null]))!.InnerException, Is.TypeOf<NullReferenceException>());
        Assert.That(Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [Array.Empty<int>()]))!.InnerException, Is.TypeOf<IndexOutOfRangeException>());
        Assert.That(run.Invoke(null, [new[] { 42 }]), Is.EqualTo(7));
    }

    [TestCase(false)] [TestCase(true)]
    public void UnknownValueParameterNeverGivesLaterFieldAnOffset(bool isStatic)
    {
        var owner = Owner(true);
        var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR,
            GenericParameterAttributes.NotNullableValueTypeConstraint, owner);
        owner.GenericParameters.Add(parameter);
        var flags = FieldAttributes.Public | (isStatic ? FieldAttributes.Static : 0);
        owner.InjectFieldContext("Value", parameter, flags); owner.InjectFieldContext("Count", app.SystemTypes.SystemInt32Type, flags);
        Assert.That(TypeSizes.SizeAndAlignment(parameter, 8), Is.Null);
        FieldAnalysisContext? Query() => isStatic ? GenericInstanceFieldLayout.FindStaticFieldAtOffset(owner, 8, [parameter])
            : GenericInstanceFieldLayout.FindFieldAtOffset(owner, 8, [parameter]);
        Assert.That(Query(), Is.Null);
        var index = TypeMemoryLayoutIndex.GetOrCreate(app); var count = index.CachedLayoutCount;
        for (var n = 0; n < 1000; n++) Assert.That(Query(), Is.Null);
        Assert.That(index.CachedLayoutCount, Is.EqualTo(count), "repeated queries must reuse one layout snapshot");
    }

    [Test]
    public void StaticLayoutDoesNotBorrowTheBaseTypesStorage()
    {
        var parent = Owner();
        parent.Fields.Add(new InjectedFieldAnalysisContext("BaseStatic", app.SystemTypes.SystemInt32Type, FieldAttributes.Static, parent, 0));
        var child = new InjectedTypeAnalysisContext(parent.DeclaringAssembly, "Independent", "Derived" + Guid.NewGuid().ToString("N"), parent, TypeAttributes.Public);
        var index = TypeMemoryLayoutIndex.GetOrCreate(app);
        Assert.That(index.GetLayout(parent).FindFieldAtOffset(0, true)?.Name, Is.EqualTo("BaseStatic"));
        Assert.That(index.GetLayout(child).FindFieldAtOffset(0, true), Is.Null);
    }
}
