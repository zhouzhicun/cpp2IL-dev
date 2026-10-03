using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using LibCpp2IL.Metadata;
using LibCpp2IL.Reflection;

namespace Cpp2IL.Core.Tests.Analysis;

// Give the production metadata index an actual field-offset record, while keeping all type
// metadata local to the fixture. This also permits meaningful execution with frozen old Cores.
internal sealed class MetadataLayoutTestField(string name, TypeAnalysisContext type, FieldAttributes attributes,
    TypeAnalysisContext owner, int offset)
    : FieldAnalysisContext(new Il2CppFieldReflectionData(new Il2CppFieldDefinition(), attributes, null, 0, offset), owner)
{
    protected override bool IsInjected => true;
    public override string DefaultName => name;
    public override TypeAnalysisContext DefaultFieldType => type;
    public override object? DefaultConstantValue => null;
}

public class PackedStaticFieldStoreRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private sealed record Fixture(MethodAnalysisContext Method, TypeAnalysisContext Owner, TypeAnalysisContext Parent,
        LocalVariable Storage, LocalVariable Source, Instruction Store, FieldAnalysisContext[] Fields, int Width);

    private Fixture Build(int shape, bool floating)
    {
        var t = _app.SystemTypes;
        TypeAnalysisContext[] scalars = shape switch
        {
            0 => [t.SystemInt32Type, t.SystemInt32Type],
            1 => [t.SystemSingleType, t.SystemUInt32Type],
            2 => [t.SystemByteType, t.SystemSByteType, t.SystemUInt16Type],
            3 => [t.SystemByteType, t.SystemSByteType],
            _ => [t.SystemBooleanType, t.SystemBooleanType],
        };
        var width = shape < 2 ? 8 : shape == 2 ? 4 : 2;
        var parent = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Arbitrary", "Parent" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Arbitrary", "Statics" + Guid.NewGuid().ToString("N"), parent, TypeAttributes.Public);
        var offset = 8;var fields = new List<FieldAnalysisContext>();
        foreach (var type in scalars)
        {
            var field = new MetadataLayoutTestField("Member" + fields.Count, type, FieldAttributes.Public | FieldAttributes.Static, owner, offset);
            fields.Add(field);owner.Fields.Add(field);offset += Size(type.FullName);
        }
        owner.Fields.Add(new MetadataLayoutTestField("Before", t.SystemInt32Type, FieldAttributes.Public | FieldAttributes.Static, owner, 4));
        owner.Fields.Add(new MetadataLayoutTestField("After", t.SystemInt32Type, FieldAttributes.Public | FieldAttributes.Static, owner, offset));
        // These have overlapping numerical offsets, but live in three different storage regions.
        owner.Fields.Add(new MetadataLayoutTestField("Instance", t.SystemInt64Type, FieldAttributes.Public, owner, 8));
        owner.Fields.Add(new MetadataLayoutTestField("Thread", t.SystemInt64Type, FieldAttributes.Public | FieldAttributes.Static, owner, int.MinValue + 8));
        owner.Fields.Add(new MetadataLayoutTestField("Literal", t.SystemInt64Type, FieldAttributes.Public | FieldAttributes.Static | FieldAttributes.Literal, owner, 8));
        parent.Fields.Add(new MetadataLayoutTestField("ParentStatic", t.SystemInt64Type, FieldAttributes.Public | FieldAttributes.Static, parent, 8));
        var sourceType = floating ? width <= 4 ? t.SystemSingleType : t.SystemDoubleType : width <= 4 ? t.SystemInt32Type : t.SystemInt64Type;
        var method = owner.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, owner, sourceType);
        var storage = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "STORAGE"), new StaticFieldStorageTypeAnalysisContext(owner, owner.DeclaringAssembly));
        var source = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "BITS"), sourceType);
        var store = new Instruction(0, OpCode.Move, new MemoryOperand(storage, null, 8, 0), source)
            { Address = 0xb000, MemoryAccessSize = width, NativeMemoryAccess = new(width, width <= 4 ? 32 : 64, false, floating && width != 2, false) };
        method.ControlFlowGraph = new ISILControlFlowGraph([store, new(1, OpCode.Return)]);
        method.ParameterLocals = [storage, source];method.Locals = [storage, source];method.AnalysisWarnings = [];
        return new(method, owner, parent, storage, source, store, fields.ToArray(), width);
    }

    private static int Size(string name) => name is "System.Byte" or "System.SByte" or "System.Boolean" ? 1
        : name == "System.UInt16" ? 2 : 4;
    private static bool Recover(MethodAnalysisContext method) => (bool)typeof(MetadataResolver).Assembly
        .GetType("Cpp2IL.Core.Analysis.PackedFieldStoreRecovery")!.GetMethod("Run")!.Invoke(null, [method])!;

    private static void Finish(Fixture f, bool decoded)
    {
        for (var i = 0; i < 3; i++) { LocalVariables.PropagateTypes(f.Method);ConstantFolder.Run(f.Method);SsaSimplifier.Run(f.Method); }
        DeadCodeEliminator.Run(f.Method);if (decoded) SsaForm.Remove(f.Method);
        CopyCoalescer.Run(f.Method);LocalVariables.RemoveUnused(f.Method);
    }

    private static void Check(Type record, Fixture f, ulong bits)
    {
        var shift = 0;
        foreach (var field in f.Fields)
        {
            var runtime = record.GetField(field.Name)!;ulong stored;
            if (field.FieldType.FullName == "System.Single")
            {
                // Observe the actual bytes, including signaling-NaN payloads, without an FP load.
                var read = new System.Reflection.Emit.DynamicMethod("RawStatic", typeof(int), Type.EmptyTypes, record.Module, true);
                var il = read.GetILGenerator();il.Emit(System.Reflection.Emit.OpCodes.Ldsflda, runtime);
                il.Emit(System.Reflection.Emit.OpCodes.Ldind_I4);il.Emit(System.Reflection.Emit.OpCodes.Ret);
                stored = unchecked((uint)read.CreateDelegate<Func<int>>()());
            }
            else stored = runtime.GetValue(null) switch
            {
                int v => unchecked((uint)v), sbyte v => unchecked((byte)v), bool v => v ? 1UL : 0UL,
                var value => Convert.ToUInt64(value),
            };
            var size = Size(field.FieldType.FullName);
            Assert.That(stored, Is.EqualTo((bits >> shift) & ((1UL << (size * 8)) - 1)), field.Name);
            shift += size * 8;
        }
        Assert.That(record.GetField("Before")!.GetValue(null), Is.EqualTo(571));
        Assert.That(record.GetField("After")!.GetValue(null), Is.EqualTo(-881));
        Assert.That(record.GetField("Thread")!.GetValue(null), Is.EqualTo(198L));
        Assert.That(record.GetField("Literal")!.GetValue(null), Is.EqualTo(-439L));
    }

    private static Type Prepare(MethodInfo run)
    {
        var record = run.GetParameters()[0].ParameterType;
        record.GetField("Before")!.SetValue(null, 571);record.GetField("After")!.SetValue(null, -881);
        record.GetField("Thread")!.SetValue(null, 198L);record.GetField("Literal")!.SetValue(null, -439L);
        return record;
    }

    [Test, Combinatorial]
    public void StaticStoresPreserveBitsAndSeparateStorageRegions([Values(0, 1, 2, 3)] int shape, [Values] bool floating, [Values] bool decoded)
    {
        var f = Build(shape, floating);
        if (decoded)
        {
            var word = f.Width == 2 ? 0x79000001U | (4U << 10) : (floating ? f.Width == 4 ? 0xbd000000U : 0xfd000000U : f.Width == 4 ? 0xb9000001U : 0xf9000001U) | ((uint)(8 / f.Width) << 10);
            var words = f.Width == 2 && floating ? new[] { 0x1e260001U, word } : new[] { word };
            var native = Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), 0xb000).ToList();
            Assert.That(native.Last().Mnemonic, Is.EqualTo(f.Width == 2 ? Arm64Mnemonic.STRH : Arm64Mnemonic.STR));
            var body = new List<Instruction>();
            for (var n = 0; n < native.Count; n++) new NewArmV8InstructionSet().ConvertInstructionStatement(native[n], native, n, body, [], f.Method);
            body.Add(new(body.Count, OpCode.Return));f.Method.ParameterOperands = [new Register(null, "X0"), new Register(null, floating ? "V0" : "X1")];
            // The native input represents a previously resolved static_fields pointer, not a
            // managed instance. Parameter typing must preserve that evidence during the fixpoint.
            f.Method.Parameters[0].ParameterType = new StaticFieldStorageTypeAnalysisContext(f.Owner, f.Owner.DeclaringAssembly);
            f.Method.ControlFlowGraph = new ISILControlFlowGraph(body);f.Method.DominatorInfo = new(f.Method.ControlFlowGraph);
            SsaForm.Build(f.Method);LocalVariables.CreateAll(f.Method);
            LocalVariables.ResolveTypesAndFields(f.Method);
        }
        else MetadataResolver.ResolveFieldOffsets(f.Method);
        Finish(f, decoded);
        // Static field operations have consumed the native storage pointer. The unused CLR
        // argument only exposes the generated record type to this independent execution harness.
        f.Method.Parameters[0].ParameterType = f.Owner;
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;var record = Prepare(run);
        var instance = Activator.CreateInstance(record)!;record.GetField("Instance")!.SetValue(instance, 811L);
        var random = new Random(386);var bytes = new byte[8];
        ulong[] edges = [0, ulong.MaxValue, 0x7fffffffffffffff, 0x8000000080000000, 0x7fffffff7fffffff, 0x123456787f800001, 0xfedcba98ff800001];
        for (var trial = 0; trial < 2000; trial++)
        {
            random.NextBytes(bytes);var bits = trial < edges.Length ? edges[trial] : BitConverter.ToUInt64(bytes);
            object source = floating ? f.Width <= 4 ? (object)BitConverter.Int32BitsToSingle((int)bits) : BitConverter.Int64BitsToDouble((long)bits)
                : f.Width <= 4 ? (object)(int)bits : (long)bits;
            // The native storage pointer is not an instance receiver; no object dereference remains.
            run.Invoke(null, [trial % 2 == 0 ? null : instance, source]);Check(record, f, bits);
            Assert.That(record.GetField("Instance")!.GetValue(instance), Is.EqualTo(811L));
        }
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Count(i => i is { OpCode: OpCode.Move, Operands: [FieldReference, _] }), Is.EqualTo(f.Fields.Length));
        Assert.That(Recover(f.Method), Is.False);
    }

    [TestCase(0, long.MaxValue, false)] [TestCase(0, long.MaxValue, true)]
    [TestCase(1, 0x123456787f800001L, false)] [TestCase(1, 0x123456787f800001L, true)]
    [TestCase(1, 0x12345678ff800001L, false)] [TestCase(1, 0x12345678ff800001L, true)]
    [TestCase(4, 0L, false)] [TestCase(4, 0L, true)]
    [TestCase(4, 1L, false)] [TestCase(4, 1L, true)]
    [TestCase(4, 256L, false)] [TestCase(4, 256L, true)]
    [TestCase(4, 257L, false)] [TestCase(4, 257L, true)]
    public void ConstantStaticStoresUseExactValues(int shape, long bits, bool untyped)
    {
        var f = Build(shape, true);
        if (untyped)
        {
            var local = new LocalVariable("unknown", new Register(null, "RAW"));f.Method.Locals.Add(local);
            f.Store.SetOperand(1, local);f.Store.Index = 1;
            f.Method.ControlFlowGraph = new ISILControlFlowGraph([
                new(0, OpCode.Move, local, new Immediate(bits)) { IntegerMoveWidth = f.Width <= 4 ? 32 : 64 }, f.Store, new(2, OpCode.Return)]);
        }
        else f.Store.SetOperand(1, f.Width == 8 ? new DoubleLiteral(BitConverter.Int64BitsToDouble(bits)) : new Immediate(bits));
        MetadataResolver.ResolveFieldOffsets(f.Method);Finish(f, false);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;var record = Prepare(run);
        run.Invoke(null, [null, f.Width == 8 ? (object)0d : 0f]);Check(record, f, (ulong)bits);
    }

    [TestCase("thread-storage")] [TestCase("unknown-offset")] [TestCase("second-thread-field")]
    [TestCase("second-instance-field")] [TestCase("second-base-field")] [TestCase("second-literal-field")]
    [TestCase("gap")] [TestCase("overlap")] [TestCase("explicit-layout")]
    [TestCase("reference-field")] [TestCase("partial-last")] [TestCase("ordered")]
    [TestCase("unknown-source")] [TestCase("boolean-variable")] [TestCase("noncanonical-boolean")]
    public void IncompleteStaticRangeProofLeavesNativeStoreIntact(string shape)
    {
        var f = Build(shape.Contains("boolean", StringComparison.Ordinal) ? 4 : 0, false);
        switch (shape)
        {
            case "thread-storage": f.Storage.Type = new ThreadStaticFieldStorageTypeAnalysisContext(f.Owner);break;
            case "unknown-offset": f.Fields[1].Offset = -1;break;
            case "second-thread-field": f.Fields[1].Offset = int.MinValue + 12;break;
            case "second-instance-field": f.Fields[1].Attributes &= ~FieldAttributes.Static;break;
            case "second-base-field": f.Owner.Fields.Remove(f.Fields[1]);f.Parent.Fields.Add(f.Fields[1]);break;
            case "second-literal-field": f.Fields[1].Attributes |= FieldAttributes.Literal;break;
            case "gap": f.Fields[1].Offset++;break;
            case "overlap": f.Fields[1].Offset--;break;
            case "explicit-layout": f.Owner.Attributes |= TypeAttributes.ExplicitLayout;break;
            case "reference-field": f.Fields[1].FieldType = _app.SystemTypes.SystemObjectType;break;
            case "partial-last": f.Fields[1].FieldType = _app.SystemTypes.SystemInt64Type;break;
            case "ordered": f.Store.NativeMemoryAccess = f.Store.NativeMemoryAccess! with { Ordered = true };break;
            case "unknown-source": f.Source.Type = null;break;
            case "noncanonical-boolean": f.Store.SetOperand(1, new Immediate(2));break;
        }
        var before = string.Join("\n", f.Method.ControlFlowGraph!.Instructions);var locals = f.Method.Locals.ToArray();
        Assert.That(Recover(f.Method), Is.False);
        Assert.That(string.Join("\n", f.Method.ControlFlowGraph.Instructions), Is.EqualTo(before));Assert.That(f.Method.Locals, Is.EqualTo(locals));
    }

    [Test, Combinatorial]
    public void UntypedCopiesOfScalarParametersKeepTheFullStaticWrite([Values(0, 2, 3)] int shape, [Values] bool floating, [Values(1, 2)] int depth)
    {
        var f = Build(shape, floating);var body = new List<Instruction>();IOperand source = f.Source;
        for (var i = 0; i < depth; i++)
        {
            var copy = new LocalVariable("copy" + i, new Register(null, "COPY" + i));f.Method.Locals.Add(copy);
            body.Add(new(i, OpCode.Move, copy, source) { IntegerMoveWidth = f.Width <= 4 ? 32 : 64 });source = copy;
        }
        f.Store.Index = depth;f.Store.SetOperand(1, source);body.Add(f.Store);body.Add(new(depth + 1, OpCode.Return));
        f.Method.ControlFlowGraph = new ISILControlFlowGraph(body);
        MetadataResolver.ResolveFieldOffsets(f.Method);Finish(f, false);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;var record = Prepare(run);
        var random = new Random(387);var bytes = new byte[8];
        for (var trial = 0; trial < 512; trial++)
        {
            random.NextBytes(bytes);var bits = trial == 0 ? ulong.MaxValue : BitConverter.ToUInt64(bytes);
            object value = floating ? f.Width <= 4 ? (object)BitConverter.Int32BitsToSingle((int)bits) : BitConverter.Int64BitsToDouble((long)bits)
                : f.Width <= 4 ? (object)(int)bits : (long)bits;
            run.Invoke(null, [null, value]);Check(record, f, bits);
        }
    }

    [TestCase("narrow-move")] [TestCase("intervening-call")] [TestCase("address-taken")]
    [TestCase("multiple-definitions")] [TestCase("different-block")] [TestCase("pointer-source")]
    public void ParameterForwardingRequiresAStableWidthPreservingCopy(string shape)
    {
        var f = Build(0, false);var copy = new LocalVariable("untyped", new Register(null, "COPY"));f.Method.Locals.Add(copy);
        var producer = new Instruction(0, OpCode.Move, copy, f.Source) { IntegerMoveWidth = 64 };
        f.Store.SetOperand(1, copy);var body = new List<Instruction> { producer, f.Store, new(-1, OpCode.Return) };
        switch (shape)
        {
            case "narrow-move": producer.IntegerMoveWidth = 32;break;
            case "intervening-call": body.Insert(1, new(-1, OpCode.CallVoid, new Immediate(0x4000)));break;
            case "address-taken": body.Insert(1, new(-1, OpCode.Move, new LocalVariable("address", new Register(null, "ADDRESS")), new AddressOf(f.Source)));break;
            case "multiple-definitions": body.Insert(1, new(-1, OpCode.Move, copy, new Immediate(0)));break;
            case "different-block": body.Insert(1, new(-1, OpCode.Jump, f.Store));break;
            case "pointer-source": f.Source.Type = new PointerTypeAnalysisContext(_app.SystemTypes.SystemInt64Type);break;
        }
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        f.Method.ControlFlowGraph = new ISILControlFlowGraph(body);
        var before = string.Join("\n", f.Method.ControlFlowGraph.Instructions);var locals = f.Method.Locals.ToArray();
        Assert.That(Recover(f.Method), Is.False);
        Assert.That(string.Join("\n", f.Method.ControlFlowGraph.Instructions), Is.EqualTo(before));Assert.That(f.Method.Locals, Is.EqualTo(locals));
    }

    [TestCase(false)] [TestCase(true)]
    public void ReassignedParameterDoesNotReplaceTheCapturedValue(bool floating)
    {
        var f = Build(0, floating);
        var copy = new LocalVariable("snapshot", new Register(null, "SNAPSHOT"), f.Source.Type);f.Method.Locals.Add(copy);
        const long replacement = 0x5566778811223344;
        f.Store.SetOperand(1, copy);f.Store.Index = 2;
        f.Method.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, OpCode.Move, copy, f.Source) { IntegerMoveWidth = 64 },
            new(1, OpCode.Move, f.Source, floating ? new DoubleLiteral(BitConverter.Int64BitsToDouble(replacement)) : new Immediate(replacement)),
            f.Store, new(3, OpCode.Return)]);
        Assert.That(Recover(f.Method), Is.True);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;var record = Prepare(run);
        var random = new Random(388);var bytes = new byte[8];
        for (var trial = 0; trial < 1000; trial++)
        {
            random.NextBytes(bytes);var bits = BitConverter.ToUInt64(bytes);
            object value = floating ? (object)BitConverter.Int64BitsToDouble((long)bits) : (long)bits;
            run.Invoke(null, [null, value]);Check(record, f, bits);
        }
    }

    [TestCase("Move")] [TestCase("Add")] [TestCase("ReadLocal")]
    public void UntypedSnapshotCannotFollowAnExplicitlyDefinedParameter(string operation)
    {
        var f = Build(0, false);var copy = new LocalVariable("unknown", new Register(null, "COPY"));f.Method.Locals.Add(copy);
        var redefine = operation switch
        {
            "Add" => new Instruction(1, OpCode.Add, f.Source, f.Source, new Immediate(1)),
            "ReadLocal" => new Instruction(1, OpCode.ReadLocal, f.Source, new LocalVariable("storage", new Register(null, "STORAGE"), f.Source.Type)),
            _ => new Instruction(1, OpCode.Move, f.Source, new Immediate(0)),
        };
        f.Store.SetOperand(1, copy);f.Store.Index = 2;
        f.Method.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, OpCode.Move, copy, f.Source) { IntegerMoveWidth = 64 }, redefine, f.Store, new(3, OpCode.Return)]);
        var before = string.Join("\n", f.Method.ControlFlowGraph.Instructions);var locals = f.Method.Locals.ToArray();
        Assert.That(Recover(f.Method), Is.False);
        Assert.That(string.Join("\n", f.Method.ControlFlowGraph.Instructions), Is.EqualTo(before));Assert.That(f.Method.Locals, Is.EqualTo(locals));
    }
}
