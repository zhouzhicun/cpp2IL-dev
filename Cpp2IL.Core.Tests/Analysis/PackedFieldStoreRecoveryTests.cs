using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Disarm;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class PackedFieldStoreRecoveryTests
{
    [TestCase(0x43910000L)] [TestCase(-1L)] [TestCase(0x100000001L)]
    public void WordConstantThenFullRegisterStoreWritesBothFields(long word)
    {
        var f = Build(1, false, false, false);
        var bits = new LocalVariable("word", new Register(null, "X9"));
        var seed = new Instruction(0, OpCode.Move, bits, new Immediate(word)) { IntegerMoveWidth = 32 };
        f.Store.SetOperand(1, bits); f.Store.Index = 1;
        f.Method.ControlFlowGraph = new ISILControlFlowGraph([seed, f.Store, new(2, OpCode.Return)]);
        f.Method.Locals.Add(bits);
        Assert.That(Recover(f.Method), Is.True);
        DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        var record = run.GetParameters()[0].ParameterType; var instance = Activator.CreateInstance(record)!;
        record.GetField("Member1")!.SetValue(instance, 123U);
        run.Invoke(null, [instance, 0L]);
        Assert.That(BitConverter.SingleToInt32Bits((float)record.GetField("Member0")!.GetValue(instance)!), Is.EqualTo(unchecked((int)word)));
        Assert.That(record.GetField("Member1")!.GetValue(instance), Is.EqualTo(0U));
    }

    [TestCase(false)] [TestCase(true)]
    public void LateSourceTypingRevisitsNamedFieldsWithoutLosingTheTransferWidth(bool completeManagedStore)
    {
        var f = Build(0, false, false, false);
        f.Store.SetOperand(0, new FieldReference(f.Fields[0], f.Receiver, f.Fields[0].Offset));
        if (completeManagedStore) f.Store.AggregateStoreSize = 8;
        Assert.That(Recover(f.Method), Is.EqualTo(!completeManagedStore));
        if (completeManagedStore) return;
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        var type = run.GetParameters()[0].ParameterType; var value = Activator.CreateInstance(type)!;
        run.Invoke(null, [value, unchecked((long)0x80000000FFFFFFFFUL)]);
        Assert.That(type.GetField("Member0")!.GetValue(value), Is.EqualTo(-1));
        Assert.That(type.GetField("Member1")!.GetValue(value), Is.EqualTo(int.MinValue));
    }

    [TestCase(16, 0)] [TestCase(16, 8)]
    [TestCase(32, 0)] [TestCase(32, 8)] [TestCase(32, 16)] [TestCase(32, 24)]
    public void SplitQuadStorePreservesBothScalarFields(int transfer, int offset)
    {
        var f = Build(1, false, false, false);
        f.Store.NativeMemoryAccess = null;
        f.Store.NativeMemoryLane = new(transfer, offset, 8, false);
        Assert.That(Recover(f.Method), Is.True);
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Count(i => i is
            { OpCode: OpCode.Move, Operands: [FieldReference, _] }), Is.EqualTo(2));
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        var record = run.GetParameters()[0].ParameterType;
        var instance = Activator.CreateInstance(record)!;
        var bits = ((ulong)0x12345678 << 32) | (uint)BitConverter.SingleToInt32Bits(6f);
        run.Invoke(null, [instance, unchecked((long)bits)]);
        Assert.That(record.GetField("Member0")!.GetValue(instance), Is.EqualTo(6f));
        Assert.That(record.GetField("Member1")!.GetValue(instance), Is.EqualTo(0x12345678u));
    }

    [Test] public void QuadLaneCopyOfScalarBitsKeepsBothFieldsBeforeTypeInference()
    {
        var f = Build(0, false, false, false);
        var raw = unchecked((long)0x0000001D00000020UL);
        var scalar = new LocalVariable("scalar", new Register(null, "SCALAR"), _app.SystemTypes.SystemDoubleType);
        var stack = new LocalVariable("stack", new Register(null, "STACK"));
        var lane = new LocalVariable("lane", new Register(null, "LANE"));
        var seed = new Instruction(0, OpCode.Move, scalar, new DoubleLiteral(BitConverter.Int64BitsToDouble(raw)));
        var spill = new Instruction(1, OpCode.Move, stack, scalar)
            { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, false) };
        var read = new Instruction(2, OpCode.Move, lane, stack)
            { MemoryAccessSize = 8, NativeMemoryLane = new(16, 0, 8, false) };
        f.Store.SetOperand(1, lane); f.Store.Index = 3;
        f.Store.NativeMemoryAccess = null; f.Store.NativeMemoryLane = new(32, 16, 8, false);
        f.Method.ControlFlowGraph = new ISILControlFlowGraph([seed, spill, read, f.Store, new(4, OpCode.Return)]);
        f.Method.Locals.AddRange([scalar, stack, lane]);
        Assert.That(Recover(f.Method), Is.True);
        DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        var record = run.GetParameters()[0].ParameterType; var value = Activator.CreateInstance(record)!;
        run.Invoke(null, [value, 0L]);
        Assert.That(record.GetField("Member0")!.GetValue(value), Is.EqualTo(32));
        Assert.That(record.GetField("Member1")!.GetValue(value), Is.EqualTo(29));
    }

    [TestCase(16, 0, true)] [TestCase(16, 12, false)] [TestCase(32, 32, false)]
    public void InvalidOrOrderedQuadLaneDoesNotBecomeScalarStores(int transfer, int offset, bool ordered)
    {
        var f = Build(1, false, false, false);
        f.Store.NativeMemoryAccess = null;
        f.Store.NativeMemoryLane = new(transfer, offset, 8, ordered);
        Assert.That(Recover(f.Method), Is.False);
    }

    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private sealed record Fixture(MethodAnalysisContext Method, TypeAnalysisContext Owner, Instruction Store,
        LocalVariable Receiver, LocalVariable Source, FieldAnalysisContext[] Fields, int Width);

    private Fixture Build(int shape, bool valueType, bool floating, bool jump = true)
    {
        var t = _app.SystemTypes;
        TypeAnalysisContext[] scalars = shape switch
        {
            0 => [t.SystemInt32Type, t.SystemInt32Type],
            1 => [t.SystemSingleType, t.SystemUInt32Type],
            2 => [t.SystemByteType, t.SystemSByteType, t.SystemUInt16Type],
            3 => [t.SystemInt16Type, t.SystemUInt16Type, t.SystemCharType, t.SystemInt16Type],
            5 => [t.SystemBooleanType, t.SystemBooleanType],
            6 => [t.SystemByteType, t.SystemSByteType],
            _ => [t.SystemBooleanType, t.SystemByteType, t.SystemInt16Type],
        };
        var width = shape is 5 or 6 ? 2 : shape is 2 or 4 ? 4 : 8;
        var sourceType = floating ? width <= 4 ? t.SystemSingleType : t.SystemDoubleType
            : width <= 4 ? t.SystemInt32Type : t.SystemInt64Type;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Arbitrary", "Record" + Guid.NewGuid().ToString("N"),
            valueType ? t.SystemValueTypeType : t.SystemObjectType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        var start = valueType ? 8 : 24;
        owner.Fields.Add(new InjectedFieldAnalysisContext("Before", t.SystemInt32Type, FieldAttributes.Public, owner, start - 4));
        var fields = new List<FieldAnalysisContext>();var offset = start;
        foreach (var scalar in scalars)
        {
            var field = new InjectedFieldAnalysisContext("Member" + fields.Count, scalar, FieldAttributes.Public, owner, offset);
            fields.Add(field);owner.Fields.Add(field);offset += Size(scalar.FullName);
        }
        owner.Fields.Add(new InjectedFieldAnalysisContext("After", t.SystemInt32Type, FieldAttributes.Public, owner, offset));
        var container = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Arbitrary", "Code" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        TypeAnalysisContext receiverType = valueType ? new ByRefTypeAnalysisContext(owner) : owner;
        var method = container.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, receiverType, sourceType);
        var receiver = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "TARGET"), receiverType);
        var source = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "BITS"), sourceType);
        var store = new Instruction(-1, OpCode.Move, new MemoryOperand(receiver, null, start, 0), source)
            { Address = 0x9000, MemoryAccessSize = width, NativeMemoryAccess = new(width, width <= 4 ? 32 : 64, false, floating && width != 2, false) };
        var body = new List<Instruction>();if (jump) body.Add(new(-1, OpCode.Jump, store));
        body.Add(store);body.Add(new(-1, OpCode.Return));for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ControlFlowGraph = new ISILControlFlowGraph(body);method.ParameterLocals = [receiver, source];method.Locals = [receiver, source];method.AnalysisWarnings = [];
        return new(method, owner, store, receiver, source, fields.ToArray(), width);
    }

    // Frozen pre-feature Core has no such type; its production MetadataResolver remains callable.
    private static bool Recover(MethodAnalysisContext method) => (bool?)typeof(MetadataResolver).Assembly
        .GetType("Cpp2IL.Core.Analysis.PackedFieldStoreRecovery")?.GetMethod("Run")?.Invoke(null, [method]) ?? false;

    private static int Size(string name) => name is "System.Byte" or "System.SByte" or "System.Boolean" ? 1
        : name is "System.Int16" or "System.UInt16" or "System.Char" ? 2 : 4;

    [Test, Combinatorial]
    public void GeneratedStoresPreserveEveryByteAndAdjacentFields([Values(0, 1, 2, 3, 6)] int shape,
        [Values] bool valueType, [Values] bool floating, [Values] bool decoded)
    {
        var f = Build(shape, valueType, floating);
        if (decoded)
        {
            var offset = ((MemoryOperand)f.Store.Operands[0]).Addend;
            var word = f.Width == 2 ? 0x79000001U | ((uint)(offset / 2) << 10) : (floating ? f.Width <= 4 ? 0xbd000000U : 0xfd000000U : f.Width <= 4 ? 0xb9000001U : 0xf9000001U)
                | ((uint)(offset / f.Width) << 10);
            var words = f.Width == 2 && floating ? new[] { 0x1e260001U, word } : new[] { word };
            var native = Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), 0x9000).ToList();
            Assert.That(native.Last().Mnemonic, Is.EqualTo(f.Width == 2 ? Arm64Mnemonic.STRH : Arm64Mnemonic.STR));
            var body = new List<Instruction>();
            for (var n = 0; n < native.Count; n++) new NewArmV8InstructionSet().ConvertInstructionStatement(native[n], native, n, body, [], f.Method);
            body.Add(new(body.Count, OpCode.Return));
            f.Method.ParameterOperands = [new Register(null, "X0"), new Register(null, floating ? "V0" : "X1")];
            f.Method.ControlFlowGraph = new ISILControlFlowGraph(body);f.Method.DominatorInfo = new(f.Method.ControlFlowGraph);
            SsaForm.Build(f.Method);LocalVariables.CreateAll(f.Method);
            LocalVariables.ResolveTypesAndFields(f.Method);
        }
        else Assert.That(MetadataResolver.ResolveFieldOffsets(f.Method), Is.True);
        Assert.That(Recover(f.Method), Is.False);
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Count(i => i is { OpCode: OpCode.Move, Operands: [FieldReference, _] }), Is.EqualTo(f.Fields.Length));
        for (var i = 0; i < 3; i++) { LocalVariables.PropagateTypes(f.Method);ConstantFolder.Run(f.Method);SsaSimplifier.Run(f.Method); }
        DeadCodeEliminator.Run(f.Method);if (decoded) SsaForm.Remove(f.Method);CopyCoalescer.Run(f.Method);LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        var parameter = run.GetParameters()[0].ParameterType;var record = valueType ? parameter.GetElementType()! : parameter;
        var random = new Random(382);var bytes = new byte[8];
        ulong[] edges = [0, ulong.MaxValue, 0x8000000080000000, 0x7fffffff7fffffff, 0x7f800001ff800000,
            0x7f800001, 0xff800001,
            0x7fc0123480000000, 0x7ff0000000000001, 0x200000000003];
        for (var trial = 0; trial < 3000; trial++)
        {
            random.NextBytes(bytes);var bits = trial < edges.Length ? edges[trial] : BitConverter.ToUInt64(bytes);
            var instance = Activator.CreateInstance(record)!;
            record.GetField("Before")!.SetValue(instance, 1987);record.GetField("After")!.SetValue(instance, -412);
            object source = floating ? f.Width <= 4 ? (object)BitConverter.Int32BitsToSingle((int)bits) : BitConverter.Int64BitsToDouble((long)bits)
                : f.Width <= 4 ? (object)(int)bits : (long)bits;
            object[] args = [instance, source];run.Invoke(null, args);var actual = args[0];
            if (!valueType) Assert.That(actual, Is.SameAs(instance));
            Assert.That(record.GetField("Before")!.GetValue(actual), Is.EqualTo(1987));
            Assert.That(record.GetField("After")!.GetValue(actual), Is.EqualTo(-412));
            var shift = 0;
            foreach (var field in f.Fields)
            {
                var value = record.GetField(field.Name)!.GetValue(actual)!;
                var size = Size(field.FieldType.FullName);var mask = (1UL << (size * 8)) - 1;
                var stored = value switch
                {
                    float v => (ulong)(uint)BitConverter.SingleToInt32Bits(v),
                    sbyte v => (byte)v, short v => (ushort)v, int v => (uint)v, char v => v,
                    _ => Convert.ToUInt64(value),
                };
                Assert.That(stored, Is.EqualTo((bits >> shift) & mask), $"trial {trial}, {field.Name}, {bits:X}");shift += size * 8;
            }
        }
        if (!valueType)
            Assert.That(() => run.Invoke(null, [null, floating ? f.Width <= 4 ? (object)0f : 0d : f.Width <= 4 ? (object)0 : 0L]),
                Throws.TargetInvocationException.With.InnerException.TypeOf<NullReferenceException>());
    }

    [TestCase(0, false)] [TestCase(0, true)] [TestCase(1, false)] [TestCase(1, true)]
    [TestCase(2, false)] [TestCase(2, true)] [TestCase(3, false)] [TestCase(3, true)]
    [TestCase(4, false)] [TestCase(4, true)]
    [TestCase(5, false)] [TestCase(5, true)] [TestCase(6, false)] [TestCase(6, true)]
    public void ConstantStoresUseBitsInsteadOfFloatingNumericConversion(int shape, bool floating)
    {
        var f = Build(shape, false, floating);
        ulong bits = shape == 5 ? 0x100UL : 0x20000000ff01UL;
        f.Store.SetOperand(1, floating ? f.Width <= 4 ? new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)bits)))
            : new DoubleLiteral(BitConverter.Int64BitsToDouble((long)bits)) : new Immediate((long)bits));
        Assert.That(MetadataResolver.ResolveFieldOffsets(f.Method), Is.True);
        var writes = f.Method.ControlFlowGraph!.Instructions.Where(i => i is { OpCode: OpCode.Move, Operands: [FieldReference, _] }).ToArray();
        Assert.That(writes.Length, Is.EqualTo(f.Fields.Length));
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;var type = run.GetParameters()[0].ParameterType;
        var instance = Activator.CreateInstance(type)!;
        run.Invoke(null, [instance, floating ? f.Width <= 4 ? (object)0f : 0d : f.Width <= 4 ? (object)0 : 0L]);
        var shift = 0;
        foreach (var field in f.Fields)
        {
            var size = Size(field.FieldType.FullName);var slice = (bits >> shift) & ((1UL << (size * 8)) - 1);
            var value = type.GetField(field.Name)!.GetValue(instance)!;
            object expected = field.FieldType.FullName switch
            {
                "System.Int32" => (object)(int)slice, "System.UInt32" => (uint)slice,
                "System.Single" => BitConverter.Int32BitsToSingle((int)slice),
                "System.Int16" => (short)slice, "System.UInt16" => (ushort)slice,
                "System.Byte" => (byte)slice, "System.SByte" => (sbyte)slice,
                "System.Char" => (char)slice, _ => slice != 0,
            };
            if (value is float number) Assert.That(BitConverter.SingleToInt32Bits(number), Is.EqualTo((int)slice));
            else Assert.That(value, Is.EqualTo(expected));
            shift += size * 8;
        }
    }

    [TestCase(0u)] [TestCase(0x80000000u)] [TestCase(1u)] [TestCase(0x80000001u)]
    [TestCase(0x7f800000u)] [TestCase(0xff800000u)] [TestCase(0x7f800001u)] [TestCase(0xff800001u)]
    [TestCase(0x7fc01234u)] [TestCase(0xffc01234u)] [TestCase(0x7f7fffffu)] [TestCase(0xffffffffu)]
    public void ConstantFloatFieldRetainsExplicitBitInterpretation(uint bits)
    {
        var f = Build(1, false, true);
        var raw = unchecked((long)(0x1234567800000000UL | bits));
        f.Store.SetOperand(1, new DoubleLiteral(BitConverter.Int64BitsToDouble(raw)));
        MetadataResolver.ResolveFieldOffsets(f.Method);
        for (var i = 0; i < 3; i++) { LocalVariables.PropagateTypes(f.Method);ConstantFolder.Run(f.Method);SsaSimplifier.Run(f.Method); }
        var nan = (bits & 0x7f800000U) == 0x7f800000U && (bits & 0x007fffffU) != 0;
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Count(i => i.OpCode == OpCode.BitCast), Is.EqualTo(nan ? 1 : 0));
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;var type = run.GetParameters()[0].ParameterType;
        var value = Activator.CreateInstance(type)!;run.Invoke(null, [value, 0d]);
        var read = new System.Reflection.Emit.DynamicMethod("RawField", typeof(int), [typeof(object)], type.Module, true);
        var il = read.GetILGenerator();il.Emit(System.Reflection.Emit.OpCodes.Ldarg_0);il.Emit(System.Reflection.Emit.OpCodes.Castclass, type);
        il.Emit(System.Reflection.Emit.OpCodes.Ldflda, type.GetField("Member0")!);il.Emit(System.Reflection.Emit.OpCodes.Ldind_I4);il.Emit(System.Reflection.Emit.OpCodes.Ret);
        var actualBits = read.CreateDelegate<Func<object, int>>()(value);
        Assert.That(actualBits, Is.EqualTo(unchecked((int)bits)));
        Assert.That(type.GetField("Member1")!.GetValue(value), Is.EqualTo(0x12345678u));
    }

    [TestCase(0x7fffffffu)] [TestCase(0x80000000u)] [TestCase(0xffffffffu)] [TestCase(0xfedcba98u)]
    public void ConstantUnsignedFieldUsesA32BitStackValue(uint high)
    {
        var f = Build(1, false, false);var bits = ((ulong)high << 32) | 0x3f800000U;
        f.Store.SetOperand(1, new Immediate(unchecked((long)bits)));
        MetadataResolver.ResolveFieldOffsets(f.Method);ConstantFolder.Run(f.Method);
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Count(i => i is { OpCode: OpCode.Move, Operands: [FieldReference, _] }), Is.EqualTo(2));
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        var type = run.GetParameters()[0].ParameterType;var value = Activator.CreateInstance(type)!;
        run.Invoke(null, [value, 0L]);
        Assert.That(type.GetField("Member1")!.GetValue(value), Is.EqualTo(high));
        Assert.That(type.GetField("Member0")!.GetValue(value), Is.EqualTo(1f));
        var il = f.Method.GetExtraData<AsmResolver.DotNet.MethodDefinition>("AsmResolverMethod")!.CilMethodBody!.Instructions;
        Assert.That(il.Any(i => i.OpCode == AsmResolver.PE.DotNet.Cil.CilOpCodes.Ldc_I8), Is.False,
            "A UInt32 field needs an I4 stack value even when the unsigned constant exceeds Int32.MaxValue.");
    }

    [Test, Combinatorial]
    public void UntypedConstantRegistersInitializeBothBooleanFields([Values(0, 1, 256, 257)] int bits, [Values] bool decoded)
    {
        var f = Build(5, false, false, jump: false);
        if (decoded)
        {
            var offset = ((MemoryOperand)f.Store.Operands[0]).Addend;
            var words = new[] { 0x52800008U | ((uint)bits << 5), 0x79000008U | ((uint)(offset / 2) << 10) };
            var native = Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), 0xa000).ToList();
            Assert.That(native.Select(i => i.Mnemonic), Is.EqualTo(new[] { Arm64Mnemonic.MOV, Arm64Mnemonic.STRH }));
            var body = new List<Instruction>();
            for (var n = 0; n < native.Count; n++) new NewArmV8InstructionSet().ConvertInstructionStatement(native[n], native, n, body, [], f.Method);
            body.Add(new(body.Count, OpCode.Return));
            f.Method.ParameterOperands = [new Register(null, "X0"), new Register(null, "X1")];
            f.Method.ControlFlowGraph = new ISILControlFlowGraph(body);f.Method.DominatorInfo = new(f.Method.ControlFlowGraph);
            SsaForm.Build(f.Method);LocalVariables.CreateAll(f.Method);LocalVariables.ResolveTypesAndFields(f.Method);
        }
        else
        {
            var raw = new LocalVariable("untyped", new Register(null, "RAW"));
            var copy = new LocalVariable("copy", new Register(null, "COPY"));f.Method.Locals.AddRange([raw, copy]);
            f.Store.SetOperand(1, copy);f.Store.Index = 2;
            f.Method.ControlFlowGraph = new ISILControlFlowGraph([
                new(0, OpCode.Move, raw, new Immediate(bits)) { IntegerMoveWidth = 32 },
                new(1, OpCode.Move, copy, raw) { IntegerMoveWidth = 32 }, f.Store, new(3, OpCode.Return)]);
            Assert.That(MetadataResolver.ResolveFieldOffsets(f.Method), Is.True);
        }
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Count(i => i is { OpCode: OpCode.Move, Operands: [FieldReference, _] }), Is.EqualTo(2));
        DeadCodeEliminator.Run(f.Method);if (decoded) SsaForm.Remove(f.Method);LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        var type = run.GetParameters()[0].ParameterType;var value = Activator.CreateInstance(type)!;
        type.GetField("Before")!.SetValue(value, 83);type.GetField("After")!.SetValue(value, -19);
        type.GetField("Member0")!.SetValue(value, (bits & 1) == 0);type.GetField("Member1")!.SetValue(value, (bits & 256) == 0);
        run.Invoke(null, [value, 0]);
        Assert.That(type.GetField("Member0")!.GetValue(value), Is.EqualTo((bits & 1) != 0));
        Assert.That(type.GetField("Member1")!.GetValue(value), Is.EqualTo((bits & 256) != 0));
        Assert.That(type.GetField("Before")!.GetValue(value), Is.EqualTo(83));Assert.That(type.GetField("After")!.GetValue(value), Is.EqualTo(-19));
    }

    [TestCase("narrow-move")] [TestCase("ordered-memory")] [TestCase("partial-memory")]
    [TestCase("unknown-memory-width")] [TestCase("late-definition")] [TestCase("multiple-definitions")]
    [TestCase("address-taken")] [TestCase("different-block")]
    [TestCase("pointer-source")] [TestCase("reference-source")]
    [TestCase("intervening-call")]
    public void UnprovedConstantProducerCannotBypassBooleanRangeProof(string shape)
    {
        var f = Build(5, false, false, jump: false);
        var raw = new LocalVariable("raw", new Register(null, "RAW"));f.Method.Locals.Add(raw);
        var producer = new Instruction(0, OpCode.Move, raw, new Immediate(256)) { IntegerMoveWidth = 32 };
        f.Store.SetOperand(1, raw);f.Store.Index = 1;
        var body = new List<Instruction> { producer, f.Store, new(2, OpCode.Return) };
        switch (shape)
        {
            case "pointer-source": raw.Type = new PointerTypeAnalysisContext(_app.SystemTypes.SystemInt32Type);break;
            case "reference-source": raw.Type = _app.SystemTypes.SystemObjectType;break;
            case "intervening-call": body.Insert(1, new(-1, OpCode.CallVoid, new Immediate(0x4000)));break;
            case "narrow-move": producer.IntegerMoveWidth = 16;break;
            case "ordered-memory": producer.MemoryAccessSize = 4;producer.NativeMemoryAccess = new(4, 32, false, false, true);break;
            case "partial-memory": producer.MemoryAccessSize = 1;producer.NativeMemoryAccess = new(1, 32, false, false, false);break;
            case "unknown-memory-width": producer.MemoryAccessSize = 4;break;
            case "late-definition": body = [f.Store, producer, new(2, OpCode.Return)];break;
            case "multiple-definitions": body.Insert(1, new(-1, OpCode.Move, raw, new Immediate(0)));break;
            case "address-taken": body.Insert(1, new(-1, OpCode.Move, new LocalVariable("address", new Register(null, "ADDRESS")), new AddressOf(raw)));break;
            case "different-block": body.Insert(1, new(-1, OpCode.Jump, f.Store));break;
        }
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        f.Method.ControlFlowGraph = new ISILControlFlowGraph(body);
        var before = string.Join("\n", f.Method.ControlFlowGraph.Instructions);var locals = f.Method.Locals.ToArray();
        Assert.That(Recover(f.Method), Is.False);
        Assert.That(string.Join("\n", f.Method.ControlFlowGraph.Instructions), Is.EqualTo(before));Assert.That(f.Method.Locals, Is.EqualTo(locals));
    }

    [TestCase("no-native")] [TestCase("ordered")] [TestCase("signed")] [TestCase("wrong-register-width")]
    [TestCase("wrong-memory-width")] [TestCase("wide-vector")] [TestCase("partial-first")] [TestCase("partial-last")]
    [TestCase("gap")] [TestCase("overlap")] [TestCase("explicit-layout")] [TestCase("unknown-field-offset")]
    [TestCase("reference-field")] [TestCase("unknown-source")] [TestCase("narrow-source")] [TestCase("pointer-source")]
    [TestCase("memory-source")] [TestCase("indexed")] [TestCase("unknown-owner")] [TestCase("boolean-variable")]
    [TestCase("noncanonical-boolean")] [TestCase("unknown-field-size")]
    [TestCase("reference-slot")] [TestCase("pointer-to-reference")]
    [TestCase("half-float-transfer")] [TestCase("half-wrong-register")]
    public void IncompleteProofDoesNotMutateTheGraph(string shape)
    {
        var f = Build(shape.StartsWith("half-", StringComparison.Ordinal) ? 6 : shape is "boolean-variable" or "noncanonical-boolean" ? 4 : 0, false, false);
        var memory = (MemoryOperand)f.Store.Operands[0];
        switch (shape)
        {
            case "half-float-transfer": f.Store.NativeMemoryAccess = f.Store.NativeMemoryAccess! with { Floating = true };break;
            case "half-wrong-register": f.Store.NativeMemoryAccess = f.Store.NativeMemoryAccess! with { RegisterWidth = 64 };break;
            case "no-native": f.Store.NativeMemoryAccess = null;break;
            case "ordered": f.Store.NativeMemoryAccess = f.Store.NativeMemoryAccess! with { Ordered = true };break;
            case "signed": f.Store.NativeMemoryAccess = f.Store.NativeMemoryAccess! with { Signed = true };break;
            case "wrong-register-width": f.Store.NativeMemoryAccess = f.Store.NativeMemoryAccess! with { RegisterWidth = 32 };break;
            case "wrong-memory-width": f.Store.MemoryAccessSize = 4;break;
            case "wide-vector": f.Store.MemoryAccessSize = 16;f.Store.NativeMemoryAccess = new(16, 128, false, true, false);break;
            case "partial-first": f.Store.SetOperand(0, new MemoryOperand(f.Receiver, null, memory.Addend + 1, 0));break;
            case "partial-last": f.Fields[1].FieldType = _app.SystemTypes.SystemInt64Type;break;
            case "gap": f.Fields[1].Offset++;break;
            case "overlap": f.Fields[1].Offset--;break;
            case "explicit-layout": f.Owner.Attributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout;break;
            case "unknown-field-offset": f.Fields[1].Offset = -1;break;
            case "reference-field": f.Fields[1].FieldType = _app.SystemTypes.SystemObjectType;break;
            case "unknown-source": f.Source.Type = null;break;
            case "narrow-source": f.Source.Type = _app.SystemTypes.SystemInt32Type;break;
            case "pointer-source": f.Source.Type = new PointerTypeAnalysisContext(_app.SystemTypes.SystemInt64Type);break;
            case "memory-source": f.Store.SetOperand(1, new MemoryOperand(f.Source));break;
            case "indexed": f.Store.SetOperand(0, new MemoryOperand(f.Receiver, f.Source, memory.Addend, 1));break;
            case "unknown-owner": f.Receiver.Type = null;break;
            case "reference-slot": f.Receiver.Type = new ByRefTypeAnalysisContext(f.Owner);break;
            case "pointer-to-reference": f.Receiver.Type = new PointerTypeAnalysisContext(f.Owner);break;
            case "noncanonical-boolean": f.Store.SetOperand(1, new Immediate(2));break;
            case "unknown-field-size": f.Fields[1].FieldType = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Unknown", "Extent", _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public);break;
        }
        var before = string.Join("\n", f.Method.ControlFlowGraph!.Instructions);var locals = f.Method.Locals.ToArray();
        Assert.That(Recover(f.Method), Is.False);
        Assert.That(string.Join("\n", f.Method.ControlFlowGraph.Instructions), Is.EqualTo(before));
        Assert.That(f.Method.Locals, Is.EqualTo(locals));
    }
}
