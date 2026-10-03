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

namespace Cpp2IL.Core.Tests.Analysis;

public class AggregateArrayStoreRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private sealed record Flow(MethodAnalysisContext Method, Instruction Store, Instruction Scale, Instruction Compare, Block Guard, Block Success,
        LocalVariable Array, LocalVariable Index, LocalVariable Narrow, LocalVariable Bytes, LocalVariable Value);
    private Flow Build(int size, bool shift = false, bool privateFields = false)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Cell" + size,
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        if (size is 4 or 8)
            for (var i = 0; i < size / 4; i++)
                owner.InjectFieldContext("Part" + i, _app.SystemTypes.SystemInt32Type, privateFields ? FieldAttributes.Private : FieldAttributes.Public);
        else for (var i = 0; i < size / 8; i++) owner.InjectFieldContext("Part" + i, _app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var array = L("array", new SzArrayTypeAnalysisContext(type)); var index = L("index", _app.SystemTypes.SystemInt32Type);
        var value = L("value", type); var length = L("length", _app.SystemTypes.SystemInt32Type); var condition = L("condition", _app.SystemTypes.SystemBooleanType);
        var narrow = L("word", index.Type); var wide = L("extended", _app.SystemTypes.SystemInt64Type); var bytes = L("bytes", wide.Type);
        var host = privateFields ? new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "CopyHost" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public) : owner;
        var method = host.InjectMethodContext("Store", array.Type!, MethodAttributes.Public | MethodAttributes.Static, array.Type!, index.Type!, type);
        var comparison = new Instruction(1, OpCode.CheckLessUnsigned, condition, index, length) { IntegerComparisonWidth = 32 };
        var guard = new Block { Instructions = [new(0, OpCode.Move, length, new ArrayLength(array)), comparison] };
        var scale = new Instruction(5, shift ? OpCode.ShiftLeft : OpCode.Multiply, bytes, wide, new Immediate(shift ? 5 : size))
            { IntegerShiftWidth = 64, IntegerArithmeticWidth = 64 };
        var store = new Instruction(6, OpCode.Move, new MemoryOperand(array, bytes, 32), value) { AggregateStoreSize = size };
        var success = new Block { Instructions = [new(3, OpCode.Convert, narrow, index.Type!, index), new(4, OpCode.Convert, wide, wide.Type!, narrow), scale, store, new(7, OpCode.Return, array)] };
        var failure = new Block { Instructions = [new(8, OpCode.Return, array)] };
        guard.Instructions.Add(new(2, OpCode.ConditionalJump, success, condition));
        var cfg = new ISILControlFlowGraph([]);cfg.EntryBlock.Successors.Clear();cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, guard, success, failure, cfg.ExitBlock];
        for (var i = 0; i < cfg.Blocks.Count; i++) cfg.Blocks[i].ID = i;
        void Link(Block from, Block to) { from.Successors.Add(to);to.Predecessors.Add(from); }
        Link(cfg.EntryBlock, guard); Link(guard, success); Link(guard, failure); Link(success, cfg.ExitBlock); Link(failure, cfg.ExitBlock);
        method.ControlFlowGraph = cfg; method.Locals = [array, index, value, length, condition, narrow, wide, bytes];
        method.ParameterLocals = [array, index, value]; method.AnalysisWarnings = [];
        for (var i = 0; i < method.ParameterLocals.Count; i++) method.ParameterLocals[i].Name = method.Parameters[i].ParameterName;
        return new(method, store, scale, comparison, guard, success, array, index, narrow, bytes, value);
    }

    [TestCase(24, false)] [TestCase(32, false)] [TestCase(32, true)] [TestCase(40, false)]
    [TestCase(24, false, true)] [TestCase(40, false, true)]
    public void ExecutedIlStoresEveryFieldAndPreservesOtherElementsAndOutOfRangePaths(int size, bool shift, bool explicitSource = false)
    {
        var flow = Build(size, shift);
        if (explicitSource)
            foreach (var conversion in flow.Success.Instructions.Where(i => i.OpCode == OpCode.Convert))
                conversion.SetOperands([.. conversion.Operands, ((LocalVariable)conversion.Operands[2]).Type!]);
        Assert.That(AggregateArrayStoreRecovery.Run(flow.Method), Is.True);
        Assert.That(flow.Store.Operands[0], Is.TypeOf<ArrayAccess>());
        Assert.That(((ArrayAccess)flow.Store.Operands[0]).Index, Is.SameAs(flow.Narrow));
        Assert.That(AggregateArrayStoreRecovery.Run(flow.Method), Is.False);
        DeadCodeEliminator.Run(flow.Method); LocalVariables.RemoveUnused(flow.Method);
        var run = new AggregateExecutionHarness(_app).Emit(flow.Method).GetMethod("Store")!;
        var cellType = run.GetParameters()[2].ParameterType; var random = new Random(262);
        for (var trial = 0; trial < 3000; trial++)
        {
            var length = random.Next(0, 15);var array = Array.CreateInstance(cellType, length);
            var expected = new List<object[]>();
            object[] Values() => Enumerable.Range(0, size / 8).Select(_ => (object)random.NextInt64(long.MinValue, long.MaxValue)).ToArray();
            for (var i = 0; i < length; i++) { var values = Values();expected.Add(values);var at = 0;array.SetValue(AggregateExecutionHarness.Make(cellType, values, ref at), i); }
            var incoming = Values();var pos = 0;var value = AggregateExecutionHarness.Make(cellType, incoming, ref pos);
            var index = (trial % 7) switch { 0 => -1, 1 => int.MinValue, 2 => int.MaxValue, 3 => length, _ => random.Next(0, System.Math.Max(length, 1)) };
            if ((uint)index < (uint)length) expected[index] = incoming;
            Assert.That(run.Invoke(null, [array, index, value]), Is.SameAs(array));
            for (var i = 0; i < length; i++) Assert.That(AggregateExecutionHarness.Flatten(array.GetValue(i)!), Is.EqualTo(expected[i]));
            Assert.That(AggregateExecutionHarness.Flatten(value), Is.EqualTo(incoming));
        }
    }

    [TestCase(4, false)] [TestCase(4, true)] [TestCase(8, false)] [TestCase(8, true)]
    public void SignedAndUnsignedRegisterBitsStoreTheSameCompleteElement(int width, bool unsigned)
    {
        var flow = Build(width); var t = _app.SystemTypes;
        var bitsType = width == 4 ? unsigned ? t.SystemUInt32Type : t.SystemInt32Type
            : unsigned ? t.SystemUInt64Type : t.SystemInt64Type;
        flow.Value.Type = bitsType; flow.Method.Parameters[2].ParameterType = bitsType;
        flow.Store.AggregateStoreSize = 0; flow.Store.MemoryAccessSize = width;
        flow.Store.NativeMemoryAccess = new(width, width * 8, false, false, false);
        foreach (var conversion in flow.Success.Instructions.Where(i => i.OpCode == OpCode.Convert))
            conversion.SetOperands([.. conversion.Operands, ((LocalVariable)conversion.Operands[2]).Type!]);
        Assert.That(AggregateArrayStoreRecovery.Run(flow.Method), Is.True);
        Assert.That(flow.Store.Operands[0], Is.TypeOf<ArrayAccess>());
        DeadCodeEliminator.Run(flow.Method); LocalVariables.RemoveUnused(flow.Method);
        var run = new AggregateExecutionHarness(_app).Emit(flow.Method).GetMethod("Store")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        foreach (var raw in new[] { 0UL, 1UL, ulong.MaxValue, 0x80000000UL, 0x8000000000000000UL, 0x123456789ABCDEF0UL })
        foreach (var index in new[] { -1, 0, 1, 2, int.MinValue, int.MaxValue })
        {
            var array = Array.CreateInstance(element, 2);
            object input = width == 4 ? unsigned ? (object)(uint)raw : (int)raw : unsigned ? raw : (long)raw;
            Assert.That(run.Invoke(null, [array, index, input]), Is.SameAs(array));
            for (var i = 0; i < 2; i++)
            {
                var fields = AggregateExecutionHarness.Flatten(array.GetValue(i)!).ToArray();
                Assert.That(fields[0], Is.EqualTo(i == index ? (int)raw : 0));
                if (width == 8) Assert.That(fields[1], Is.EqualTo(i == index ? (int)(raw >> 32) : 0));
            }
        }
    }

    [Test]
    public void ADeclaredFloatingSourceDoesNotProveAnIntegerIndexIdentity()
    {
        var flow = Build(24);
        var conversion = flow.Success.Instructions[0];
        conversion.SetOperands([.. conversion.Operands, _app.SystemTypes.SystemSingleType]);
        Assert.That(AggregateArrayStoreRecovery.Run(flow.Method), Is.False);
    }

    [TestCase(false, false), TestCase(false, true), TestCase(true, false), TestCase(true, true)]
    public void ElementCopyPreservesPrivateFieldsAndTheOriginalReadSnapshot(bool alias, bool mutateSource)
    {
        var f = Build(8, privateFields: true); var t = _app.SystemTypes;
        var element = ((SzArrayTypeAnalysisContext)f.Array.Type!).ElementType;
        f.Value.Type = f.Array.Type; f.Method.Parameters[2].ParameterType = f.Array.Type!;
        var bits = L("bits", t.SystemInt64Type); var cleared = L("cleared", element);
        var sourceIndex = L("sourceIndex", t.SystemInt32Type);
        f.Method.Locals.AddRange([bits, cleared, sourceIndex]);
        var read = new Instruction(-1, OpCode.Move, bits, new MemoryOperand(f.Value, f.Bytes, 40))
            { Address = 0x9004, MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
        f.Success.Instructions.Insert(f.Success.Instructions.IndexOf(f.Store), read);
        if (mutateSource)
            f.Success.Instructions.InsertRange(f.Success.Instructions.IndexOf(f.Store), [
                new(-1, OpCode.Add, sourceIndex, f.Index, new Immediate(1)) { IntegerArithmeticWidth = 32 },
                new(-1, OpCode.Move, new ArrayAccess(f.Value, sourceIndex), cleared)]);
        f.Store.SetOperand(1, bits); f.Store.AggregateStoreSize = 0; f.Store.MemoryAccessSize = 8;
        f.Store.NativeMemoryAccess = new(8, 64, false, false, false);
        Assert.That(AggregateArrayStoreRecovery.Run(f.Method), Is.True);
        Assert.That(read.Operands[1], Is.TypeOf<ArrayAccess>());
        Assert.That(f.Store.Operands[1], Is.SameAs(bits));
        Assert.That(read.Address, Is.EqualTo(0x9004));
        Assert.That(f.Method.ControlFlowGraph!.Instructions.SelectMany(i => i.Operands).OfType<FieldReference>(), Is.Empty);
        DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app, preserveFieldVisibility: true).Emit(f.Method).GetMethod("Store")!;
        var cell = run.GetParameters()[0].ParameterType.GetElementType()!;
        var members = cell.GetFields(BindingFlags.NonPublic | BindingFlags.Instance).OrderBy(x => x.Name).ToArray();
        Assert.That(members.Length, Is.EqualTo(2));
        for (var index = 0; index < 7; index++)
        for (var seed = 0; seed < 32; seed++)
        {
            var destination = Array.CreateInstance(cell, 8);
            var source = alias ? destination : Array.CreateInstance(cell, 8);
            for (var i = 0; i < 8; i++)
            {
                var value = Activator.CreateInstance(cell)!;
                members[0].SetValue(value, unchecked(int.MinValue + seed * 17 + i));
                members[1].SetValue(value, unchecked(int.MaxValue - seed * 31 - i));
                source.SetValue(value, i);
            }
            var expected = source.GetValue(index + 1)!;
            Assert.That(run.Invoke(null, [destination, index, source]), Is.SameAs(destination));
            foreach (var field in members) Assert.That(field.GetValue(destination.GetValue(index)), Is.EqualTo(field.GetValue(expected)));
            if (mutateSource) foreach (var field in members) Assert.That(field.GetValue(source.GetValue(index + 1)), Is.EqualTo(0));
        }
        Assert.That(() => run.Invoke(null, [Array.CreateInstance(cell, 1), 0, Array.CreateInstance(cell, 1)]),
            Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<IndexOutOfRangeException>());
    }

    [TestCase("narrow"), TestCase("ordered"), TestCase("shared-bits")]
    public void ElementCopyDoesNotRetypePartialOrSharedNativeBits(string fault)
    {
        var f = Build(8); var t = _app.SystemTypes;
        f.Value.Type = f.Array.Type; f.Method.Parameters[2].ParameterType = f.Array.Type!;
        var bits = L("bits", t.SystemInt64Type); var observed = L("observed", t.SystemInt64Type);
        f.Method.Locals.AddRange([bits, observed]);
        var width = fault == "narrow" ? 4 : 8;
        var read = new Instruction(-1, OpCode.Move, bits, new MemoryOperand(f.Value, f.Bytes, 32))
            { MemoryAccessSize = width, NativeMemoryAccess = new(width, width * 8, false, false, fault == "ordered") };
        f.Success.Instructions.Insert(f.Success.Instructions.IndexOf(f.Store), read);
        if (fault == "shared-bits") f.Success.Instructions.Insert(f.Success.Instructions.IndexOf(f.Store),
            new(-1, OpCode.Xor, observed, bits, new Immediate(123)) { IntegerArithmeticWidth = 64 });
        f.Store.SetOperand(1, bits); f.Store.AggregateStoreSize = 0; f.Store.MemoryAccessSize = 8;
        f.Store.NativeMemoryAccess = new(8, 64, false, false, false);
        AggregateArrayStoreRecovery.Run(f.Method);
        Assert.That(read.Operands[1], Is.TypeOf<MemoryOperand>());
        Assert.That(bits.Type, Is.SameAs(t.SystemInt64Type));
    }

    [TestCase(64, true)] [TestCase(32, false)] [TestCase(0, false)]
    public void UntypedNativeIndexRequiresAFullWidthRangeProof(int comparisonWidth, bool expected)
    {
        var flow = Build(32);
        flow.Index.Type = null;
        flow.Scale.SetOperand(1, flow.Index);
        flow.Compare.IntegerComparisonWidth = comparisonWidth;
        Assert.That(AggregateArrayStoreRecovery.Run(flow.Method), Is.EqualTo(expected));
        if (expected) Assert.That(((ArrayAccess)flow.Store.Operands[0]).Index, Is.SameAs(flow.Index));
    }

    [TestCase("partial")] [TestCase("wrong_stride")] [TestCase("narrow_scale")] [TestCase("unknown_width")]
    [TestCase("wrong_header")] [TestCase("signed_guard")] [TestCase("unknown_guard_width")]
    [TestCase("different_index")] [TestCase("different_array")] [TestCase("bypass")]
    [TestCase("escaped_index")] [TestCase("scaled_index_escape")] [TestCase("late_scale")]
    [TestCase("narrow_address")] [TestCase("unknown_address_width")] [TestCase("escaped_address")] [TestCase("floating_index")]
    public void MissingOrConflictingByteAndRangeProofsKeepTheRawStore(string kind)
    {
        var flow = Build(32);
        switch (kind)
        {
            case "partial":flow.Store.AggregateStoreSize = 24;break;
            case "wrong_stride":flow.Scale.SetOperand(2, new Immediate(24));break;
            case "narrow_scale":flow.Scale.IntegerArithmeticWidth = 32;break;
            case "unknown_width":flow.Scale.IntegerArithmeticWidth = 0;break;
            case "wrong_header":flow.Store.SetOperand(0, new MemoryOperand(flow.Array, flow.Bytes, 24));break;
            case "signed_guard":flow.Compare.OpCode = OpCode.CheckLess;flow.Compare.IntegerComparisonWidth = 32;break;
            case "unknown_guard_width":flow.Compare.IntegerComparisonWidth = 0;break;
            case "different_index":flow.Compare.SetOperand(1, L("other", flow.Index.Type));break;
            case "different_array":flow.Guard.Instructions[0].SetOperand(1, new ArrayLength(L("other", flow.Array.Type)));break;
            case "bypass":flow.Method.ControlFlowGraph!.EntryBlock.Successors.Add(flow.Success);flow.Success.Predecessors.Add(flow.Method.ControlFlowGraph.EntryBlock);break;
            case "escaped_index":flow.Guard.Instructions.Insert(0, new(-1, OpCode.CallVoid, new Immediate(99), new AddressOf(flow.Index)));break;
            case "scaled_index_escape":flow.Success.Instructions.Insert(3, new(-1, OpCode.CallVoid, new Immediate(99), new AddressOf(flow.Bytes)));break;
            case "late_scale":flow.Success.Instructions.Remove(flow.Scale);flow.Success.Instructions.Insert(3, flow.Scale);break;
            case "floating_index":flow.Index.Type = _app.SystemTypes.SystemSingleType;break;
            case "narrow_address":case "unknown_address_width":case "escaped_address":
                var address = L("address");
                flow.Success.Instructions.Insert(3, new(90, OpCode.Add, address, flow.Array, flow.Bytes)
                    { IntegerArithmeticWidth = kind == "narrow_address" ? 32 : kind == "unknown_address_width" ? 0 : 64 });
                flow.Store.SetOperand(0, new MemoryOperand(address, addend: 32));
                if (kind == "escaped_address") flow.Success.Instructions.Insert(4, new(91, OpCode.CallVoid, new Immediate(99), new AddressOf(address)));
                break;
        }
        Assert.That(AggregateArrayStoreRecovery.Run(flow.Method), Is.False);
        ArrayRecovery.Run(flow.Method);
        Assert.That(flow.Store.Operands[0], Is.TypeOf<MemoryOperand>(), "legacy scalar rules cannot bypass the rejected whole-value proof");
    }

    [TestCase(false)] [TestCase(true)]
    public void WordGuardMatchesARegisterExtensionAndKeepsTheCapturedFieldValue(bool fieldSource)
    {
        var flow = Build(24);
        var wide = (LocalVariable)flow.Scale.Operands[1];
        flow.Success.Instructions.RemoveRange(0, 2);
        IOperand source = flow.Index;
        if (fieldSource)
        {
            var holder = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "IndexHolder",
                _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            var field = holder.InjectFieldContext("Offset", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
            flow.Index.Type = holder; flow.Method.Parameters[1].ParameterType = holder;
            source = new FieldReference(field, flow.Index, 0);
            flow.Success.Instructions.Insert(0, new(-1, OpCode.Move, source, new Immediate(int.MaxValue)));
        }
        flow.Guard.Instructions.Insert(1, new(-1, OpCode.Convert, wide, wide.Type!, source));
        flow.Compare.SetOperand(1, wide);
        Assert.That(AggregateArrayStoreRecovery.Run(flow.Method), Is.True);
        DeadCodeEliminator.Run(flow.Method); LocalVariables.RemoveUnused(flow.Method);
        var run = new AggregateExecutionHarness(_app).Emit(flow.Method).GetMethod("Store")!;
        var cell = run.GetParameters()[2].ParameterType; var random = new Random(310);
        for (var trial = 0; trial < 3000; trial++)
        {
            var length = random.Next(0, 15); var array = Array.CreateInstance(cell, length);
            var index = (trial % 7) switch { 0 => -1, 1 => int.MinValue, 2 => int.MaxValue, 3 => length, _ => random.Next(0, 15) };
            object argument = index;
            if (fieldSource) { argument = Activator.CreateInstance(run.GetParameters()[1].ParameterType)!; argument.GetType().GetField("Offset")!.SetValue(argument, index); }
            object[] leaves = [random.NextInt64(), random.NextInt64(), random.NextInt64()]; var at = 0;
            var incoming = AggregateExecutionHarness.Make(cell, leaves, ref at);
            Assert.That(run.Invoke(null, [array, argument, incoming]), Is.SameAs(array));
            for (var i = 0; i < length; i++) Assert.That(AggregateExecutionHarness.Flatten(array.GetValue(i)!),
                Is.EqualTo(i == index ? leaves : new object[] { 0L, 0L, 0L }));
        }
    }

    [TestCase(32, false)] [TestCase(64, true)]
    public void AnArbitraryWideIndexNeedsAFullWidthGuard(int comparisonWidth, bool expected)
    {
        var flow = Build(24);
        flow.Index.Type = _app.SystemTypes.SystemInt64Type; flow.Method.Parameters[1].ParameterType = flow.Index.Type;
        flow.Compare.IntegerComparisonWidth = comparisonWidth;
        flow.Success.Instructions.RemoveRange(0, 2); flow.Scale.SetOperand(1, flow.Index);
        Assert.That(AggregateArrayStoreRecovery.Run(flow.Method), Is.EqualTo(expected));
        if (!expected) return;
        DeadCodeEliminator.Run(flow.Method); LocalVariables.RemoveUnused(flow.Method);
        var run = new AggregateExecutionHarness(_app).Emit(flow.Method).GetMethod("Store")!;
        var cell = run.GetParameters()[2].ParameterType;
        foreach (var index in new[] { long.MinValue, -1L, 0, 1, 2, int.MaxValue, 0x100000001L, long.MaxValue })
        {
            var array = Array.CreateInstance(cell, 2); var at = 0;
            object[] leaves = [7L, 8L, 9L]; var incoming = AggregateExecutionHarness.Make(cell, leaves, ref at);
            Assert.That(run.Invoke(null, [array, index, incoming]), Is.SameAs(array));
            for (var i = 0; i < 2; i++) Assert.That(AggregateExecutionHarness.Flatten(array.GetValue(i)!),
                Is.EqualTo(i == index ? leaves : new object[] { 0L, 0L, 0L }));
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void NativePointerSumCanBeResolvedBeforeTheLoopIndexHasAType(bool unknownIndexType)
    {
        var flow = Build(32, true);var address = L("address");
        flow.Success.Instructions.Insert(3, new(90, OpCode.Add, address, flow.Array, flow.Bytes) { IntegerArithmeticWidth = 64 });
        flow.Store.SetOperand(0, new MemoryOperand(address, addend: 32));
        if (unknownIndexType) flow.Index.Type = null;
        Assert.That(AggregateArrayStoreRecovery.Run(flow.Method), Is.True);
        Assert.That(((ArrayAccess)flow.Store.Operands[0]).Index, Is.SameAs(flow.Narrow));
    }

    [TestCase(0x8B021420U, 64)] [TestCase(0x0B021420U, 32)]
    public void ShiftedRegisterAddressArithmeticCarriesItsNativeWidth(uint encoding, int width)
    {
        var native = Disassembler.Disassemble(BitConverter.GetBytes(encoding), 0x1000).Single();
        var method = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Shift", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, []);
        List<Instruction> lifted = [];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native, [native], 0, lifted, [], method);
        Assert.That(lifted.Single(i => i.OpCode == OpCode.ShiftLeft).IntegerShiftWidth, Is.EqualTo(width));
    }

    [TestCase(4, true)] [TestCase(8, false)]
    public void NativeIntegerBitsCanInitializeAValueArrayElement(int size, bool untypedRegister)
    {
        var flow = Build(size);
        var integer = size == 4 ? _app.SystemTypes.SystemInt32Type : _app.SystemTypes.SystemInt64Type;
        flow.Value.Type = untypedRegister ? null : integer;
        flow.Method.Parameters[2].ParameterType = integer;
        flow.Store.AggregateStoreSize = 0;
        flow.Store.MemoryAccessSize = size;
        flow.Store.NativeMemoryAccess = new(size, size * 8, false, false, false);
        Assert.That(AggregateArrayStoreRecovery.Run(flow.Method), Is.True);
        Assert.That(flow.Store.Operands[0], Is.TypeOf<ArrayAccess>());
        Assert.That(((LocalVariable)flow.Store.Operands[1]).Type,
            Is.SameAs(((SzArrayTypeAnalysisContext)flow.Array.Type!).ElementType));
        if (size == 4)
            Assert.That(flow.Success.Instructions.Any(i => i.OpCode == OpCode.ReadLocal), Is.True);
        DeadCodeEliminator.Run(flow.Method);
        LocalVariables.RemoveUnused(flow.Method);
        var run = new AggregateExecutionHarness(_app).Emit(flow.Method).GetMethod("Store")!;
        var cell = run.GetParameters()[0].ParameterType.GetElementType()!;
        var array = Array.CreateInstance(cell, 3);
        object bits = size == 4 ? (object)unchecked((int)0xFEDCBA98U) : unchecked((long)0xFEDCBA9876543210UL);
        Assert.That(run.Invoke(null, [array, 1, bits]), Is.SameAs(array));
        Assert.That(cell.GetField("Part0")!.GetValue(array.GetValue(1)),
            Is.EqualTo(size == 4 ? (int)bits : unchecked((int)(long)bits)));
        if (size == 8)
            Assert.That(cell.GetField("Part1")!.GetValue(array.GetValue(1)),
                Is.EqualTo(unchecked((int)((long)bits >> 32))));
        Assert.That(cell.GetField("Part0")!.GetValue(array.GetValue(0)), Is.EqualTo(0));
        Assert.That(cell.GetField("Part0")!.GetValue(array.GetValue(2)), Is.EqualTo(0));
    }

    [Test]
    public void PrimitiveArrayKeepsItsOrdinaryScalarStore()
    {
        var flow = Build(4);
        flow.Array.Type = new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemInt32Type);
        flow.Value.Type = _app.SystemTypes.SystemInt32Type;
        flow.Store.AggregateStoreSize = 0;
        flow.Store.MemoryAccessSize = 4;
        flow.Store.NativeMemoryAccess = new(4, 32, false, false, false);
        Assert.That(AggregateArrayStoreRecovery.Run(flow.Method), Is.True);
        Assert.That(flow.Store.Operands[0], Is.TypeOf<ArrayAccess>());
        Assert.That(flow.Store.Operands[1], Is.SameAs(flow.Value));
        Assert.That(flow.Success.Instructions.Any(i => i.OpCode == OpCode.ReadLocal), Is.False);
    }
}
