using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class AggregateArrayLoadRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private static LocalVariable Slot(int offset, int version = 0) => new("slot", new Register(null, $"stack_-{-offset:X}", version));
    private static Instruction Move(IOperand to, IOperand from, int width = 0) => new(-1, OpCode.Move, to, from) { MemoryAccessSize = width };
    private sealed record Flow(MethodAnalysisContext Method, MethodAnalysisContext Callee, Block Body,
        List<Instruction> Loads, List<Instruction> Stores, Instruction Call, Instruction Guard, Instruction Scale);

    private Flow Build(bool call, int width = 8, bool reverse = true, int size = 64)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Matrix" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < size / 4; i++) owner.InjectFieldContext("Part" + i, _app.SystemTypes.SystemSingleType, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []); var arrayType = new SzArrayTypeAnalysisContext(type);
        var method = owner.InjectMethodContext("Flow", arrayType, MethodAttributes.Public | MethodAttributes.Static, arrayType, _app.SystemTypes.SystemInt32Type, arrayType);
        var callee = owner.InjectMethodContext("Consume", type, MethodAttributes.Public | MethodAttributes.Static, type);
        var source = L("source", arrayType); var index = L("index", _app.SystemTypes.SystemInt32Type); var dest = L("dest", arrayType);
        var length = L("length", index.Type); var destLength = L("destLength", index.Type);
        var ok = L("ok", _app.SystemTypes.SystemBooleanType); var destOk = L("destOk", ok.Type);
        var bytes = L("bytes", _app.SystemTypes.SystemInt64Type); var pointer = L("pointer"); var destPointer = L("destPointer");
        var guard = new Instruction(-1, OpCode.CheckLessUnsigned, ok, index, length) { IntegerComparisonWidth = 32 };
        var checkSource = new Block { Instructions = [Move(length, new ArrayLength(source)), guard] };
        var checkDest = new Block { Instructions = [Move(destLength, new ArrayLength(dest)), new(-1, OpCode.CheckLessUnsigned, destOk, index, destLength) { IntegerComparisonWidth = 32 }] };
        var scale = new Instruction(-1, OpCode.Multiply, bytes, index, new Immediate(size)) { IntegerArithmeticWidth = 64 };
        var body = new Block { Instructions = [scale, new(-1, OpCode.Add, pointer, source, bytes) { IntegerArithmeticWidth = 64 },
            new(-1, OpCode.Add, destPointer, dest, bytes) { IntegerArithmeticWidth = 64 }] };
        List<Instruction> loads = [], firstStores = [], secondLoads = [], stores = [];
        for (var offset = 0; offset < size; offset += width)
        {
            var lane = L("lane" + offset); var reload = L("reload" + offset); var frame = Slot(-256 + offset, 1);
            loads.Add(Move(lane, new MemoryOperand(pointer, addend: 32 + offset), width));
            firstStores.Add(Move(frame, lane, width)); secondLoads.Add(Move(reload, frame, width));
            stores.Add(Move(call ? Slot(-128 + offset, 1) : new MemoryOperand(destPointer, addend: 32 + offset), reload, width));
        }
        if (reverse) { loads.Reverse(); firstStores.Reverse(); secondLoads.Reverse(); stores.Reverse(); }
        var argument = L("argument"); var result = L("result", type);
        var invoke = new Instruction(-1, OpCode.Call, callee, result, argument);
        body.Instructions.AddRange(loads); body.Instructions.AddRange(firstStores); body.Instructions.AddRange(secondLoads);
        if (call) body.Instructions.Add(Move(argument, new AddressOf(Slot(-128, -1))));
        body.Instructions.AddRange(stores);
        if (call) { body.Instructions.Add(invoke); body.Instructions.Add(Move(new ArrayAccess(dest, index), result)); }
        body.Instructions.Add(new(-1, OpCode.Return, dest));
        var failure = new Block { Instructions = [new(-1, OpCode.Return, dest)] };
        checkSource.Instructions.Add(new(-1, OpCode.ConditionalJump, checkDest, ok)); checkDest.Instructions.Add(new(-1, OpCode.ConditionalJump, body, destOk));
        var cfg = new ISILControlFlowGraph([]); cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, checkSource, checkDest, body, failure, cfg.ExitBlock];
        for (var i = 0; i < cfg.Blocks.Count; i++) cfg.Blocks[i].ID = i;
        void Link(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        Link(cfg.EntryBlock, checkSource); Link(checkSource, checkDest); Link(checkSource, failure);
        Link(checkDest, body); Link(checkDest, failure); Link(body, cfg.ExitBlock); Link(failure, cfg.ExitBlock);
        method.ControlFlowGraph = cfg; method.ParameterLocals = [source, index, dest];
        method.ParameterOperands = [source.Register, index.Register, dest.Register]; method.AnalysisWarnings = [];
        method.Locals = cfg.Instructions.SelectMany(i => MatchContext.ReadLocals(i).Concat(i.Destination is LocalVariable l ? [l] : [])).Distinct().ToList();
        for (var i = 0; i < method.ParameterLocals.Count; i++) method.ParameterLocals[i].Name = method.Parameters[i].ParameterName;
        return new(method, callee, body, loads, stores, invoke, guard, scale);
    }

    [TestCase(4, 4)] [TestCase(8, 4)] [TestCase(8, 8)] [TestCase(12, 4)] [TestCase(16, 4)] [TestCase(16, 8)] [TestCase(16, 16)]
    public void SmallAggregateArrayCopyIsProvedByCompleteBytesNotCallAbiSize(int size, int width)
    {
        var flow = Build(false, width, size: size);
        Assert.That(AggregateArrayLoadRecovery.Run(flow.Method), Is.True);
        DeadCodeEliminator.Run(flow.Method); LocalVariables.RemoveUnused(flow.Method);
        var run = new AggregateExecutionHarness(_app).Emit(flow.Method).GetMethod("Flow")!;
        var type = run.GetParameters()[0].ParameterType.GetElementType()!;
        for (var n = 0; n < 128; n++)
        {
            var source = Array.CreateInstance(type, 3); var destination = Array.CreateInstance(type, 3);
            var values = Enumerable.Range(0, size / 4).Select(i => (object)(float)(n * 133 - i * 73)).ToArray();
            var position = 0; source.SetValue(AggregateExecutionHarness.Make(type, values, ref position), 1);
            run.Invoke(null, [source, 1, destination]);
            Assert.That(AggregateExecutionHarness.Flatten(destination.GetValue(1)!), Is.EqualTo(values));
            Assert.That(AggregateExecutionHarness.Flatten(source.GetValue(1)!), Is.EqualTo(values));
            Assert.That(AggregateExecutionHarness.Flatten(destination.GetValue(0)!), Is.EqualTo(new float[size / 4]));
        }
    }

    [TestCase(true, 8, true, false)] [TestCase(true, 16, false, false)] [TestCase(false, 8, true, false)] [TestCase(false, 16, false, false)]
    [TestCase(true, 8, true, true)] [TestCase(false, 8, true, true)]
    [TestCase(true, 8, true, true, true)] [TestCase(false, 8, false, true, true)]
    [TestCase(true, 8, true, true, true, true)] [TestCase(false, 8, false, true, true, true)]
    [TestCase(true, 8, true, true, true, true, true)] [TestCase(false, 8, false, true, true, true, true)]
    [TestCase(true, 8, true, false, false, false, false, true)]
    [TestCase(true, 8, true, true, false, false, false, true)]
    [TestCase(false, 8, true, false, false, false, false, true)]
    public void CompleteArrayCopiesExecuteAllSixteenFloatBitPatterns(bool call, int width, bool reverse, bool mutateSource, bool interleaved = false, bool retainEvidence = false, bool registeredStride = false, bool wholePipeline = false)
    {
        var f = Build(call, width, reverse);
        if (registeredStride)
        {
            var t = _app.SystemTypes;
            var raw = L("strideRaw", t.SystemInt64Type); var word = L("strideWord", t.SystemInt32Type); var wide = L("strideWide", t.SystemInt64Type);
            f.Body.Instructions.InsertRange(0, [
                new(-1, OpCode.Move, raw, new Immediate(0x100000040)) { IntegerMoveWidth = 64 },
                new(-1, OpCode.Convert, word, t.SystemInt32Type, raw, t.SystemInt64Type),
                new(-1, OpCode.Convert, wide, t.SystemInt64Type, word, t.SystemInt32Type)]);
            f.Scale.SetOperand(2, wide); f.Method.Locals.AddRange([raw, word, wide]);
        }
        if (interleaved)
        {
            foreach (var read in f.Loads)
            {
                var memory = (MemoryOperand)read.Operands[1];
                var address = L("laneAddress" + memory.Addend);
                var snapshot = L("laneSnapshot" + memory.Addend);
                var at = f.Body.Instructions.IndexOf(read);
                f.Body.Instructions.InsertRange(at, [new(-1, OpCode.Add, address, memory.Base!, new Immediate(memory.Addend)) { IntegerArithmeticWidth = 64 }, Move(snapshot, address)]);
                read.SetOperand(1, new MemoryOperand(snapshot));
            }
            var context = new MatchContext(f.Method);
            var before = f.Method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray();
            var proof = new StructValueReadDetector(context).Probe(f.Body, f.Body.Instructions.IndexOf(f.Loads[0]));
            Assert.That(proof, Is.Not.Null);
            Assert.That(proof!.Parts.Count, Is.EqualTo(64 / width));
            Assert.That(f.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before), "Probe must not mutate raw memory operands");
        }
        if (mutateSource)
        {
            var beforeReload = f.Body.Instructions.FindIndex(i => i.Destination is LocalVariable { Name: "reload56" });
            f.Body.Instructions.Insert(beforeReload, Move(new ArrayAccess(f.Method.ParameterLocals[0], f.Method.ParameterLocals[1]),
                new ArrayAccess(f.Method.ParameterLocals[2], f.Method.ParameterLocals[1])));
        }
        if (retainEvidence) f.Method.InstructionEvidence = new(f.Method.ControlFlowGraph!.Instructions);
        if (wholePipeline) LocalVariables.ResolveTypesAndFields(f.Method);
        else Assert.That(AggregateArrayLoadRecovery.Run(f.Method), Is.True);
        Assert.That(AggregateArrayLoadRecovery.Run(f.Method), Is.False);
        if (retainEvidence)
        {
            Assert.That(f.Method.InstructionEvidence!.Recognitions.Count, Is.EqualTo(1));
            Assert.That(f.Method.InstructionEvidence.CacheHits, Is.GreaterThan(0));
        }
        if (!wholePipeline)
            Assert.That(f.Loads.All(i => i.Operands[1] is MemoryOperand), Is.True, "Other lane consumers must retain native reads");
        for (var i = 0; i < 4; i++) DeadCodeEliminator.Run(f.Method);
        SsaSimplifier.Run(f.Method); SsaForm.Remove(f.Method); CopyCoalescer.Run(f.Method); Simplifier.Simplify(f.Method);
        DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Any(i => i.Operands.Any(o => o is MemoryOperand)), Is.False);
        var harness = new AggregateExecutionHarness(_app); var target = harness.Method(f.Callee);
        target.CilMethodBody = new CilMethodBody(); target.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); target.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Method).GetMethod("Flow")!; var type = run.GetParameters()[0].ParameterType.GetElementType()!;
        var random = new Random(9028); int[] edges = [0, int.MinValue, -1, int.MaxValue, 0x7FC00001, 0x7F800000, 1];
        for (var trial = 0; trial < 1000; trial++)
        {
            var source = Array.CreateInstance(type, 4); var dest = Array.CreateInstance(type, 4); var expected = new List<int[]>();
            for (var j = 0; j < 4; j++)
            {
                var bits = Enumerable.Range(0, 16).Select(k => trial % 2 == 0 ? edges[(j + k + trial) % edges.Length] : (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1)).ToArray();
                expected.Add(bits); var at = 0; source.SetValue(AggregateExecutionHarness.Make(type, bits.Select(b => (object)BitConverter.Int32BitsToSingle(b)).ToArray(), ref at), j);
            }
            var index = trial % 6 - 1; Assert.That(run.Invoke(null, [source, index, dest]), Is.SameAs(dest));
            for (var j = 0; j < 4; j++)
            {
                Assert.That(AggregateExecutionHarness.Flatten(dest.GetValue(j)!).Select(v => BitConverter.SingleToInt32Bits((float)v)), Is.EqualTo(index == j ? expected[j] : new int[16]));
                Assert.That(AggregateExecutionHarness.Flatten(source.GetValue(j)!).Select(v => BitConverter.SingleToInt32Bits((float)v)), Is.EqualTo(mutateSource && index == j ? new int[16] : expected[j]));
            }
        }
    }

    [TestCase("missing")] [TestCase("duplicate")] [TestCase("mixed_source")] [TestCase("ordered")]
    [TestCase("width")] [TestCase("stride")] [TestCase("signed_guard")] [TestCase("call_between_reads")]
    [TestCase("write_between_reads")] [TestCase("overwritten_frame")] [TestCase("partial_argument")]
    [TestCase("signed_load")] [TestCase("changed_array")] [TestCase("changed_index")]
    [TestCase("factor_clobber")] [TestCase("factor_float")] [TestCase("factor_late")]
    [TestCase("factor_ordered")] [TestCase("factor_mismatch")]
    public void UnprovedCopiesKeepNativeArguments(string kind)
    {
        var f = Build(true); var body = f.Body.Instructions;
        if (kind.StartsWith("factor_", StringComparison.Ordinal))
        {
            var factor = L("factor", _app.SystemTypes.SystemInt64Type);
            var load = new Instruction(-1, OpCode.Move, factor, new Immediate(kind == "factor_mismatch" ? 32 : 64)) { IntegerMoveWidth = 64 };
            body.Insert(kind == "factor_late" ? body.IndexOf(f.Scale) + 1 : 0, load);
            f.Scale.SetOperand(2, factor); f.Method.Locals.Add(factor);
            if (kind == "factor_float") factor.Type = _app.SystemTypes.SystemDoubleType;
            if (kind == "factor_clobber") body.Insert(0, Move(factor, new Immediate(64)));
            if (kind == "factor_ordered") load.NativeMemoryAccess = new(8, 64, false, false, true);
        }
        switch (kind)
        {
            case "missing": body.Remove(f.Loads[0]); break;
            case "duplicate": f.Loads[0].SetOperand(1, f.Loads[1].Operands[1]); break;
            case "mixed_source": f.Loads[0].SetOperand(1, new MemoryOperand(L("unknown"), addend: 32)); break;
            case "ordered": f.Loads[0].NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "width": f.Loads[0].NativeMemoryAccess = new(4, 64, false, false, false); break;
            case "stride": f.Scale.IntegerArithmeticWidth = 0; break;
            case "signed_guard": f.Guard.OpCode = OpCode.CheckLess; break;
            case "call_between_reads": body.Insert(body.IndexOf(f.Loads[1]), new(-1, OpCode.CallVoid, new Immediate(99))); break;
            case "write_between_reads": body.Insert(body.IndexOf(f.Loads[1]), Move(new MemoryOperand(L("unknown")), new Immediate(7), 8)); break;
            case "overwritten_frame": body.Insert(body.IndexOf(f.Call), Move(Slot(-124, 9), new Immediate(7), 4)); break;
            case "partial_argument": body.Remove(f.Stores[0]); break;
            case "signed_load": f.Loads[0].NativeMemoryAccess = new(8, 64, true, false, false); break;
            case "changed_array": body.Insert(body.IndexOf(f.Loads[1]), Move(f.Method.ParameterLocals[0], f.Method.ParameterLocals[2])); break;
            case "changed_index": body.Insert(body.IndexOf(f.Loads[1]), Move(f.Method.ParameterLocals[1], new Immediate(2))); break;
        }
        var argument = f.Call.Operands[2];
        Assert.That(AggregateArrayLoadRecovery.Run(f.Method), Is.False);
        Assert.That(f.Call.Operands[2], Is.SameAs(argument));
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Any(i => i.AggregateStoreSize > 0), Is.False);
    }

    [TestCase(false)] [TestCase(true)]
    public void NativeArrayStoresMustNotUseAnInvalidatedFrameCopy(bool unknownCall)
    {
        var f = Build(false);
        var beforeReload = f.Body.Instructions.FindIndex(i => i.Destination is LocalVariable { Name: "reload56" });
        f.Body.Instructions.Insert(beforeReload, unknownCall ? new(-1, OpCode.CallVoid, new Immediate(99))
            : Move(Slot(-252, 9), new Immediate(7), 4));
        Assert.That(AggregateArrayLoadRecovery.Run(f.Method), Is.False);
        Assert.That(f.Stores.All(i => i.Operands[0] is MemoryOperand), Is.True);
    }

    [TestCase(false)] [TestCase(true)]
    public void NarrowIntegerToFloatTransferCannotSupplyAnEightByteLane(bool call)
    {
        var f = Build(call);
        var store = f.Body.Instructions.First(i => i.Destination is LocalVariable slot && FrameSlots.OffsetOf(slot) != null);
        var narrowed = L("narrowed", _app.SystemTypes.SystemSingleType);
        var transfer = Move(narrowed, store.Operands[1]); transfer.IntegerToFloatBitMoveWidth = 32;
        f.Body.Instructions.Insert(f.Body.Instructions.IndexOf(store), transfer); store.SetOperand(1, narrowed);
        Assert.That(AggregateArrayLoadRecovery.Run(f.Method), Is.False);
    }
}
