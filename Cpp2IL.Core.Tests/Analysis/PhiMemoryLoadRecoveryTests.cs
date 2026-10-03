using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Disarm;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class PhiMemoryLoadRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private static void Edge(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
    private TypeAnalysisContext Type(string shape) => shape switch
    { "reference" => _app.SystemTypes.SystemStringType, "double" => _app.SystemTypes.SystemDoubleType, _ => _app.SystemTypes.SystemInt64Type };
    private sealed record Flow(InjectedMethodAnalysisContext Method, Block Start, Block Array, Block Fallback, Block Join, Block Early,
        LocalVariable Items, LocalVariable FallbackValue, LocalVariable UseArray, LocalVariable Continue, LocalVariable Pointer, Instruction Phi, Instruction Load);
    private Flow Build(string shape, string mode, int index)
    {
        var t = _app.SystemTypes; var type = Type(shape);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "SelectedLoad" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static,
            new SzArrayTypeAnalysisContext(type), type, t.SystemBooleanType, t.SystemBooleanType);
        var args = method.Parameters.Select(p => L(p.ParameterName, p.ParameterType)).ToArray();
        var cell = L("phiLoad0", type); var localAddress = L("localAddress"); var arrayAddress = L("arrayAddress");
        var localCopy = L("localCopy"); var pointer = L("selected"); var result = L("loaded", type); var stop = L("stop", t.SystemBooleanType);
        var cfg = new ISILControlFlowGraph([]);
        var start = new Block { ID = 2 }; var array = new Block { ID = 3 }; var fallback = new Block { ID = 4 };
        var join = new Block { ID = 5 }; var early = new Block { ID = 6 };
        start.Instructions = [new(-1, OpCode.Move, cell, args[1]), new(-1, OpCode.Move, localAddress, new AddressOf(cell)), new(-1, OpCode.ConditionalJump, array, args[2])];
        array.Instructions = [new(-1, OpCode.Add, arrayAddress, args[0], new Immediate(32 + index * 8)) { IntegerArithmeticWidth = 64 }];
        if (mode == "taken") array.Instructions.Add(new(-1, OpCode.ConditionalJump, join, args[3]));
        else if (mode == "fallthrough") array.Instructions.AddRange([new(-1, OpCode.Not, stop, args[3]), new(-1, OpCode.ConditionalJump, early, stop)]);
        else array.Instructions.Add(new(-1, OpCode.Jump, join));
        fallback.Instructions = [new(-1, OpCode.Move, localCopy, localAddress) { IntegerMoveWidth = 64 }, new(-1, OpCode.Jump, join)];
        var phi = new Instruction(-1, OpCode.Phi, pointer, arrayAddress, localCopy);
        var load = new Instruction(40, OpCode.Move, result, new MemoryOperand(pointer))
            { Address = 0x5000, MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, shape == "double", false) };
        join.Instructions = [phi, load, new(-1, OpCode.Return, result)]; early.Instructions = [new(-1, OpCode.Return, args[1])];
        Edge(cfg.EntryBlock, start); Edge(start, array); Edge(start, fallback); Edge(array, join); if (mode != "single") Edge(array, early);
        Edge(fallback, join); Edge(join, cfg.ExitBlock); Edge(early, cfg.ExitBlock);
        cfg.Blocks.AddRange([start, array, fallback, join, early]); method.ControlFlowGraph = cfg;
        method.ParameterLocals = args.ToList(); method.AnalysisWarnings = [];
        method.Locals = cfg.Instructions.SelectMany(MatchContext.ReadLocals).Concat(cfg.Instructions.Select(i => i.Destination).OfType<LocalVariable>()).Concat(args).Distinct().ToList();
        return new(method, start, array, fallback, join, early, args[0], args[1], args[2], args[3], pointer, phi, load);
    }
    private static void Cleanup(MethodAnalysisContext method)
    {
        for (var round = 0; round < 3; round++)
        {
            PointerStoreFolding.Run(method); ArrayRecovery.Run(method); LocalVariables.ResolveTypesAndFields(method);
            SsaSimplifier.Run(method); ConstantFolder.Run(method); DeadCodeEliminator.Run(method);
        }
        SsaForm.Remove(method); CopyCoalescer.Run(method); Simplifier.Simplify(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
    }

    [Test, Combinatorial]
    public void SelectedStoreRunsAfterTheBranchAndOnlyOnItsTakenEdge(
        [Values("single", "taken", "fallthrough")] string mode, [Values] bool parameterSource)
    {
        var f = Build("long", mode, 0);
        var cell = (LocalVariable)f.Start.Instructions[0].Destination!;
        f.Load.SetOperands(new MemoryOperand(f.Pointer), parameterSource ? f.FallbackValue : new Immediate(-711));
        f.Join.Instructions[^1].SetOperands(cell);
        Assert.That(PhiMemoryLoadRecovery.Run(f.Method), Is.True);
        Assert.That(f.Load.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(PhiMemoryLoadRecovery.Run(f.Method), Is.False);
        Cleanup(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        foreach (var choose in new[] { false, true })
        foreach (var go in new[] { false, true })
        foreach (var length in new[] { -1, 0, 2 })
        {
            long[]? array = length < 0 ? null : Enumerable.Repeat(891L, length).ToArray();
            var writesArray = choose && (mode == "single" || go);
            object? result = null; Exception? error = null;
            try { result = run.Invoke(null, [array, 373L, choose, go]); }
            catch (TargetInvocationException failure) { error = failure.InnerException; }
            if (writesArray && length <= 0)
            {
                Assert.That(error, length < 0 ? Is.TypeOf<NullReferenceException>() : Is.TypeOf<IndexOutOfRangeException>());
                continue;
            }
            Assert.That(error, Is.Null);
            var replacement = parameterSource ? 373L : -711L;
            Assert.That(result, Is.EqualTo(choose ? 373L : replacement));
            if (length == 2)
            {
                Assert.That(array![0], Is.EqualTo(writesArray ? replacement : 891L));
                Assert.That(array[1], Is.EqualTo(891L));
            }
        }
    }

    [TestCase("join-value")] [TestCase("redefined-parameter")]
    [TestCase("ordered")] [TestCase("field-source")]
    public void StoreDoesNotMoveUnprovedValuesOrEffectsOntoIncomingEdges(string shape)
    {
        var f = Build("long", "taken", 0);
        IOperand source = f.FallbackValue;
        if (shape is "join-value" or "redefined-parameter")
        {
            var value = shape == "redefined-parameter" ? f.FallbackValue : L("joinOnly", _app.SystemTypes.SystemInt64Type);
            f.Method.Locals.Add(value);
            f.Join.Instructions.Insert(1, new(-1, OpCode.Move, value, new Immediate(5)));
            source = value;
        }
        if (shape == "ordered") f.Load.NativeMemoryAccess = new(8, 64, false, false, true);
        if (shape == "field-source") source = new MemoryOperand(f.Items, addend: 32);
        f.Load.SetOperands(new MemoryOperand(f.Pointer), source);
        var before = string.Join("\n", f.Method.ControlFlowGraph!.Instructions);
        Assert.That(PhiMemoryLoadRecovery.Run(f.Method), Is.False);
        Assert.That(string.Join("\n", f.Method.ControlFlowGraph.Instructions), Is.EqualTo(before));
    }
    [TestCase(false)] [TestCase(true)]
    public void ConditionalRegisterCopiesRetainNativeWidth(bool wide)
    {
        var native = Disassembler.Disassemble(BitConverter.GetBytes(wide ? 0x9A89B273U : 0x1A89B273U), 0x5000).ToList();
        Assert.That(native.Single().Mnemonic, Is.EqualTo(Arm64Mnemonic.CSEL));
        var instructions = new List<Instruction>(); var f = Build("long", "single", 0);
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, instructions, [], f.Method);
        var moves = instructions.Where(i => i.OpCode == OpCode.Move).ToArray();
        Assert.That(moves.Length, Is.EqualTo(2));
        Assert.That(moves.All(i => i.IntegerMoveWidth == (wide ? 64 : 32)), Is.True);
        f.Fallback.Instructions[0].IntegerMoveWidth = moves[0].IntegerMoveWidth;
        Assert.That(PhiMemoryLoadRecovery.Run(f.Method), Is.EqualTo(wide));
    }

    [Test]
    public void NativeReadRunsOnlyOnTheSelectedEdge(
        [Values("reference", "long", "double")] string shape,
        [Values("single", "taken", "fallthrough")] string mode, [Values(0, 1)] int index)
    {
        var f = Build(shape, mode, index); var original = f.Load.NativeMemoryAccess;
        Assert.That(PhiMemoryLoadRecovery.Run(f.Method), Is.True);
        Assert.That(f.Load.OpCode, Is.EqualTo(OpCode.Phi));
        foreach (var block in f.Join.Predecessors)
        {
            Assert.That(block.Successors, Is.EqualTo(new[] { f.Join }));
            var read = block.Instructions[0]; Assert.That(read.NativeMemoryAccess, Is.SameAs(original));
            Assert.That(read.MemoryAccessSize, Is.EqualTo(8)); Assert.That(read.Address, Is.EqualTo(0x5000UL));
            Assert.That(((LocalVariable)read.Operands[0]).Name, Is.Not.EqualTo("phiLoad0"));
        }
        Assert.That(PhiMemoryLoadRecovery.Run(f.Method), Is.False);
        Cleanup(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!; var random = new Random(352);
        for (var trial = 0; trial < 3000; trial++)
        {
            object? Value(int salt) => shape switch
            {
                "reference" => trial % (salt + 5) == 0 ? null : new string((char)(salt + 65), trial % 17 + 1),
                "double" => BitConverter.Int64BitsToDouble(random.NextInt64(long.MinValue, long.MaxValue)),
                _ => random.NextInt64(long.MinValue, long.MaxValue),
            };
            var fallback = Value(1); var selected = Value(2);
            var array = Array.CreateInstance(run.GetParameters()[0].ParameterType.GetElementType()!, trial % 7 == 0 ? 0 : index + 1);
            if (array.Length > index) array.SetValue(selected, index);
            if (trial % 11 == 0) array = null;
            bool choose = trial % 2 == 0, go = trial % 3 != 0;
            var readsArray = choose && (mode == "single" || go);
            object? actual = null; Exception? error = null;
            try { actual = run.Invoke(null, [array, fallback, choose, go]); } catch (TargetInvocationException e) { error = e.InnerException; }
            if (readsArray && (array == null || array.Length <= index))
            { Assert.That(error, array == null ? Is.TypeOf<NullReferenceException>() : Is.TypeOf<IndexOutOfRangeException>()); continue; }
            Assert.That(error, Is.Null);
            var expected = readsArray ? selected : fallback;
            if (shape == "reference") Assert.That(actual, Is.SameAs(expected));
            else if (shape == "double") Assert.That(BitConverter.DoubleToInt64Bits((double)actual!), Is.EqualTo(BitConverter.DoubleToInt64Bits((double)expected!)));
            else Assert.That(actual, Is.EqualTo(expected));
        }
    }

    [TestCase("ordered")] [TestCase("unknown-width")] [TestCase("conflicting-width")] [TestCase("vector")]
    [TestCase("index")] [TestCase("scale")] [TestCase("missing-edge")] [TestCase("duplicate-edge")]
    [TestCase("wrong-phi-count")] [TestCase("multiple-pointer-definitions")] [TestCase("non-dominating-input")]
    [TestCase("call-before-load")] [TestCase("write-before-load")] [TestCase("read-before-load")]
    [TestCase("short-register")] [TestCase("floating-signed")] [TestCase("floating-extension")] [TestCase("phi-after-load")]
    [TestCase("loaded-pointer")] [TestCase("object-receiver")] [TestCase("call-result")]
    [TestCase("short-copy")] [TestCase("unknown-copy")] [TestCase("non-dominating-copy")]
    [TestCase("unknown-address-width")] [TestCase("short-address-width")]
    public void UnprovedTransferOrControlFlowStaysUnchanged(string shape)
    {
        var f = Build("long", "taken", 0); var t = _app.SystemTypes;
        switch (shape)
        {
            case "ordered": f.Load.NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "unknown-width": f.Load.NativeMemoryAccess = null; break;
            case "conflicting-width": f.Load.MemoryAccessSize = 4; break;
            case "vector": f.Load.NativeMemoryAccess = new(16, 128, false, true, false); f.Load.MemoryAccessSize = 16; break;
            case "index": f.Load.SetOperand(1, new MemoryOperand(f.Pointer, L("index"), 0, 8)); break;
            case "scale": f.Load.SetOperand(1, new MemoryOperand(f.Pointer, null, 0, 8)); break;
            case "missing-edge": f.Array.Successors.Remove(f.Join); break;
            case "duplicate-edge": f.Array.Successors.Add(f.Join); break;
            case "wrong-phi-count": f.Phi.SetOperands(f.Pointer, f.Phi.Operands[1]); break;
            case "multiple-pointer-definitions": f.Start.Instructions.Insert(0, new(-1, OpCode.Move, f.Pointer, new Immediate(0))); break;
            case "non-dominating-input": f.Phi.SetOperand(1, f.Phi.Operands[2]); break;
            case "call-before-load": f.Join.Instructions.Insert(1, new(-1, OpCode.CallVoid, f.Method)); break;
            case "write-before-load": f.Join.Instructions.Insert(1, new(-1, OpCode.WriteLocal, L("cell", t.SystemInt64Type), new Immediate(1))); break;
            case "read-before-load": f.Join.Instructions.Insert(1, new(-1, OpCode.Move, L("other"), new MemoryOperand(f.Items, addend: 32))); break;
            case "short-register": f.Load.NativeMemoryAccess = new(8, 32, false, false, false); break;
            case "floating-signed": f.Load.NativeMemoryAccess = new(8, 64, true, true, false); break;
            case "floating-extension": f.Load.NativeMemoryAccess = new(4, 64, false, true, false); f.Load.MemoryAccessSize = 4; break;
            case "loaded-pointer": f.Array.Instructions[0] = new(-1, OpCode.Move, f.Phi.Operands[1], new MemoryOperand(f.Items))
                { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) }; break;
            case "object-receiver": f.Phi.SetOperand(1, f.Items); break;
            case "call-result": f.Array.Instructions[0] = new(-1, OpCode.Call, f.Method, f.Phi.Operands[1]); break;
            case "short-copy": f.Fallback.Instructions[0].IntegerMoveWidth = 32; break;
            case "unknown-copy": f.Fallback.Instructions[0].IntegerMoveWidth = 0; break;
            case "non-dominating-copy":
                var origin = f.Start.Instructions[1]; f.Start.Instructions.RemoveAt(1); f.Array.Instructions.Insert(0, origin); break;
            case "unknown-address-width": f.Array.Instructions[0].IntegerArithmeticWidth = 0; break;
            case "short-address-width": f.Array.Instructions[0].IntegerArithmeticWidth = 32; break;
            case "phi-after-load": f.Join.Instructions.Remove(f.Phi); f.Join.Instructions.Insert(1, f.Phi); break;
        }
        var cfg = f.Method.ControlFlowGraph!; var before = string.Join("\n", cfg.Instructions); var blocks = cfg.Blocks.ToArray();
        Assert.That(PhiMemoryLoadRecovery.Run(f.Method), Is.False);
        Assert.That(string.Join("\n", cfg.Instructions), Is.EqualTo(before)); Assert.That(cfg.Blocks, Is.EqualTo(blocks));
    }

    [TestCase(1, 32, false)] [TestCase(2, 32, false)] [TestCase(4, 32, false)] [TestCase(8, 64, false)]
    [TestCase(1, 32, true)] [TestCase(1, 64, true)] [TestCase(2, 32, true)] [TestCase(2, 64, true)] [TestCase(4, 64, true)]
    public void SelectedScalarReadPreservesNativeByteOffsetAndExtension(int bytes, int width, bool signed)
    {
        var f = Build("long", "single", 0); var slot = L("secondCell", _app.SystemTypes.SystemInt64Type);
        f.Start.Instructions.Insert(0, new(-1, OpCode.Move, slot, new ArrayAccess(f.Items, new Immediate(0)))); f.Method.Locals.Add(slot);
        var address = (LocalVariable)f.Array.Instructions[0].Operands[0];
        f.Array.Instructions[0].OpCode = OpCode.Move; f.Array.Instructions[0].SetOperands(address, new AddressOf(slot));
        var offset = bytes == 8 ? 0 : 1;
        f.Load.SetOperand(1, new MemoryOperand(f.Pointer, addend: offset)); f.Load.MemoryAccessSize = bytes;
        f.Load.NativeMemoryAccess = new(bytes, width, signed, false, false);
        Assert.That(PhiMemoryLoadRecovery.Run(f.Method), Is.True);
        Cleanup(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!; var random = new Random(353 + bytes + width);
        for (var trial = 0; trial < 3000; trial++)
        {
            long first = random.NextInt64(long.MinValue, long.MaxValue), second = random.NextInt64(long.MinValue, long.MaxValue);
            if (trial < 3) first = second = trial == 0 ? 0 : trial == 1 ? -1 : long.MinValue;
            bool choose = trial % 2 == 0; ulong value = unchecked((ulong)(choose ? second : first)) >> (offset * 8);
            if (bytes < 8) value &= (1UL << (8 * bytes)) - 1;
            if (signed && bytes < 8 && (value & (1UL << (8 * bytes - 1))) != 0) value |= ulong.MaxValue << (8 * bytes);
            if (width == 32) value &= uint.MaxValue;
            Assert.That(run.Invoke(null, [new[] { second }, first, choose, true]), Is.EqualTo(unchecked((long)value)));
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void AddressInductionRemainsAvailableToLaterRecovery(bool copy)
    {
        var f = Build("long", "single", 0); var cfg = f.Method.ControlFlowGraph!;
        var start = new Block { ID = 2 }; var join = new Block { ID = 3 }; var back = new Block { ID = 4 }; var exit = new Block { ID = 5 };
        var initial = L("initial"); var next = L("next"); var alias = L("alias"); var pointer = L("pointer"); var result = L("result", _app.SystemTypes.SystemInt64Type);
        start.Instructions = [new(-1, OpCode.Add, initial, f.Items, new Immediate(32)) { IntegerArithmeticWidth = 64 }, new(-1, OpCode.Jump, join)];
        join.Instructions = [new(-1, OpCode.Phi, pointer, initial, next),
            new(-1, OpCode.Move, result, new MemoryOperand(pointer)) { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) },
            new(-1, OpCode.ConditionalJump, exit, f.Continue)];
        back.Instructions = [];
        if (copy) back.Instructions.Add(new(-1, OpCode.Move, alias, pointer) { IntegerMoveWidth = 64 });
        back.Instructions.AddRange([new(-1, OpCode.Add, next, copy ? alias : pointer, new Immediate(8)) { IntegerArithmeticWidth = 64 }, new(-1, OpCode.Jump, join)]);
        exit.Instructions = [new(-1, OpCode.Return, result)];
        cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear(); cfg.Blocks.RemoveAll(b => b != cfg.EntryBlock && b != cfg.ExitBlock);
        Edge(cfg.EntryBlock, start); Edge(start, join); Edge(join, back); Edge(join, exit); Edge(back, join); Edge(exit, cfg.ExitBlock);
        cfg.Blocks.AddRange([start, join, back, exit]);
        f.Method.Locals = cfg.Instructions.SelectMany(MatchContext.ReadLocals).Concat(cfg.Instructions.Select(i => i.Destination).OfType<LocalVariable>()).Concat(f.Method.ParameterLocals).Distinct().ToList();
        var before = string.Join("\n", cfg.Instructions); var blocks = cfg.Blocks.ToArray();
        Assert.That(PhiMemoryLoadRecovery.Run(f.Method), Is.False);
        Assert.That(string.Join("\n", cfg.Instructions), Is.EqualTo(before)); Assert.That(cfg.Blocks, Is.EqualTo(blocks));
    }

    [TestCase("reference")] [TestCase("long")] [TestCase("double")]
    public void BackedgeLoadObservesTheWriteFromThatIteration(string shape)
    {
        var t = _app.SystemTypes; var type = Type(shape);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "LoopLoad" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static, new SzArrayTypeAnalysisContext(type), type, t.SystemInt32Type);
        var args = method.Parameters.Select(p => L(p.ParameterName, p.ParameterType)).ToArray();
        var cfg = new ISILControlFlowGraph([]); var start = new Block { ID = 2 }; var join = new Block { ID = 3 }; var back = new Block { ID = 4 }; var exit = new Block { ID = 5 };
        var cell = L("cell", type); var firstPointer = L("firstPointer"); var backPointer = L("backPointer"); var pointer = L("pointer");
        var count = L("count", t.SystemInt32Type); var next = L("next", t.SystemInt32Type); var result = L("result", type);
        var condition = L("done", t.SystemBooleanType); var parity = L("parity", t.SystemInt32Type); var index = L("index", t.SystemInt32Type);
        start.Instructions = [new(-1, OpCode.Move, cell, args[1]), new(-1, OpCode.Move, firstPointer, new AddressOf(cell)), new(-1, OpCode.Jump, join)];
        join.Instructions = [new(-1, OpCode.Phi, pointer, firstPointer, backPointer), new(-1, OpCode.Phi, count, new Immediate(0), next),
            new(40, OpCode.Move, result, new MemoryOperand(pointer)) { Address = 0x5100, MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, shape == "double", false) },
            new(-1, OpCode.CheckGreaterOrEqual, condition, count, args[2]) { IntegerComparisonWidth = 32 }, new(-1, OpCode.ConditionalJump, exit, condition)];
        back.Instructions = [new(-1, OpCode.And, parity, count, new Immediate(1)) { IntegerArithmeticWidth = 32 },
            new(-1, OpCode.Add, index, parity, new Immediate(1)) { IntegerArithmeticWidth = 32 },
            new(-1, OpCode.Move, new ArrayAccess(args[0], new Immediate(0)), new ArrayAccess(args[0], index)),
            new(-1, OpCode.Add, backPointer, args[0], new Immediate(32)) { IntegerArithmeticWidth = 64 },
            new(-1, OpCode.Add, next, count, new Immediate(1)) { IntegerArithmeticWidth = 32 }, new(-1, OpCode.Jump, join)];
        exit.Instructions = [new(-1, OpCode.Return, result)];
        Edge(cfg.EntryBlock, start); Edge(start, join); Edge(join, back); Edge(join, exit); Edge(back, join); Edge(exit, cfg.ExitBlock);
        cfg.Blocks.AddRange([start, join, back, exit]); method.ControlFlowGraph = cfg; method.ParameterLocals = args.ToList(); method.AnalysisWarnings = [];
        method.Locals = cfg.Instructions.SelectMany(MatchContext.ReadLocals).Concat(cfg.Instructions.Select(i => i.Destination).OfType<LocalVariable>()).Concat(args).Distinct().ToList();
        Assert.That(PhiMemoryLoadRecovery.Run(method), Is.True); Cleanup(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!; var random = new Random(354);
        for (var trial = 0; trial < 3000; trial++)
        {
            object? Value(int salt) => shape switch
            { "reference" => trial % (salt + 5) == 0 ? null : new string((char)(salt + 65), trial % 17 + 1),
                "double" => BitConverter.Int64BitsToDouble(random.NextInt64(long.MinValue, long.MaxValue)), _ => random.NextInt64(long.MinValue, long.MaxValue) };
            var a = Value(1); var b = Value(2); var c = Value(3); var n = trial % 6;
            var array = Array.CreateInstance(run.GetParameters()[0].ParameterType.GetElementType()!, 3); array.SetValue(a, 0); array.SetValue(b, 1); array.SetValue(c, 2);
            var actual = run.Invoke(null, [array, a, n]); var expected = n == 0 ? a : n % 2 == 1 ? b : c;
            if (shape == "reference") Assert.That(actual, Is.SameAs(expected));
            else if (shape == "double") Assert.That(BitConverter.DoubleToInt64Bits((double)actual!), Is.EqualTo(BitConverter.DoubleToInt64Bits((double)expected!)));
            else Assert.That(actual, Is.EqualTo(expected));
            Assert.That(array.GetValue(0), Is.EqualTo(expected)); Assert.That(array.GetValue(1), Is.EqualTo(b)); Assert.That(array.GetValue(2), Is.EqualTo(c));
        }
    }
}
