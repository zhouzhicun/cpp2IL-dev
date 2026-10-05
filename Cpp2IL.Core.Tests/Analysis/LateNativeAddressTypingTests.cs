using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.InteropServices;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

[NonParallelizable]
public class LateNativeAddressTypingTests
{
    private ApplicationAnalysisContext _app = null!;
    [SetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new(null, name), type);
    private InjectedMethodAnalysisContext Method(TypeAnalysisContext? result = null, params TypeAnalysisContext[] parameters)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "NativeAddress" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", result ?? _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, parameters);
        method.ParameterLocals = method.Parameters.Select((p, i) => new LocalVariable(p.ParameterName, new(null, "ARG" + i), p.ParameterType) { ParameterIndex = i }).ToList();
        method.AnalysisWarnings = [];
        return method;
    }
    private static Instruction Move(IOperand destination, IOperand source, int width = 64)
        => new(-1, OpCode.Move, destination, source) { IntegerMoveWidth = width, Address = 0x1000 };
    private static Instruction Arithmetic(OpCode opcode, LocalVariable destination, IOperand left, IOperand right, int width = 64)
        => new(-1, opcode, destination, left, right) { IntegerArithmeticWidth = width, Address = 0x1004 };
    private static void Body(MethodAnalysisContext method, params Instruction[] instructions)
    {
        for (var i = 0; i < instructions.Length; i++) instructions[i].Index = i;
        method.ControlFlowGraph = new(instructions.ToList());
        Locals(method);
    }
    private static void Locals(MethodAnalysisContext method) => method.Locals = method.ControlFlowGraph!.Instructions
        .SelectMany(i => i.Operands.SelectMany(OperandLocals.Read)).Concat(method.ParameterLocals).Distinct().ToList();
    private static void Edge(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }
    private static ISILControlFlowGraph Graph(MethodAnalysisContext method, params Block[] blocks)
    {
        var cfg = method.ControlFlowGraph = new([]);
        cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, .. blocks, cfg.ExitBlock];
        for (var i = 0; i < cfg.Blocks.Count; i++) { cfg.Blocks[i].ID = i; cfg.Blocks[i].CalculateBlockType(); }
        Edge(cfg.EntryBlock, blocks[0]); Edge(blocks[^1], cfg.ExitBlock);
        return cfg;
    }

    [Test]
    public void FullWidthCopiedAndOffsetAddressExecutesReadAndWriteWithoutTypingTheMemoryValue()
    {
        var t = _app.SystemTypes; var method = Method(t.SystemInt64Type, t.SystemIntPtrType, t.SystemInt32Type, t.SystemInt64Type);
        var p = method.ParameterLocals; var copy = L("copy"); var advanced = L("advanced"); var back = L("back"); var value = L("value", t.SystemInt64Type);
        var memory = new NativeMemoryAccess(8, 64, false, false, false);
        Body(method, Move(copy, p[0]), Arithmetic(OpCode.Add, advanced, copy, p[1]), Arithmetic(OpCode.Subtract, back, advanced, new Immediate(8)),
            new(-1, OpCode.WriteMemory, t.SystemInt64Type, new MemoryOperand(back), p[2]) { NativeMemoryAccess = memory, MemoryAccessSize = 8 },
            new(-1, OpCode.ReadMemory, value, t.SystemInt64Type, new MemoryOperand(back)) { NativeMemoryAccess = memory, MemoryAccessSize = 8 },
            new(-1, OpCode.Return, value));
        UntypedLocalFallback.Run(method);
        LateNativeAddressTyping.Run(method);
        foreach (var pointer in new[] { copy, advanced, back }) Assert.That(pointer.Type, Is.SameAs(t.SystemIntPtrType));
        Assert.That(LateNativeAddressTyping.Run(method), Is.False);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var allocation = Marshal.AllocHGlobal(32);
        try
        {
            foreach (var offset in new[] { 8, 16, 24 })
                foreach (var input in new[] { 0L, -1L, long.MinValue, long.MaxValue })
                {
                    Assert.That(run.Invoke(null, [allocation, offset, input]), Is.EqualTo(input));
                    Assert.That(Marshal.ReadInt64(allocation, offset - 8), Is.EqualTo(input));
                }
        }
        finally { Marshal.FreeHGlobal(allocation); }
    }

    [TestCase(false, false, 64)] [TestCase(true, false, 64)] [TestCase(false, true, 64)]
    [TestCase(false, false, 0)] [TestCase(true, false, 0)]
    public void PointerDisplacementsRetainNativeWZeroExtensionAndManagedSignedOffsets(bool unsigned, bool subtract, int nativeWidth)
    {
        var t = _app.SystemTypes; var method = Method(t.SystemIntPtrType, t.SystemIntPtrType, unsigned ? t.SystemUInt32Type : t.SystemInt32Type);
        var value = L("address"); var operation = Arithmetic(subtract ? OpCode.Subtract : OpCode.Add, value, method.ParameterLocals[0], method.ParameterLocals[1], nativeWidth);
        if (nativeWidth == 0) operation.Address = 0;
        Body(method, operation, new(-1, OpCode.Return, value));
        Assert.That(LateNativeAddressTyping.Run(method), Is.True);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var basis = 0x123400000000L;
        foreach (var bits in new[] { 0u, 1u, 0x80000000u, uint.MaxValue })
        {
            object argument = unsigned ? (object)bits : unchecked((int)bits);
            var displacement = nativeWidth == 64 || unsigned ? (long)bits : unchecked((int)bits);
            var expected = subtract ? basis - displacement : basis + displacement;
            Assert.That(run.Invoke(null, [new IntPtr(basis), argument]), Is.EqualTo(new IntPtr(expected)));
        }
    }

    [Test]
    public void ManagedByRefOffsetWithoutNativeWidthRetainsSignedExtension()
    {
        var t = _app.SystemTypes; var pointer = L("p", new ByRefTypeAnalysisContext(t.SystemByteType));
        var result = L("result", t.SystemIntPtrType); var offset = L("offset", t.SystemInt32Type);
        var add = new Instruction(0, OpCode.Add, result, pointer, offset);
        Assert.That(IntegerOperandConversion.For(add).Right, Is.EqualTo(CilOpCodes.Conv_I));
        add.IntegerArithmeticWidth = 64;
        Assert.That(IntegerOperandConversion.For(add).Right, Is.EqualTo(CilOpCodes.Conv_U));
    }

    [Test]
    public void TakingAnUntypedFrameAddressTypesOnlyTheAddressChain()
    {
        var method = Method(); var frame = L("stack_-80_v1"); var address = L("ARM64_SP"); var copy = L("copy"); var loaded = L("loaded");
        var take = Move(address, new AddressOf(frame), 0);
        Body(method, take, Move(copy, address), new(-1, OpCode.Move, loaded, new MemoryOperand(copy)) { MemoryAccessSize = 8 }, new(-1, OpCode.Return));
        UntypedLocalFallback.Run(method);
        LateNativeAddressTyping.Run(method);
        Assert.That(address.Type, Is.SameAs(_app.SystemTypes.SystemIntPtrType));
        Assert.That(copy.Type, Is.SameAs(_app.SystemTypes.SystemIntPtrType));
        Assert.That(frame.Type, Is.Null); Assert.That(loaded.Type, Is.Null);
    }

    [TestCase("W-copy")] [TestCase("W-add")] [TestCase("native-unproven-width")]
    [TestCase("floating")] [TestCase("simd")] [TestCase("bit-move")] [TestCase("convert")]
    [TestCase("memory-load")] [TestCase("managed-object")] [TestCase("unknown-offset")]
    [TestCase("pointer-difference")] [TestCase("multiply")] [TestCase("conflict")]
    [TestCase("pending")] [TestCase("parameter")] [TestCase("existing-object")]
    [TestCase("mixed-definition")] [TestCase("implicit-clobber")]
    public void IncompleteOrConflictingAddressEvidenceDoesNotBecomeNativeInt(string reason)
    {
        var t = _app.SystemTypes; var method = Method(); var source = L("source", t.SystemIntPtrType); var result = L("ARM64_SP");
        var instruction = Move(result, source); var extra = new List<Instruction>();
        switch (reason)
        {
            case "W-copy": instruction.IntegerMoveWidth = 32; break;
            case "W-add": instruction = Arithmetic(OpCode.Add, result, source, new Immediate(0), 32); break;
            case "native-unproven-width": instruction.IntegerMoveWidth = 0; break;
            case "floating": instruction.FloatingMoveWidth = 64; break;
            case "simd": instruction.SimdMoveWidth = 128; break;
            case "bit-move": instruction.IntegerToFloatBitMoveWidth = 64; break;
            case "convert": instruction = new(-1, OpCode.Convert, result, t.SystemUInt32Type, source); break;
            case "memory-load": instruction = new(-1, OpCode.Move, result, new MemoryOperand(source)) { MemoryAccessSize = 8 }; break;
            case "managed-object": source.Type = t.SystemObjectType; break;
            case "unknown-offset": instruction = Arithmetic(OpCode.Add, result, source, L("unknown")); break;
            case "pointer-difference": instruction = Arithmetic(OpCode.Subtract, result, source, source); break;
            case "multiply": instruction = Arithmetic(OpCode.Multiply, result, source, new Immediate(8)); break;
            case "conflict": result.ReferenceTypeResolution = new(null, true, []); break;
            case "pending": result.ReferenceTypeResolution = new(null, false, [], true); break;
            case "parameter": result.ParameterIndex = 0; method.ParameterLocals.Add(result); break;
            case "existing-object": result.Type = t.SystemObjectType; break;
            case "mixed-definition": extra.Add(Move(result, new Immediate(7))); break;
            case "implicit-clobber": extra.Add(new(-1, OpCode.CallVoid, new Immediate(1)) { ImplicitDefinition = result.Register }); break;
        }
        var tail = L("tail");
        Body(method, [instruction, .. extra, Move(tail, result), new(-1, OpCode.Move, L("read"), new MemoryOperand(tail)), new(-1, OpCode.Return)]);
        Assert.That(LateNativeAddressTyping.Run(method), Is.False);
        Assert.That(result.Type, Is.SameAs(reason == "existing-object" ? t.SystemObjectType : null));
        Assert.That(tail.Type, Is.Null);
    }

    [TestCase(false)] [TestCase(true)]
    public void EveryDefinitionOfAMergedLocalMustBeAnAddress(bool conflict)
    {
        var method = Method(); var left = new Block(); var right = new Block(); var join = new Block(); var start = new Block();
        var p = L("p"); var q = L("q"); var frame = L("stack_0");
        start.Instructions = [new(-1, OpCode.ConditionalJump, right, new Immediate(1))];
        left.Instructions = [Move(p, new AddressOf(frame)), new(-1, OpCode.Jump, join)];
        right.Instructions = [Move(p, conflict ? new Immediate(0) : new AddressOf(frame)), new(-1, OpCode.Jump, join)];
        join.Instructions = [Move(q, p), new(-1, OpCode.Return)];
        Graph(method, start, left, right, join); Edge(start, left); Edge(start, right); Edge(left, join); Edge(right, join); Locals(method);
        Assert.That(LateNativeAddressTyping.Run(method), Is.EqualTo(!conflict));
        Assert.That(p.Type, Is.SameAs(conflict ? null : _app.SystemTypes.SystemIntPtrType));
        Assert.That(q.Type, Is.SameAs(p.Type));
    }

    [TestCase(false)] [TestCase(true)]
    public void LaterDefinitionCannotJustifyAnEarlierOrMissingPathRead(bool missingPath)
    {
        var method = Method(); var p = L("p"); var frame = L("stack_0"); var use = new Instruction(-1, OpCode.Move, L("value"), new MemoryOperand(p));
        if (!missingPath) Body(method, use, Move(p, new AddressOf(frame)), new(-1, OpCode.Return));
        else
        {
            var start = new Block(); var defined = new Block(); var join = new Block();
            start.Instructions = [new(-1, OpCode.ConditionalJump, join, new Immediate(1))];
            defined.Instructions = [Move(p, new AddressOf(frame)), new(-1, OpCode.Jump, join)];
            join.Instructions = [use, new(-1, OpCode.Return)];
            Graph(method, start, defined, join); Edge(start, defined); Edge(start, join); Edge(defined, join); Locals(method);
        }
        Assert.That(LateNativeAddressTyping.Run(method), Is.False); Assert.That(p.Type, Is.Null);
    }

    [TestCase(false, false)] [TestCase(true, false)] [TestCase(false, true)]
    public void LoopPhiRequiresAnAddressRootAndEveryIncomingValue(bool reverse, bool unknownEntry)
    {
        var method = Method(); var first = L("first"); var pointer = L("pointer"); var next = L("next"); var frame = L("stack_0");
        var pre = new Block(); var header = new Block(); var body = new Block(); var exit = new Block();
        pre.Instructions = [Move(first, new AddressOf(frame)), new(-1, OpCode.Jump, header)];
        IOperand entry = unknownEntry ? L("unknown") : first;
        header.Instructions = [new(-1, OpCode.Phi, pointer, reverse ? next : entry, reverse ? entry : next), new(-1, OpCode.ConditionalJump, exit, new Immediate(0))];
        body.Instructions = [Arithmetic(OpCode.Add, next, pointer, new Immediate(16)), new(-1, OpCode.Jump, header)];
        exit.Instructions = [new(-1, OpCode.Return)];
        Graph(method, pre, header, body, exit);
        if (reverse) { Edge(body, header); Edge(pre, header); } else { Edge(pre, header); Edge(body, header); }
        Edge(header, body); Edge(header, exit); Locals(method);
        Assert.That(LateNativeAddressTyping.Run(method), Is.True, "the independent first address remains provable");
        Assert.That(pointer.Type, Is.SameAs(unknownEntry ? null : _app.SystemTypes.SystemIntPtrType));
        Assert.That(next.Type, Is.SameAs(pointer.Type));
    }

    [Test]
    public void LongDependencyChainSettlesInOneAnalysisAndRootlessCycleDoesNot()
    {
        var method = Method(); var previous = L("root", _app.SystemTypes.SystemIntPtrType); var code = new List<Instruction>(); var values = new List<LocalVariable>();
        for (var i = 0; i < 6000; i++) { var value = L("address" + i); values.Add(value); code.Add(Move(value, previous)); previous = value; }
        var a = L("cycleA"); var b = L("cycleB"); code.Add(Move(a, b)); code.Add(Move(b, a)); code.Add(new(-1, OpCode.Return));
        Body(method, code.ToArray());
        Assert.That(LateNativeAddressTyping.Run(method), Is.True);
        Assert.That(values.All(v => ReferenceEquals(v.Type, _app.SystemTypes.SystemIntPtrType)), Is.True);
        Assert.That(a.Type, Is.Null); Assert.That(b.Type, Is.Null);
        Assert.That(LateNativeAddressTyping.Run(method), Is.False);
    }

    [TestCase(false)] [TestCase(true)]
    public void RuntimeTypeSizeIsAnIntegerRootButRawClassMemoryIsNot(bool rawSize)
    {
        var t = _app.SystemTypes; var method = Method();
        var owner = L("class", new RuntimeClassTypeAnalysisContext(t.SystemInt64Type, _app.Assemblies.First()));
        var size = L("size"); var address = L("address"); var frame = L("stack_-80");
        var raw = new Instruction(-1, OpCode.Move, size, new MemoryOperand(owner, addend: 0xFC))
            { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) };
        var allocation = Arithmetic(OpCode.Subtract, address, new AddressOf(frame), rawSize ? size : new RuntimeTypeSize(t.SystemInt64Type));
        Body(method, [.. rawSize ? new[] { raw } : Array.Empty<Instruction>(), allocation, new(-1, OpCode.Return)]);
        Assert.That(LateNativeAddressTyping.Run(method), Is.EqualTo(!rawSize));
        Assert.That(address.Type, Is.SameAs(rawSize ? null : t.SystemIntPtrType));
        Assert.That(frame.Type, Is.Null);
        Assert.That(size.Type, Is.Null);
    }
}
