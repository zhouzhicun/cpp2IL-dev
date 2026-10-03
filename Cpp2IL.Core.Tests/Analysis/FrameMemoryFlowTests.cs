using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameMemoryFlowTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable Slot(int offset, int version = 0) => new("slot", new Register(null, $"stack_-{-offset:X}", version));
    private static Instruction Store(int offset, int width = 8, int version = 0) => new(-1, OpCode.Move, Slot(offset, version), new Immediate(42)) { MemoryAccessSize = width };
    private static void Link(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }
    private MatchContext Context(params Block[] blocks)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "FrameFlow" + Guid.NewGuid().ToString("N"), _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Flow", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var cfg = new ISILControlFlowGraph([]); cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, ..blocks, cfg.ExitBlock];
        Link(cfg.EntryBlock, blocks[0]);
        for (var i = 0; i < cfg.Blocks.Count; i++) cfg.Blocks[i].ID = i;
        method.ControlFlowGraph = cfg; method.Locals = []; method.AnalysisWarnings = [];
        return new MatchContext(method);
    }
    private static Instruction? Read(MatchContext context, Instruction before, int offset = -64, int width = 8)
        => FrameValueArgumentCopyRecovery.ReachingStore(offset, width, before, context, []);

    private (MethodAnalysisContext Target, Instruction[] Body, IOperand[] Parameters) Leaf(string variant)
    {
        var t = _app.SystemTypes;
        var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Pair" + Guid.NewGuid().ToString("N"), t.SystemValueTypeType,
            TypeAttributes.Public | TypeAttributes.SequentialLayout);
        definition.InjectFieldContext("A", t.SystemInt32Type, FieldAttributes.Public);
        definition.InjectFieldContext("B", t.SystemInt32Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(definition, []);
        var target = new InjectedMethodAnalysisContext(type, "Set", t.SystemVoidType, MethodAttributes.Public, [t.SystemInt32Type, t.SystemInt32Type]);
        var x0 = new Register(0, "X0"); var x1 = new Register(1, "X1"); var x2 = new Register(2, "X2");
        Instruction StoreAt(int offset) => new(-1, OpCode.Move, new MemoryOperand(x0, addend: offset), x1)
            { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, variant == "ordered") };
        var body = new System.Collections.Generic.List<Instruction> { StoreAt(0), StoreAt(variant == "outside" ? 8 : 4) };
        if (variant == "call") body.Add(new(-1, OpCode.CallVoid, new Immediate(123)));
        if (variant == "foreign") body.Add(new(-1, OpCode.Move, new MemoryOperand(x2), x1) { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) });
        if (variant == "branch") body.Add(new(-1, OpCode.Jump, new Immediate(123)));
        if (variant == "truncated_receiver") body.Insert(0, new(-1, OpCode.Move, x0, x0) { IntegerMoveWidth = 32 });
        if (variant == "hidden_call") body.Insert(0, new(-1, OpCode.Nop) { ResolvedCallName = "unknown-helper" });
        if (variant != "no_return") body.Add(new(-1, OpCode.Return));
        return (target, body.ToArray(), [x0, x1, x2]);
    }

    [TestCase("valid", -80, true)] [TestCase("valid", -64, false)] [TestCase("valid", -68, false)]
    [TestCase("call", -80, false)] [TestCase("foreign", -80, false)] [TestCase("outside", -80, false)]
    [TestCase("ordered", -80, false)] [TestCase("branch", -80, false)] [TestCase("no_return", -80, false)]
    [TestCase("truncated_receiver", -80, false)] [TestCase("hidden_call", -80, false)]
    public void ProvenReceiverOnlyCallPreservesExactlyTheUnaffectedFrameWrites(string variant, int receiverOffset, bool survives)
    {
        var leaf = Leaf(variant); var receiver = Slot(receiverOffset); receiver.Type = leaf.Target.DeclaringType;
        var stored = Store(-64); var query = new Instruction(-1, OpCode.Nop);
        var call = new Instruction(-1, OpCode.CallVoid, leaf.Target, new AddressOf(receiver), new Immediate(1), new Immediate(2));
        var start = new Block { Instructions = [stored] };
        var middle = new Block { Instructions = [call] }; var end = new Block { Instructions = [query] };
        Link(start, middle); Link(middle, end);
        var context = Context(start, middle, end);
        var flow = new Cpp2IL.Core.Analysis.DataFlow.FrameMemoryFlow(context,
            target => ReceiverOnlyCallSummary.Read(target, leaf.Body, leaf.Parameters));
        Assert.That(flow.ReachingStore(-64, 8, query), survives ? Is.SameAs(stored) : Is.Null);
    }

    [TestCase(false)] [TestCase(true)]
    public void BoundedEffectsNeedAStableReceiverAddressAndDirectDispatch(bool virtualCall)
    {
        var leaf = Leaf("valid"); var receiver = Slot(-80); receiver.Type = leaf.Target.DeclaringType;
        var pointer = new LocalVariable("p", new(null, "P"));
        var stored = Store(-64); var query = new Instruction(-1, OpCode.Nop);
        var call = new Instruction(-1, OpCode.CallVoid, leaf.Target, pointer, new Immediate(1), new Immediate(2)) { RequiresVirtualDispatch = virtualCall };
        var block = new Block { Instructions = [stored, new(-1, OpCode.Move, pointer, new AddressOf(receiver)), call, query] };
        if (!virtualCall) block.Instructions.Insert(2, new(-1, OpCode.Move, pointer, new Immediate(0)));
        var context = Context(block);
        var flow = new Cpp2IL.Core.Analysis.DataFlow.FrameMemoryFlow(context,
            target => ReceiverOnlyCallSummary.Read(target, leaf.Body, leaf.Parameters));
        Assert.That(flow.ReachingStore(-64, 8, query), Is.Null);
    }

    [TestCase("valid", true)] [TestCase("reversed", true)] [TestCase("partial", false)] [TestCase("duplicate", false)]
    public void CompleteInitializationRequiresCoverageOfEveryReceiverByte(string variant, bool complete)
    {
        var leaf = Leaf("valid");
        var body = variant switch
        {
            "reversed" => new[] { leaf.Body[1], leaf.Body[0], leaf.Body[2] },
            "partial" => new[] { leaf.Body[0], leaf.Body[2] },
            "duplicate" => new[] { leaf.Body[0], leaf.Body[0], leaf.Body[2] },
            _ => leaf.Body
        };
        Assert.That(ReceiverOnlyCallSummary.Read(leaf.Target, body, leaf.Parameters), Is.EqualTo(8));
        Assert.That(ReceiverOnlyCallSummary.Read(leaf.Target, body, leaf.Parameters, true), complete ? Is.EqualTo(8) : Is.Null);
    }

    [Test]
    public void LoopPreservesTheSameReachingStoreWithoutRecursiveCutoff()
    {
        var store = Store(-64); var query = new Instruction(-1, OpCode.Nop);
        var start = new Block { Instructions = [store] }; var header = new Block { Instructions = [query] }; var body = new Block();
        Link(start, header); Link(header, body); Link(body, header);
        Assert.That(Read(Context(start, header, body), query), Is.SameAs(store));
    }

    [TestCase(false)] [TestCase(true)]
    public void LoopOverwriteInvalidatesOnlyOverlappingBytes(bool unknownCall)
    {
        var first = Store(-64); var second = Store(-48); var query = new Instruction(-1, OpCode.Nop);
        var start = new Block { Instructions = [first, second] }; var header = new Block { Instructions = [query] };
        var body = new Block { Instructions = [unknownCall ? new(-1, OpCode.CallVoid, new Immediate(123)) : Store(-62, 2, 2)] };
        Link(start, header); Link(header, body); Link(body, header); var context = Context(start, header, body);
        Assert.That(Read(context, query), Is.Null);
        Assert.That(Read(context, query, -48), unknownCall ? Is.Null : Is.SameAs(second));
    }

    [TestCase(false)] [TestCase(true)]
    public void JoinRequiresEveryReachablePredecessorToAgree(bool initializeBeforeSplit)
    {
        var store = Store(-64); var query = new Instruction(-1, OpCode.Nop);
        var start = new Block(); var left = new Block(); var right = new Block(); var join = new Block { Instructions = [query] };
        (initializeBeforeSplit ? start : left).Instructions.Add(store);
        Link(start, left); Link(start, right); Link(left, join); Link(right, join);
        Assert.That(Read(Context(start, left, right, join), query), initializeBeforeSplit ? Is.SameAs(store) : Is.Null);
    }

    [Test]
    public void UnreachablePredecessorDoesNotEraseAProvedSource()
    {
        var store = Store(-64); var query = new Instruction(-1, OpCode.Nop);
        var start = new Block { Instructions = [store] }; var dead = new Block(); var join = new Block { Instructions = [query] };
        Link(start, join); Link(dead, join);
        Assert.That(Read(Context(start, dead, join), query), Is.SameAs(store));
    }

    [Test]
    public void LongBlockChainHasNoArbitrarySixtyFourBlockLimit()
    {
        var store = Store(-64); var query = new Instruction(-1, OpCode.Nop);
        var blocks = Enumerable.Range(0, 150).Select(_ => new Block()).ToArray();
        blocks[0].Instructions.Add(store); blocks[^1].Instructions.Add(query);
        for (var i = 1; i < blocks.Length; i++) Link(blocks[i - 1], blocks[i]);
        Assert.That(Read(Context(blocks), query), Is.SameAs(store));
    }

    [TestCase(false)] [TestCase(true)]
    public void UnknownNativeEffectsInvalidateTheFrame(bool orderedRead)
    {
        var store = Store(-64); var query = new Instruction(-1, OpCode.Nop); var pointer = new LocalVariable("pointer", new Register(null, "X0"));
        var effect = orderedRead ? new Instruction(-1, OpCode.Move, pointer, new MemoryOperand(pointer)) { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, true) }
            : new Instruction(-1, OpCode.Move, new MemoryOperand(pointer), new Immediate(7)) { MemoryAccessSize = 8 };
        Assert.That(Read(Context(new Block { Instructions = [store, effect, query] }), query), Is.Null);
    }

    [Test]
    public void RewritesInvalidateCachedFrameFacts()
    {
        var store = Store(-64); var query = new Instruction(-1, OpCode.Nop);
        var context = Context(new Block { Instructions = [store, query] });
        Assert.That(Read(context, query), Is.SameAs(store));
        context.InsertBefore(query, Store(-62, 2, 3));
        Assert.That(Read(context, query), Is.Null);
    }

    [TestCase(OpCode.Add)] [TestCase(OpCode.Subtract)] [TestCase(OpCode.And)]
    public void ArithmeticThroughNativeAddressInvalidatesTheFrame(OpCode opcode)
    {
        var store = Store(-64); var query = new Instruction(-1, OpCode.Nop);
        var pointer = new LocalVariable("alias", new Register(null, "P"));
        var alias = new Instruction(-1, OpCode.Move, pointer, new AddressOf(Slot(-64)));
        var write = new Instruction(-1, opcode, new MemoryOperand(pointer), new MemoryOperand(pointer), new Immediate(1));
        Assert.That(Read(Context(new Block { Instructions = [store, alias, write, query] }), query), Is.Null);
    }

    [TestCase("valid", 4, true)] [TestCase("valid", 8, true)]
    [TestCase("ordered", 4, false)] [TestCase("unknown_native", 4, false)]
    [TestCase("wrong_offset", 4, false)] [TestCase("wrong_member", 4, false)]
    [TestCase("wrong_width", 4, false)] [TestCase("partial_field", 2, false)]
    [TestCase("outside", 16, false)] [TestCase("padding", 8, false)]
    [TestCase("lane", 8, true)] [TestCase("lane_ordered", 8, false)]
    [TestCase("lane_outside", 8, false)] [TestCase("lane_unaligned", 8, false)]
    public void MetadataProvedFrameFieldWritesRetainOnlyDisjointFacts(string variant, int width, bool proven)
    {
        var t = _app.SystemTypes;
        var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "FrameMembers" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        definition.InjectFieldContext("First", variant == "padding" ? t.SystemByteType : t.SystemSingleType, FieldAttributes.Public);
        definition.InjectFieldContext("Second", t.SystemSingleType, FieldAttributes.Public);
        definition.InjectFieldContext("Third", t.SystemSingleType, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(definition, []);
        var slot = Slot(-64); slot.Type = type;
        var first = Store(-64); var independent = Store(-80); var query = new Instruction(-1, OpCode.Nop);
        var field = new FieldReference(definition.Fields[variant == "wrong_member" ? 1 : 0], slot, variant == "wrong_offset" ? 4 : 0);
        var write = new Instruction(-1, OpCode.Move, field, new Immediate(0))
        {
            MemoryAccessSize = width,
            NativeMemoryAccess = variant == "unknown_native" || variant.StartsWith("lane") ? null
                : new(width, variant == "wrong_width" ? 16 : width * 8, false, false, variant == "ordered"),
            NativeMemoryLane = variant.StartsWith("lane") ? new(32, variant == "lane_outside" ? 32 : variant == "lane_unaligned" ? 1 : 16, 8,
                variant == "lane_ordered") : null
        };
        var context = Context(new Block { Instructions = [first, independent, write, query] });
        Assert.That(context.FrameMemory.ReachingStore(-80, 8, query), proven ? Is.SameAs(independent) : Is.Null);
        Assert.That(context.FrameMemory.ReachingStore(-64, width, query), proven ? Is.SameAs(write) : Is.Null);
        Assert.That(context.FrameMemory.ReachingStore(-64, 8, query), proven && width == 8 ? Is.SameAs(write) : Is.Null);
    }
}
