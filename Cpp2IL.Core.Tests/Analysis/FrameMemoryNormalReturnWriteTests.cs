using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.DataFlow;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameMemoryNormalReturnWriteTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private static LocalVariable Local(string name) => new(name, new Register(null, name));
    private static Instruction Store(int offset, int width = 8, int version = 0)
        => new(-1, OpCode.Move, new LocalVariable("slot", new Register(null, $"stack_-{-offset:X}", version)), new Immediate(42))
        { MemoryAccessSize = width, NativeMemoryAccess = new(width, width <= 4 ? 32 : 64, false, false, false) };
    private static Instruction Call() => new(-1, OpCode.IndirectCall, Local("fn"), Local("nativeResult"));
    private static Instruction Query() => new(-1, OpCode.Nop);
    private static Instruction Capture(Instruction call, int lane = 0)
        => new(-1, OpCode.ReadCallResult, Local("V" + lane), call, new Immediate(lane));
    private static Instruction CaptureAlias(Instruction call, int lane, bool high)
        => new(-1, OpCode.ReadCallResult,
            new LocalVariable("lane", new Register(null, $"V{lane}_{(high ? "H" : "L")}", 17)), call, new Immediate(lane))
        { NativeMemoryLane = new(16, high ? 8 : 0, 8, false) };
    private static void Link(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }

    private MatchContext Context(params Block[] blocks)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "FrameOutput" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Flow", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var cfg = new ISILControlFlowGraph([]); cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, ..blocks, cfg.ExitBlock]; Link(cfg.EntryBlock, blocks[0]);
        for (var i = 0; i < cfg.Blocks.Count; i++) cfg.Blocks[i].ID = i;
        method.ControlFlowGraph = cfg; method.Locals = []; method.AnalysisWarnings = [];
        return new MatchContext(method);
    }

    private static FrameMemoryFlow Flow(MatchContext context, params Instruction[] calls)
    {
        var proven = calls.ToHashSet();
        return new(context, normalReturnWrite: instruction => proven.Contains(instruction) ? (-64L, 8) : null);
    }

    [TestCase(false)] [TestCase(true)]
    public void NormalReturnWritesOnlyTheProvedRangeAndKillsOlderFacts(bool crossBlock)
    {
        var old = Store(-64); var independent = Store(-80); var call = Call(); var query = Query();
        var begin = new Block { Instructions = [old, independent, call] };
        var end = new Block { Instructions = [query] };
        MatchContext context;
        if (crossBlock) { Link(begin, end); context = Context(begin, end); }
        else { begin.Instructions.Add(query); context = Context(begin); }
        var flow = Flow(context, call);
        Assert.That(flow.ReachingStore(-64, 8, call), Is.SameAs(old));
        Assert.That(flow.ReachingStore(-64, 8, query), Is.SameAs(call));
        Assert.That(flow.ReachingStore(-64, 4, query), Is.SameAs(call));
        Assert.That(flow.ReachingStore(-60, 4, query), Is.SameAs(call));
        Assert.That(flow.ReachingStore(-64, 9, query), Is.Null);
        Assert.That(flow.ReachingStore(-65, 1, query), Is.Null);
        Assert.That(flow.ReachingStore(-80, 8, query), Is.Null);
    }

    [TestCase(false)] [TestCase(true)]
    public void MissingSummaryRetainsExistingUnknownCallBehavior(bool callbackPresent)
    {
        var old = Store(-64); var call = Call(); var query = Query();
        var context = Context(new Block { Instructions = [old, call, query] });
        var flow = callbackPresent ? Flow(context) : new FrameMemoryFlow(context);
        Assert.That(flow.ReachingStore(-64, 8, query), Is.Null);
    }

    [TestCase(0)] [TestCase(1)] [TestCase(2)]
    public void JoinNeedsTheSameProducerOnEveryIncomingPath(int variant)
    {
        var call = Call(); var other = Call(); var query = Query();
        var begin = new Block(); var left = new Block(); var right = new Block(); var join = new Block { Instructions = [query] };
        if (variant == 0) begin.Instructions.Add(call);
        else left.Instructions.Add(call);
        if (variant == 2) right.Instructions.Add(other);
        Link(begin, left); Link(begin, right); Link(left, join); Link(right, join);
        var flow = Flow(Context(begin, left, right, join), call, other);
        Assert.That(flow.ReachingStore(-64, 8, query), variant == 0 ? Is.SameAs(call) : Is.Null);
    }

    [Test]
    public void TwoCallsReusingOneSlotKeepTheirSeparateIdentities()
    {
        var first = Call(); var beforeSecond = Query(); var second = Call(); var afterSecond = Query();
        var flow = Flow(Context(new Block { Instructions = [first, beforeSecond, second, afterSecond] }), first, second);
        Assert.That(flow.ReachingStore(-64, 8, beforeSecond), Is.SameAs(first));
        Assert.That(flow.ReachingStore(-64, 8, afterSecond), Is.SameAs(second));
    }

    [TestCase(-64, 1, false)] [TestCase(-62, 2, false)] [TestCase(-68, 8, false)]
    [TestCase(-56, 8, true)] [TestCase(-80, 8, true)]
    public void OverlapIsCheckedAcrossFrameSlotVersions(int offset, int width, bool survives)
    {
        var call = Call(); var overwrite = Store(offset, width, 19); var query = Query();
        var flow = Flow(Context(new Block { Instructions = [call, overwrite, query] }), call);
        Assert.That(flow.ReachingStore(-64, 8, query), survives ? Is.SameAs(call) : Is.Null);
        Assert.That(flow.ReachingStore(offset, width, query), Is.SameAs(overwrite));
    }

    [TestCase("unknown-call")] [TestCase("ordered-load")] [TestCase("unknown-store")]
    public void UnprovedEffectsStillKillTheCallWrite(string effect)
    {
        var call = Call(); var query = Query();
        var instruction = effect switch
        {
            "unknown-call" => Call(),
            "ordered-load" => new Instruction(-1, OpCode.Move, Local("read"), new MemoryOperand(Local("address")))
                { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, true) },
            _ => new Instruction(-1, OpCode.Move, new MemoryOperand(Local("address")), new Immediate(7))
                { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) }
        };
        var flow = Flow(Context(new Block { Instructions = [call, instruction, query] }), call);
        Assert.That(flow.ReachingStore(-64, 8, query), Is.Null);
    }

    [TestCase(false)] [TestCase(true)]
    public void OnlyCapturesOfTheCurrentProvedNativeVoidProducerPreserveItsWrite(bool crossBlock)
    {
        var call = Call(); var query = Query();
        // The real ARM64 lifting path emits twelve captures, not just V0..V3.
        var captures = Enumerable.Range(0, 4).SelectMany(lane =>
            new[] { Capture(call, lane), CaptureAlias(call, lane, false), CaptureAlias(call, lane, true) }).ToArray();
        var begin = new Block { Instructions = [call] };
        var end = new Block { Instructions = [..captures, query] };
        MatchContext context;
        if (crossBlock) { Link(begin, end); context = Context(begin, end); }
        else { begin.Instructions.AddRange(end.Instructions); context = Context(begin); }
        var flow = Flow(context, call);
        Assert.That(flow.ReachingStore(-64, 8, query), Is.SameAs(call));
        foreach (var capture in captures) Assert.That(capture.Operands[1], Is.SameAs(call));
    }

    [TestCase("ordered")] [TestCase("different-transfer")] [TestCase("different-width")]
    [TestCase("wrong-offset")] [TestCase("wrong-register")] [TestCase("wrong-lane")]
    [TestCase("memory-destination")] [TestCase("memory-write")]
    public void LaneAnnotationsAreExemptOnlyForTheExactRegisterCapture(string variant)
    {
        var call = Call(); var query = Query(); var capture = CaptureAlias(call, 2, true);
        switch (variant)
        {
            case "ordered": capture.NativeMemoryLane = new(16, 8, 8, true); break;
            case "different-transfer": capture.NativeMemoryLane = new(32, 8, 8, false); break;
            case "different-width": capture.NativeMemoryLane = new(16, 8, 4, false); break;
            case "wrong-offset": capture.NativeMemoryLane = new(16, 0, 8, false); break;
            case "wrong-register": capture.SetOperand(0, Local("X2")); break;
            case "wrong-lane": capture.SetOperand(2, new Immediate(1)); break;
            case "memory-destination": capture.SetOperand(0, new MemoryOperand(Local("address"))); break;
            case "memory-write": capture.MemoryAccessSize = 8; break;
        }
        var flow = Flow(Context(new Block { Instructions = [call, capture, query] }), call);
        Assert.That(flow.ReachingStore(-64, 8, query), Is.Null);
    }

    [Test]
    public void CachedPrefixesKeepEarlierSnapshotsAndSupportOutOfOrderQueries()
    {
        var first = Call(); var afterFirst = Query(); var overwrite = Store(-64, 4, 23);
        var afterOverwrite = Query(); var second = Call(); var afterSecond = Query(); var afterAlias = Query();
        var block = new Block { Instructions = [first, afterFirst, overwrite, afterOverwrite, second,
            afterSecond, CaptureAlias(second, 0, false), afterAlias] };
        var flow = Flow(Context(block), first, second);
        Assert.That(flow.ReachingStore(-64, 8, afterFirst), Is.SameAs(first));
        Assert.That(flow.ReachingStore(-64, 8, afterSecond), Is.SameAs(second));
        Assert.That(flow.ReachingStore(-64, 8, afterOverwrite), Is.Null);
        Assert.That(flow.ReachingStore(-64, 4, afterOverwrite), Is.SameAs(overwrite));
        Assert.That(flow.ReachingStore(-64, 8, afterAlias), Is.SameAs(second));
        Assert.That(flow.ReachingStore(-64, 8, first), Is.Null);
        Assert.That(flow.ReachingStore(-64, 8, afterFirst), Is.SameAs(first));
        Assert.That(flow.ReachingStoreAtExit(-64, 8, block), Is.SameAs(second));
    }

    [TestCase("unknown-producer")] [TestCase("old-producer")] [TestCase("frame-destination")]
    [TestCase("invalid-lane")] [TestCase("memory-effect")] [TestCase("hidden-call")]
    public void UnprovedOrEffectfulCapturesStillInvalidateMemory(string variant)
    {
        var old = Call(); var call = Call(); var query = Query(); var capture = Capture(call);
        switch (variant)
        {
            case "unknown-producer": capture.SetOperand(1, Call()); break;
            case "old-producer": capture.SetOperand(1, old); break;
            case "frame-destination": capture.SetOperand(0, Local("stack_-40_v7")); break;
            case "invalid-lane": capture.SetOperand(2, new Immediate(4)); break;
            case "memory-effect": capture.MemoryAccessSize = 8; break;
            case "hidden-call": capture.ResolvedCallName = "unproved"; break;
        }
        var flow = Flow(Context(new Block { Instructions = [old, call, capture, query] }), old, call);
        Assert.That(flow.ReachingStore(-64, 8, query), Is.Null);
    }

    [TestCase(-64L, 0)] [TestCase(-64L, -1)] [TestCase(long.MaxValue, 1)] [TestCase(long.MaxValue - 7, 8)]
    public void InvalidSummaryRangesAreNotRegistered(long start, int width)
    {
        var call = Call(); var query = Query(); var context = Context(new Block { Instructions = [Store(-64), call, query] });
        var flow = new FrameMemoryFlow(context, normalReturnWrite: instruction => ReferenceEquals(instruction, call) ? (start, width) : null);
        Assert.That(flow.ReachingStore(-64, 8, query), Is.Null);
        Assert.That(flow.ReachingStore(start, 1, query), Is.Null);
    }

    [TestCase(long.MinValue)] [TestCase(long.MaxValue - 8)]
    public void ValidExtremeRangesDoNotOverflow(long start)
    {
        var call = Call(); var query = Query(); var context = Context(new Block { Instructions = [call, query] });
        var flow = new FrameMemoryFlow(context, normalReturnWrite: instruction => ReferenceEquals(instruction, call) ? (start, 8) : null);
        Assert.That(flow.ReachingStore(start, 8, query), Is.SameAs(call));
        Assert.That(flow.ReachingStore(start + 7, 1, query), Is.SameAs(call));
    }

    [Test]
    public void NonCallsAndOrderedCallsCannotAcquireASummary()
    {
        var nonCall = Query(); var call = Call(); call.NativeMemoryAccess = new(8, 64, false, false, true);
        var middle = Query(); var end = Query(); var context = Context(new Block { Instructions = [nonCall, middle, call, end] });
        var flow = new FrameMemoryFlow(context, normalReturnWrite: _ => (-64L, 8));
        Assert.That(flow.ReachingStore(-64, 8, middle), Is.Null);
        Assert.That(flow.ReachingStore(-64, 8, end), Is.Null);
    }

    [Test]
    public void SummaryCallbackIsSnapshottedBeforeFixedPointAndQueries()
    {
        var call = Call(); var query = Query(); var begin = new Block { Instructions = [call] };
        var loop = new Block { Instructions = [query] }; Link(begin, loop); Link(loop, loop);
        var count = 0;
        var flow = new FrameMemoryFlow(Context(begin, loop), normalReturnWrite: instruction =>
        { count++; return ReferenceEquals(instruction, call) && count == 1 ? (-64L, 8) : null; });
        Assert.That(flow.ReachingStore(-64, 8, query), Is.SameAs(call));
        Assert.That(flow.ReachingStoreAtExit(-64, 8, loop), Is.SameAs(call));
        Assert.That(count, Is.EqualTo(1));
    }

    [TestCase(false)] [TestCase(true)]
    public void LoopCannotRetainTheOutputAfterAnOverlappingWrite(bool unknownCall)
    {
        var call = Call(); var query = Query(); var begin = new Block { Instructions = [call] };
        var header = new Block { Instructions = [query] };
        var body = new Block { Instructions = [unknownCall ? Call() : Store(-63, 1, 23)] };
        Link(begin, header); Link(header, body); Link(body, header);
        var flow = Flow(Context(begin, header, body), call);
        Assert.That(flow.ReachingStore(-64, 8, query), Is.Null);
    }
}
