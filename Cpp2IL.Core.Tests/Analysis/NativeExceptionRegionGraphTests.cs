using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeExceptionRegionGraphTests
{
    private static ulong A(int i) => 0x1000UL + (ulong)i * 4;
    private static uint B(int from, int to) => 0x14000000U | (uint)(to-from) & 0x3ffffff;
    private static uint Bl(int i) => 0x94000000U | (0x2000U-(uint)A(i))/4;
    private static uint[] Body() => [B(0,4), Bl(1), B(2,7), 0xd65f03c0,
        Bl(4), B(5,7), 0xd65f03c0, Bl(7), 0xd65f03c0, Bl(9)];
    private static ElfUnwindIndex.Frame Frame() => new(0,A(0),A(10),0x3000,
        [new(A(4),A(5),A(1),3),new(A(7),A(8),A(9),0)],null);
    private static NativeExceptionRegionGraph Graph(uint[]? words = null, ElfUnwindIndex.Frame? frame = null,
        bool throwFromBody = false, int budget = 2_000_000)
    {
        var code=Disassembler.Disassemble((words ?? Body()).SelectMany(BitConverter.GetBytes).ToArray(),A(0),new(true,true,false)).ToList();
        var calls=code.Where(i=>i.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR).ToDictionary(i=>i.Address,i=>
            new NativeExceptionCall(i.Address,i.Mnemonic==Arm64Mnemonic.BL ? i.BranchTarget : null,false,
                i.Address==A(9) ? NativeExceptionOperation.ResumeUnwind : throwFromBody && i.Address==A(4) ? NativeExceptionOperation.Throw : null,
                NativeExceptionRoute.Unknown,null));
        return NativeExceptionRegionGraph.Describe(frame ?? Frame(),null,code,calls,workBudget:budget);
    }

    [Test] public void LandingPadMayPhysicallyPrecedeItsProtectedCall()
    {
        var g=Graph(); Assert.That(g.IsComplete,Is.True);
        Assert.That(g.Nodes[A(4)].ExceptionalSuccessor,Is.EqualTo(A(1)));
        Assert.That(g.Nodes[A(1)].MayReachNormally,Is.False);
        Assert.That(g.PossibleNormalRegions,Does.Contain(Frame().CallSites[0]));
        Assert.That(g.Nodes[A(3)].MayReachNormally,Is.False);
    }

    [Test] public void SharedCleanupAndSecondaryExceptionRetainAllPossibleOrigins()
    {
        var g=Graph();var first=g.Entries.Single(e=>e.LandingPad==A(1)).Id;
        var second=g.Entries.Single(e=>e.LandingPad==A(9)).Id;
        Assert.That(g.Nodes[A(7)].MayReachNormally,Is.True);
        Assert.That(g.Nodes[A(7)].PossibleExceptionOrigins,Does.Contain(first));
        Assert.That(g.Nodes[A(7)].ExceptionalSuccessor,Is.EqualTo(A(9)));
        Assert.That(g.Nodes[A(9)].PossibleExceptionOrigins,Is.EquivalentTo(new[]{first,second}));
        Assert.That(g.Nodes[A(9)].MayReachNormally,Is.False);
        // It is unsound to partition all LSDA rows into primary/secondary solely
        // using ordinary structural reachability: this cleanup is shared.
        Assert.That(g.PossibleNormalRegions,Has.Count.EqualTo(2));
    }

    [Test] public void ThrowHasAnExceptionalSuccessorEvenThoughItNeverReturnsNormally()
    {
        var g=Graph(throwFromBody:true);
        Assert.That(g.Nodes[A(4)].Successors,Is.Empty);
        Assert.That(g.Nodes[A(4)].ExceptionalSuccessor,Is.EqualTo(A(1)));
        Assert.That(g.Nodes[A(5)].MayReachNormally,Is.False);
        Assert.That(g.Nodes[A(7)].MayReachNormally,Is.False);
        Assert.That(g.Nodes[A(7)].PossibleExceptionOrigins,Is.Not.Empty);
    }

    [Test] public void UnknownIndirectCallKeepsTheLsdaEdge()
    {
        var words=Body();words[4]=0xd63f0100; // BLR X8
        var g=Graph(words);Assert.That(g.IsComplete,Is.True);
        Assert.That(g.Nodes[A(4)].ExceptionalSuccessor,Is.EqualTo(A(1)));
        Assert.That(g.Nodes[A(4)].Successors,Is.EqualTo(new[]{A(5)}));
    }

    [Test] public void UnknownJumpIsIncompleteNotProofThatOtherBlocksAreDead()
    {
        var words=Body();words[0]=0xd61f0100;
        var g=Graph(words);Assert.That(g.IsComplete,Is.False);
        Assert.That(g.Issues.Single(),Does.Contain("0x1000: Unresolved indirect branch"));
        Assert.That(g.Nodes,Has.Count.EqualTo(words.Length));
    }

    [Test] public void ActionDecodeFailureDoesNotDiscardKnownExceptionalEdges()
    {
        var g=Graph(frame:Frame() with {ActionDataIssue="unknown RTTI"});
        Assert.That(g.IsComplete,Is.True);Assert.That(g.ActionIssue,Is.EqualTo("unknown RTTI"));
        Assert.That(g.Nodes[A(4)].ExceptionalSuccessor,Is.EqualTo(A(1)));
    }

    [Test] public void BadRangesAndTruncatedNativeBodiesCannotProduceACompleteGraph()
    {
        Assert.That(Graph(Body()[..^1]).IsComplete,Is.False);
        Assert.That(Graph(frame:Frame() with {CallSites=[new(A(4)+1,A(5),A(1),3)]}).IsComplete,Is.False);
        Assert.That(Graph(frame:Frame() with {CallSites=[new(A(4),A(6),A(1),3),new(A(5),A(7),A(9),0)]}).IsComplete,Is.False);
        Assert.That(Graph(frame:Frame() with {CallSites=[new(A(4),A(5),A(10),3)]}).IsComplete,Is.False);
    }

    [Test] public void MultipleActionsAtOneLandingPadRemainSeparateContracts()
    {
        var g=Graph(frame:Frame() with {CallSites=[new(A(4),A(5),A(1),3),new(A(7),A(8),A(1),5)]});
        Assert.That(g.Entries,Has.Count.EqualTo(1));
        Assert.That(g.Entries[0].Regions.Select(r=>r.Action),Is.EqualTo(new ulong[]{3,5}));
    }

    [Test] public void WorkLimitDoesNotProduceAFalseCompleteResult()
    {
        var g=Graph(budget:0);Assert.That(g.IsComplete,Is.False);
        Assert.That(g.Issues,Has.Some.Contains("work budget"));
    }

    [TestCase(false)] [TestCase(true)]
    public void OnlyCompleteInRangeJumpTablesCloseAnIndirectEdge(bool invalid)
    {
        var words=Body();words[0]=0xd61f0100;
        var code=Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),A(0),new(true,true,false)).ToList();
        var calls=new Dictionary<ulong,NativeExceptionCall> { [A(9)]=new(A(9),0x2000,false,NativeExceptionOperation.ResumeUnwind,NativeExceptionRoute.Caller,null) };
        var g=NativeExceptionRegionGraph.Describe(Frame(),null,code,calls,
            indirectTargets:_=>invalid ? new[]{A(4),A(10)} : new[]{A(4),A(6)});
        Assert.That(g.IsComplete,Is.EqualTo(!invalid));
        if (!invalid) Assert.That(g.Nodes[A(0)].Successors,Is.EqualTo(new[]{A(4),A(6)}));
    }

    [Test] public void OriginsAcrossBitsetWordsSurviveMerging()
    {
        var words=new List<uint>{B(0,72)};
        for(var i=1;i<=70;i++) words.Add(B(i,71));
        words.Add(0xd65f03c0);
        for(var i=72;i<142;i++) words.Add(Bl(i));
        words.Add(0xd65f03c0);
        var code=Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),A(0),new(true,true,false)).ToList();
        var frame=new ElfUnwindIndex.Frame(0,A(0),A(words.Count),0x3000,
            Enumerable.Range(0,70).Select(i=>new ElfUnwindIndex.CallSite(A(72+i),A(73+i),A(i+1),0)).ToArray(),null);
        var g=NativeExceptionRegionGraph.Describe(frame,null,code,new Dictionary<ulong,NativeExceptionCall>());
        Assert.That(g.IsComplete,Is.True);
        Assert.That(g.Nodes[A(71)].PossibleExceptionOrigins,Is.EqualTo(Enumerable.Range(0,70)));
    }
}
