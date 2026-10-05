using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Isil;

public class ExceptionAwareNoReturnTests
{
    private const ulong Throw = 0x5000, Resume = 0x5010;
    private const uint Ret = 0xD65F03C0, Nop = 0xD503201F;
    private static uint Branch(ulong at, ulong target, bool link = true) =>
        (link ? 0x94000000U : 0x14000000U) | (uint)(((long)target - (long)at) / 4 & 0x3ffffff);
    private static Arm64NoReturnProof Proof(Dictionary<ulong,uint[]> bodies,
        Dictionary<ulong,ElfUnwindIndex.CallSite[]?> regions, int budget=512)
    {
        var code=bodies.SelectMany(p=>Disassembler.Disassemble(p.Value.SelectMany(BitConverter.GetBytes).ToArray(),p.Key).ToList())
            .ToDictionary(i=>i.Address);
        return new(at=>code.TryGetValue(at,out var i)?i:null,
            at=>bodies.TryGetValue(at,out var words)?at+(uint)words.Length*4:null,
            at=>at is Throw or Resume,budget,at=>regions.TryGetValue(at,out var sites)?sites:[]);
    }
    private static ElfUnwindIndex.CallSite Site(ulong start,ulong pad) => new(start,start+4,pad,0);

    [Test] public void CatchReturningFromAThrowingCallPreventsNoReturn()
    {
        var proof=Proof(new(){[0x1000]=[Branch(0x1000,Throw),Ret,Ret]},new(){[0x1000]=[Site(0x1000,0x1008)]});
        Assert.That(proof.Proves(0x1000),Is.False);
    }

    [Test] public void CleanupFollowedByResumeCannotReturnToCaller()
    {
        var proof=Proof(new(){[0x1000]=[Branch(0x1000,Throw),Ret,Branch(0x1008,0x1100),Branch(0x100c,Resume)],
            [0x1100]=[Ret]},new(){[0x1000]=[Site(0x1000,0x1008)]});
        Assert.That(proof.Proves(0x1000),Is.True);
    }

    [Test] public void NestedCalleeWithReturningCatchIsNotAThrowWrapper()
    {
        var proof=Proof(new(){[0x1000]=[Branch(0x1000,0x1100),Ret],
            [0x1100]=[Branch(0x1100,Throw),Ret,Ret]},new(){[0x1100]=[Site(0x1100,0x1108)]});
        Assert.That(proof.Proves(0x1000),Is.False);
    }

    [TestCase(false)] [TestCase(true)]
    public void OrdinaryCallBeforeTerminalContinuationStillMayReachReturningCatch(bool indirect)
    {
        var proof=Proof(new(){[0x1000]=[indirect?0xD63F0000:Branch(0x1000,0x1100),Branch(0x1004,Throw),Ret],
            [0x1100]=[Ret]},new(){[0x1000]=[Site(0x1000,0x1008)]});
        Assert.That(proof.Proves(0x1000),Is.False);
    }

    [TestCase(false)] [TestCase(true)]
    public void ExceptionThrownDuringCleanupMustAlsoHaveATerminalContinuation(bool secondaryReturns)
    {
        var proof=Proof(new(){[0x1000]=[Branch(0x1000,Throw),Ret,Branch(0x1008,0x1100),Branch(0x100c,Resume),
            secondaryReturns?Ret:Branch(0x1010,Resume)], [0x1100]=[Ret]},
            new(){[0x1000]=[Site(0x1000,0x1008),Site(0x1008,0x1010)]});
        Assert.That(proof.Proves(0x1000),Is.EqualTo(!secondaryReturns));
    }

    [Test] public void TailCallCannotIgnoreItsLocalReturningHandler()
    {
        var proof=Proof(new(){[0x1000]=[Branch(0x1000,Throw,false),Ret]},new(){[0x1000]=[Site(0x1000,0x1004)]});
        Assert.That(proof.Proves(0x1000),Is.False);
    }

    [Test] public void MissingOrInvalidExceptionEvidenceCannotBeAssumedEmpty()
    {
        var body=new Dictionary<ulong,uint[]>{[0x1000]=[Branch(0x1000,Throw),Ret,Branch(0x1008,Resume)]};
        foreach(var sites in new ElfUnwindIndex.CallSite[]?[]{null,[Site(0x1000,0x1002)],[Site(0x1000,0x2000)],
            [Site(0x1000,0x1008),Site(0x1000,0x1008)],[new(0x1000,0x1010,0x1008,0)]})
            Assert.That(Proof(body,new(){[0x1000]=sites}).Proves(0x1000),Is.False);
    }

    [Test] public void ExceptionCycleWithoutTerminalEvidenceDoesNotProveItself()
    {
        var proof=Proof(new(){[0x1000]=[Branch(0x1000,Throw),Ret,Branch(0x1008,Throw)]},
            new(){[0x1000]=[Site(0x1000,0x1008),Site(0x1008,0x1008)]});
        Assert.That(proof.Proves(0x1000),Is.False);
    }

    [Test] public void HandlerTraversalSharesTheFiniteInstructionBudget()
    {
        var proof=Proof(new(){[0x1000]=[Branch(0x1000,Throw),Ret,Nop,Branch(0x100c,Resume)]},
            new(){[0x1000]=[Site(0x1000,0x1008)]},3);
        Assert.That(proof.Proves(0x1000),Is.False);
    }

    [TestCase(false)] [TestCase(true)]
    public void ShortWrapperCandidatesRequireFullNormalAndExceptionProof(bool returningHandler)
    {
        var frame=new ElfUnwindIndex.Frame(0,0x1000,0x100c,0,[Site(0x1000,0x1008)],null);
        var proof=Proof(new(){[0x1000]=[Branch(0x1000,Throw),Ret,
            returningHandler?Ret:Branch(0x1008,Resume)]},new(){[0x1000]=frame.CallSites.ToArray()});
        Assert.That(proof.ProveSmallWrappers([frame]).Any(),Is.EqualTo(!returningHandler));
    }

    [Test] public void ReturningCalleeAndMissingBoundaryCannotBecomeShortWrapperProof()
    {
        var frame=new ElfUnwindIndex.Frame(0,0x1000,0x1008,0,[],null);
        var proof=Proof(new(){[0x1000]=[Nop,Branch(0x1004,0x1100)],[0x1100]=[Ret]},new());
        Assert.That(proof.ProveSmallWrappers([frame]),Is.Empty);
        Assert.That(proof.ProveSmallWrappers([frame with {End=0x100c}]),Is.Empty);
        Assert.That(proof.ProveSmallWrappers([frame with {ExceptionDataIssue="bad LSDA"}]),Is.Empty);
    }
}
