using System;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class Arm64EmptyFunctionProofTests
{
    private static ElfUnwindIndex.Frame F(ulong a)=>new(0,a,a+4,0,[],null);
    [TestCase(0x1000UL,0x2000UL)] [TestCase(0x2000UL,0x1000UL)]
    public void ProvesBothDirectionsOfAnExactTailThunk(ulong entry,ulong target)
    {
        var b=0x14000000U|unchecked((uint)(((long)target-(long)entry)>>2))&0x3ffffff;
        Assert.That(Arm64EmptyFunctionProof.Describe(entry,F,a=>a==entry?b:a==target?0xd65f03c0:null),Is.True);
    }
    [TestCase(0x94000400U)] [TestCase(0xd65f0000U)] [TestCase(0xd503201fU)] [TestCase(0x14000000U)]
    public void RejectsCallsOtherReturnRegistersNopsAndCycles(uint word)
        =>Assert.That(Arm64EmptyFunctionProof.Describe(0x1000,F,_=>word),Is.False);
    [Test] public void NeighbouringBytesCannotSupplyTheMissingBoundary()
        =>Assert.That(Arm64EmptyFunctionProof.Describe(0x1000,a=>F(a)with{End=a+8},_=>0xd65f03c0),Is.False);
    [Test] public void UnknownLsdaIsNeverAnEmptyFunction()
        =>Assert.That(Arm64EmptyFunctionProof.Describe(0x1000,a=>F(a)with{ExceptionDataIssue="unreadable"},_=>0xd65f03c0),Is.False);
}
