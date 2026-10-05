using System;
using System.Linq;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class Arm64GlobalMemoryOnlyProofTests
{
    // A full, byte-verified FDE from the demo2 binary. Addresses are relocated
    // fixture data; the checker uses provenance/ranges, not these addresses.
    private static uint[] Body()=>[0xb000bf28,0xb9454908,0x340001e8,0xf000ae8a,0xd3528008,0x9101014a,
        0x528c9c0b,0xd34cfc09,0x72a0008b,0x5280002c,0x8b080d48,0x8b0b0108,
        0x9ac92189,0xc85f7d0a,0xaa09014a,0xc80b7d0a,0x35ffffab,0xd65f03c0];
    private static bool Prove(uint[] words,bool mapped=true)
    {
        var code=Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),0xe8e334,new(true,true,false)).ToArray();
        return Arm64GlobalMemoryOnlyProof.Describe(code,a=>words[(a-0xe8e334)/4],(start,end)=>mapped&&start>=0x2000000&&end<=0x2800000);
    }
    [Test] public void NativeBitmapHashConsumerNeverDereferencesItsInput()=>Assert.That(Prove(Body()),Is.True);
    [Test] public void ModuleRangeMustBeIndependentlyValidated()=>Assert.That(Prove(Body(),false),Is.False);
    [Test]
    public void ExitSummaryPreservesInputPointersAndJoinsEveryReturnPath()
    {
        var words=Body();var code=Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),0xe8e334,new(true,true,false)).ToArray();
        var exits=Arm64GlobalMemoryOnlyProof.DescribeExit(code,a=>words[(a-0xe8e334)/4],(_,_)=>true);
        Assert.That(exits,Is.Not.Null);
        Assert.That(exits!.Sources[0],Is.EqualTo(0),"X0 is not a C# result but still preserves the address");
        Assert.That(exits.Sources[1],Is.EqualTo(1));
        Assert.That(exits.Sources[19],Is.EqualTo(19));
        Assert.That(exits.Sources[8],Is.EqualTo(-1));
        Assert.That(exits.Sources[9],Is.EqualTo(-2),"the early return retains X9, the bitmap path overwrites it");
    }

    [TestCase(0xaa0003e2U,0)] // mov x2,x0
    [TestCase(0x2a0003e2U,-2)] // mov w2,w0: truncated addresses are not full pointer aliases
    public void ExitCopiesTrackTheIncomingRegisterAndWidth(uint copy,int origin)
    {
        var words=Body().Append(0xd65f03c0U).ToArray();words[17]=copy;
        var code=Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),0xe8e334,new(true,true,false)).ToArray();
        var exits=Arm64GlobalMemoryOnlyProof.DescribeExit(code,a=>words[(a-0xe8e334)/4],(_,_)=>true);
        Assert.That(exits,Is.Not.Null);
        Assert.That(exits!.Sources[2],Is.EqualTo(origin));
    }
    [TestCase(1,0xb9400008U)] // read caller buffer as the flag
    [TestCase(13,0xc85f7c0aU)] // exclusive read through caller pointer X0
    [TestCase(15,0xc80b7c0aU)] // exclusive store through caller pointer X0
    [TestCase(15,0xc80b7d00U)] // store the full pointer value to global memory
    [TestCase(4,0xaa0003e8U)] // retain full pointer rather than bounded extracted bits
    [TestCase(10,0x8b000148U)] // include the unbounded full pointer in the destination
    [TestCase(17,0xd65f0000U)] // return through the pointer
    public void RejectsCallerReadsWritesAddressEscapesAndUnboundedGlobalIndex(int index,uint word)
    {var words=Body();words[index]=word;Assert.That(Prove(words),Is.False);}
}
