using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.InstructionSets;

namespace Cpp2IL.Core.Tests.Isil;

public class ElfUnwindTests
{
    // A real DWARF32 zLR CIE, pcrel/sdata4 FDE and a cleanup-only LSDA.
    private static byte[] Image()
    {
        var b = new byte[512];
        byte[] cie = [0x10,0,0,0, 0,0,0,0, 1,(byte)'z',(byte)'L',(byte)'R',0,1,0x7c,30,2,0x1b,0x1b,0];
        cie.CopyTo(b,0);
        void Word(int p,int v) => BitConverter.GetBytes(v).CopyTo(b,p);
        Word(20,20); Word(24,24); Word(28,0x2000-(0x1000+28)); Word(32,0xb4);
        b[36]=4; Word(37,0x1080-(0x1000+37));
        byte[] lsda=[0xff,0xff,1,5, 0x10,0x20,0xa0,1,0]; // call [2010,2030), landing 20a0, action 0
        lsda.CopyTo(b,128);
        return b;
    }

    private static ElfUnwindIndex Parse(byte[] b) => ElfUnwindIndex.Parse(b,
        [new(".eh_frame",0x1000,0,44,false),new(".gcc_except_table",0x1080,128,64,false),new("code",0x2000,256,256,true)]);

    [Test]
    public void ThrowHelperScanCannotBorrowAnAdjacentHelpersExceptionString()
    {
        var image=Image();
        BitConverter.GetBytes(8).CopyTo(image,32); // STP LR; BL noreturn; then another helper starts.
        var index=Parse(image);
        Assert.That(NewArmV8InstructionSet.BoundThrowHelperWindow(index,0x2000,192),Is.EqualTo(8));
        Assert.That(NewArmV8InstructionSet.BoundThrowHelperWindow(index,0x2000,4),Is.EqualTo(4));
        Assert.That(NewArmV8InstructionSet.BoundThrowHelperWindow(index,0x2004,192),Is.EqualTo(192),"Interior entries have no independently proved FDE boundary.");
    }

    [Test]
    public void CleanupPastNormalReturnBelongsToTheAnchoredRange()
    {
        var index=Parse(Image());
        var frame=index.Select(0x2000,0x2100,out var issue);
        Assert.That(issue,Is.Null);
        Assert.That(frame,Is.Not.Null);
        Assert.That(frame!.End,Is.EqualTo(0x20b4));
        Assert.That(frame.CallSites.Single().LandingPad,Is.EqualTo(0x20a0));
        Assert.That(frame.CallSites.Single().Start,Is.EqualTo(0x2010));
        Assert.That(frame.CallSites.Single().End,Is.EqualTo(0x2030));
        Assert.That(frame.CallSites.Single().IsCleanupOnly,Is.True);
    }

    [TestCase(0x2004,0x2100)] // shared FDE / interior entry is not a new complete function
    [TestCase(0x2000,0x2080)] // known managed entry inside the FDE is a conflict
    public void AmbiguousOwnershipDoesNotOverrideMetadata(int start,int next)
    {
        Assert.That(Parse(Image()).Select((ulong)start,(ulong)next,out var issue),Is.Null);
        Assert.That(issue,Is.Not.Null);
    }

    [Test]
    public void MalformedLsdaPreservesFdeButDoesNotInventExceptionEdges()
    {
        var b=Image(); b[131]=127;
        var frame=Parse(b).Frames.Single();
        Assert.That(frame.End,Is.EqualTo(0x20b4));
        Assert.That(frame.CallSites,Is.Empty);
        Assert.That(frame.ExceptionDataIssue,Is.Not.Null);
    }

    [TestCase(20,0x7fffffff)] // record length overflow
    [TestCase(24,0x7fffffff)] // invalid backward CIE reference
    [TestCase(32,-1)] // invalid negative range
    public void MalformedRecordsCannotBecomeBoundaries(int offset,int value)
    {
        var b=Image(); BitConverter.GetBytes(value).CopyTo(b,offset);
        Assert.That(Parse(b).Frames,Is.Empty);
    }

    [TestCase(false)] [TestCase(true)]
    public void OverlappingFdesAreNotSilentlyResolvedByFirstMatch(bool truncatedAugmentation)
    {
        var b=Image(); Array.Copy(b,20,b,44,24);
        BitConverter.GetBytes(48).CopyTo(b,48);
        BitConverter.GetBytes(0x2000-(0x1000+52)).CopyTo(b,52);
        BitConverter.GetBytes(0x1080-(0x1000+61)).CopyTo(b,61);
        if (truncatedAugmentation) b[60]=0; // optional LSDA pointer is missing, but coverage is still known
        var index=ElfUnwindIndex.Parse(b,[new(".eh_frame",0x1000,0,68,false),new(".gcc_except_table",0x1080,128,64,false),new("code",0x2000,256,256,true)]);
        Assert.That(index.Select(0x2000,0x2100,out var issue),Is.Null);
        Assert.That(issue,Does.Contain("overlap"));
    }
}
