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

    private static byte[] CatchImage(byte action = 3)
    {
        var image = Image();
        // typeBase raw=160; call table ends at 138; action 3 links backwards to cleanup 1.
        byte[] lsda = [0xff, 3, 29, 1, 5, 0x10, 0x20, 0xa0, 1, action, 0, 0, 1, 0x7d, 2, 0];
        lsda.CopyTo(image, 128);
        BitConverter.GetBytes(0x20c0U).CopyTo(image, 156); // RTTI index 1
        BitConverter.GetBytes(0U).CopyTo(image, 152); // RTTI index 2: catch-all
        return image;
    }

    [TestCase(false, false)] [TestCase(true, false)] [TestCase(true, true)]
    public void PersonalityIdentityPreservesIndirectSlotAndDoesNotEraseCoverage(bool indirect, bool unmapped)
    {
        var image = Image();
        // zPLR CIE is 28 bytes; the following FDE is 24 bytes.
        byte[] cie = [24,0,0,0, 0,0,0,0, 1,(byte)'z',(byte)'P',(byte)'L',(byte)'R',0,1,0x7c,30,7,
            (byte)(indirect ? 0x9b : 0x1b),0,0,0,0,0x1b,0x1b,0,0,0];
        cie.CopyTo(image, 0);
        var encoded = indirect ? (unmapped ? 0x3000 : 0x20c0) : 0x2040;
        BitConverter.GetBytes(encoded - 0x1013).CopyTo(image, 19);
        BitConverter.GetBytes(0x2040UL).CopyTo(image, 448);
        BitConverter.GetBytes(20).CopyTo(image, 28);
        BitConverter.GetBytes(32).CopyTo(image, 32);
        BitConverter.GetBytes(0x2000 - 0x1024).CopyTo(image, 36);
        BitConverter.GetBytes(0xb4).CopyTo(image, 40);
        image[44] = 4; BitConverter.GetBytes(0x1080 - 0x102d).CopyTo(image, 45);
        var frame = ElfUnwindIndex.Parse(image,
            [new(".eh_frame",0x1000,0,52,false),new(".gcc_except_table",0x1080,128,64,false),new("code",0x2000,256,256,true)]).Frames.Single();
        Assert.That(frame.End, Is.EqualTo(0x20b4UL)); Assert.That(frame.CallSites, Has.Count.EqualTo(1));
        Assert.That(frame.Personality!.Address, Is.EqualTo(unmapped ? 0UL : 0x2040UL));
        Assert.That(frame.Personality.IndirectSlot, Is.EqualTo(indirect ? (ulong)encoded : 0UL));
        Assert.That(frame.Personality.Issue == null, Is.EqualTo(!unmapped));
    }

    [Test] public void TypedCatchChainPreservesItsBackwardCleanupLink()
    {
        var frame = Parse(CatchImage()).Frames.Single();
        Assert.That(frame.ExceptionDataIssue, Is.Null); Assert.That(frame.ActionDataIssue, Is.Null);
        var chain = frame.ActionChains[3];
        Assert.That(chain.Select(a => a.TypeFilter), Is.EqualTo(new long[] { 1, 0 }));
        Assert.That(chain[0].Address, Is.EqualTo(0x108cUL));
        Assert.That(chain[0].TypeInfo, Is.EqualTo(0x20c0UL));
        Assert.That(chain[0].NextDisplacement, Is.EqualTo(-3));
        Assert.That(chain[1].Address, Is.EqualTo(0x108aUL));
        Assert.That(chain[1].IsCleanup, Is.True); Assert.That(chain[1].TypeInfo, Is.Null);
    }

    [Test] public void ZeroTypeEntryIsCatchAllNotCleanupOrMissingMetadata()
    {
        var frame = Parse(CatchImage(5)).Frames.Single();
        Assert.That(frame.ActionDataIssue, Is.Null);
        var action = frame.ActionChains[5].Single();
        Assert.That(action.TypeFilter, Is.EqualTo(2));
        Assert.That(action.TypeInfo, Is.EqualTo(0UL)); Assert.That(action.IsCatchAll, Is.True);
        Assert.That(action.IsCleanup, Is.False);
    }

    [Test] public void EncodedRttiPointerResolvesThroughItsIndirectStorage()
    {
        var image = CatchImage(); image[129] = 0x9b; // indirect pcrel sdata4
        BitConverter.GetBytes(0x20c0 - 0x109c).CopyTo(image, 156);
        BitConverter.GetBytes(0x20d0UL).CopyTo(image, 448);
        var frame = Parse(image).Frames.Single();
        Assert.That(frame.ActionDataIssue, Is.Null);
        Assert.That(frame.ActionChains[3][0].TypeInfo, Is.EqualTo(0x20d0UL));
    }

    [TestCase(141, 0x7f)] // action 3 links to itself
    [TestCase(141, 0x3f)] // action link escapes the LSDA type base
    [TestCase(130, 12)] // indexed type entry overlaps the action records
    [TestCase(129, 1)] // variable-width entries cannot be reverse indexed
    [TestCase(140, 0x3f)] // oversized positive SLEB128 type-table index (0x7f encodes -1)
    public void InvalidActionsDoNotEraseProvenCallSiteOrFdeRanges(int offset, byte value)
    {
        var image = CatchImage(); image[offset] = value;
        var frame = Parse(image).Frames.Single();
        Assert.That(frame.End, Is.EqualTo(0x20b4UL));
        Assert.That(frame.ExceptionDataIssue, Is.Null);
        Assert.That(frame.CallSites.Single().LandingPad, Is.EqualTo(0x20a0UL));
        Assert.That(frame.ActionDataIssue, Is.Not.Null); Assert.That(frame.ActionChains, Is.Empty);
    }

    [Test] public void ExceptionSpecificationSelectorIsNotInventedAsManagedCatchType()
    {
        var image = CatchImage(); image[140] = 0x7f; image[141] = 0;
        var frame = Parse(image).Frames.Single();
        Assert.That(frame.ActionDataIssue, Is.Null);
        var action = frame.ActionChains[3].Single();
        Assert.That(action.TypeFilter, Is.EqualTo(-1)); Assert.That(action.TypeInfo, Is.Null);
        Assert.That(action.IsCleanup, Is.False); Assert.That(action.IsCatchAll, Is.False);
    }

    [Test] public void ExplicitLandingPadBaseAppliesToBothProtectedRangeAndLandingAddress()
    {
        var image = Image();
        byte[] lsda = [0, 8, 0x20, 0, 0, 0, 0, 0, 0, 0xff, 1, 5, 0x10, 0x20, 0xa0, 1, 0];
        lsda.CopyTo(image, 128);
        var frame = Parse(image).Frames.Single();
        Assert.That(frame.ExceptionDataIssue, Is.Null);
        Assert.That(frame.CallSites.Single().Start, Is.EqualTo(0x2018UL));
        Assert.That(frame.CallSites.Single().End, Is.EqualTo(0x2038UL));
        Assert.That(frame.CallSites.Single().LandingPad, Is.EqualTo(0x20a8UL));
    }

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
