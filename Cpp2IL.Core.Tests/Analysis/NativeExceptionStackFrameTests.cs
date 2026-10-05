using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeExceptionStackFrameTests
{
    private static ulong At(int n)=>0x1000UL+(ulong)n*4;
    private static uint Bl(int n,uint target)=>0x94000000U|((target-(uint)At(n))>>2&0x3ffffff);
    private static uint[] Body()=>[0xd10083ff,0xf9000bf3,0x910023e8,Bl(3,0x2000),0x910083ff,0xd65f03c0,
        0xf90003e0,0xf94003e0,Bl(8,0x3000)];
    private static NativeExceptionStackFrame? Prove(uint[] words,bool bounded=true,long extent=8,
        Func<ulong,NativeExceptionStackFrame.Pointer[],bool,NativeExceptionStackFrame.Pointer[]?>? effects=null)
    {
        var bytes=words.SelectMany(BitConverter.GetBytes).ToArray();
        var code=Disassembler.Disassemble(bytes,At(0),new(true,true,false)).ToList();
        var handler=words.Length-3;var resume=words.Length-1;
        var region=new ElfUnwindIndex.CallSite(At(3),At(4),At(handler),0);
        var frame=new ElfUnwindIndex.Frame(0,At(0),At(words.Length),0,[region],null);
        var graph=NativeExceptionRegionGraph.Describe(frame,null,code,new Dictionary<ulong,NativeExceptionCall>
        {
            [At(3)]=new(At(3),0x2000,false,null,NativeExceptionRoute.LandingPad,region),
            [At(resume)]=new(At(resume),0x3000,false,NativeExceptionOperation.ResumeUnwind,NativeExceptionRoute.Caller,null)
        });
        return NativeExceptionStackFrame.Describe(code,graph,a=>words[(a-At(0))/4],
            at=>at==At(3)?new Dictionary<Arm64Register,long>{{code[2].Op0Reg,extent}}
                :at==At(resume)?new Dictionary<Arm64Register,long>():null,
            (_,_,_)=>bounded,returnsVoid:true,callEffects:effects);
    }

    [Test] public void ProvesPrivateCellOutsideIndependentlyBoundedNativeBuffer()
    {
        var proof=Prove(Body());Assert.That(proof,Is.Not.Null);
        Assert.That(proof!.Cell(At(6)),Is.EqualTo(-32));Assert.That(proof.Cell(At(7)),Is.EqualTo(-32));
        Assert.That(proof.Cell(At(1)),Is.Null,"normal saved registers are not handler cells");
    }
    [TestCase(false,8)] [TestCase(true,0)]
    public void MetadataExtentAloneCannotAuthorizeAnEscapedBuffer(bool bounded,long size)
        =>Assert.That(Prove(Body(),bounded,size),Is.Null);
    [Test] public void NormalFrameAccessPreventsCellRetirement()
    {
        var words=Body();words[1]=0xf90003f3;
        Assert.That(Prove(words)!.Cell(At(6)),Is.Null);
    }
    [Test] public void AddressedCellOverlappingACalleeBufferIsNotPrivate()
    {
        var words=Body();words[2]=0x910003e8;
        Assert.That(Prove(words)!.Cell(At(6)),Is.Null);
    }
    [Test] public void NarrowSpillDoesNotPreserveAnExceptionPointer()
    {
        var words=Body();words[6]=0xb90003e0;
        Assert.That(Prove(words)!.Cell(At(6)),Is.Null);
        Assert.That(Prove(words)!.Cell(At(7)),Is.Null);
    }
    [Test] public void SavedFramePointerEscapesAreRejected()
    {
        var words=Body();words[1]=0x910003e9;words[2]=0xf90007e9;
        Assert.That(Prove(words),Is.Null);
    }
    [Test] public void WRegisterAddressTruncationCannotHideAnEscape()
    {
        var words=Body();words[2]=0x110023e8;
        Assert.That(Prove(words),Is.Null);
    }

    private static uint[] WithNormalReads(params uint[] reads)
    {
        var words=Body().Take(4).Concat(reads).Concat(Body().Skip(4)).ToArray();
        words[^1]=Bl(words.Length-1,0x3000);return words;
    }

    private static NativeExceptionStackFrame.Pointer[] ExitCopy(NativeExceptionStackFrame.Pointer[] input,int destination,bool uncertain=false)
    {
        var result=(NativeExceptionStackFrame.Pointer[])input.Clone();
        for(var r=0;r<19;r++)result[r]=default;
        result[destination]=uncertain?new(2):input[8];result[30]=default;return result;
    }

    [TestCase(0,0xf81f801fU)]
    [TestCase(9,0xf81f813fU)]
    public void PreservedOrCopiedVoidCallAddressesStillExposeNormalCellWrites(int register,uint store)
    {
        var words=WithNormalReads(store);
        var proof=Prove(words,effects:(_,input,_)=>ExitCopy(input,register));
        Assert.That(proof,Is.Not.Null);
        Assert.That(proof!.Cell(At(words.Length-3)),Is.Null,"the native void call did not kill the buffer address");
    }

    [Test]
    public void ConflictingCallExitAddressesCannotAuthorizeAPrivateCell()
        =>Assert.That(Prove(WithNormalReads(0xf940013f),effects:(_,input,_)=>ExitCopy(input,9,true)),Is.Null);

    [Test]
    public void MissingCallExitProofDoesNotEraseTheInputAddress()
        =>Assert.That(Prove(WithNormalReads(0xf940013f)),Is.Null);

    [Test]
    public void AddressWritebackIsRetainedForTheFollowingAccess()
    {
        var words=WithNormalReads(0xf8008d3f,0xf81f013f);
        var proof=Prove(words,effects:(_,input,_)=>ExitCopy(input,9));
        Assert.That(proof,Is.Not.Null);
        Assert.That(proof!.Cell(At(words.Length-3)),Is.Null);
    }

    [Test]
    public void ExceptionEdgeDoesNotBorrowSuccessfulCalleeRegisterOutputs()
    {
        var words=Body();words[6]=0xf9400120;
        Assert.That(Prove(words,effects:(_,input,_)=>ExitCopy(input,0)),Is.Null);
    }
    private static NativeExceptionStackFrame.Pointer[][]? SpillFlow(params uint[] words)
    {
        var code=Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),At(0),new(true,true,false)).ToList();
        var frame=new ElfUnwindIndex.Frame(0,At(0),At(words.Length),0,[],null);
        var graph=NativeExceptionRegionGraph.Describe(frame,null,code,new Dictionary<ulong,NativeExceptionCall>());
        return NativeExceptionStackFrame.CalleeOrigins(code,graph,a=>words[(a-At(0))/4],Arm64Register.X0);
    }

    [Test]
    public void CalleePrivateSpillPreservesCallerBufferOrigin()
    {
        var states=SpillFlow(0xd10083ff,0xf90007e0,0xaa1f03e0,0xf94007e0,0x91002000,0x910083ff,0xd65f03c0);
        Assert.That(states,Is.Not.Null);
        Assert.That(states![^1][0],Is.EqualTo(new NativeExceptionStackFrame.Pointer(1,8)));
    }

    [Test]
    public void PartialOverwriteDoesNotTurnPointerIntoUnrelatedData()
    {
        var states=SpillFlow(0xd10083ff,0xf90007e0,0xb9000fff,0xf94007e0,0x910083ff,0xd65f03c0);
        Assert.That(states,Is.Not.Null);Assert.That(states![^1][0].Kind,Is.EqualTo(2));
    }

    [Test]
    public void BranchMissingSpillRetainsUncertainOrigin()
    {
        var states=SpillFlow(0xd10083ff,0xb4000041,0xf90007e0,0xf94007e0,0x910083ff,0xd65f03c0);
        Assert.That(states,Is.Not.Null);Assert.That(states![^1][0].Kind,Is.EqualTo(2));
    }

    [Test]
    public void FullOverwriteKillsPreviousPointerOrigin()
    {
        var states=SpillFlow(0xd10083ff,0xf90007e0,0xf90007ff,0xf94007e0,0x910083ff,0xd65f03c0);
        Assert.That(states,Is.Not.Null);Assert.That(states![^1][0].Kind,Is.Zero);
    }

    [Test]
    public void ReallocatedFrameCannotReuseOldSpillCertificate()
    {
        var states=SpillFlow(0xd10083ff,0xf90007e0,0x910083ff,0xd10083ff,0xf94007e0,0x910083ff,0xd65f03c0);
        Assert.That(states,Is.Not.Null);Assert.That(states![^1][0].Kind,Is.EqualTo(2));
    }

    [TestCase(0x910023e1U)] // expose private slot address
    [TestCase(0xf90017e0U)] // spill outside allocated frame
    public void CalleeSpillRejectsEscapeOrOutOfFrameAccess(uint instruction)
        =>Assert.That(SpillFlow(0xd10083ff,0xf90007e0,instruction,0x910083ff,0xd65f03c0),Is.Null);

    [TestCase(0x9b292b0cU)] // SMADDL X12,W24,W9,X10
    [TestCase(0x93407f08U)] // SXTW X8,W24
    public void ScalarIndexArithmeticDoesNotInvalidateIndependentBuffer(uint instruction)
    {
        var states=SpillFlow(instruction,0xd65f03c0);
        Assert.That(states,Is.Not.Null);Assert.That(states![^1][0].Kind,Is.EqualTo(1));
    }

    [TestCase(0x9b29030cU)] // SMADDL consumes tracked pointer X0
    [TestCase(0x93407c08U)] // SXTW consumes low half of tracked X0
    public void ScalarIndexArithmeticCannotErasePointerInputs(uint instruction)
        =>Assert.That(SpillFlow(instruction,0xd65f03c0),Is.Null);

    [Test]
    public void NumericDestinationOverwritesPreviousBufferOrigin()
    {
        var states=SpillFlow(0x9b292b00,0xd65f03c0);
        Assert.That(states,Is.Not.Null);Assert.That(states![^1][0].Kind,Is.Zero);
    }

    [Test]
    public void PairedPostIndexReloadUsesSlotsBeforeDeallocation()
    {
        var states=SpillFlow(0xd10083ff,0xa90007e0,0xa8c20fe2,0xd65f03c0);
        Assert.That(states,Is.Not.Null);
        Assert.That(states![^1][2].Kind,Is.EqualTo(1));Assert.That(states[^1][3].Kind,Is.Zero);
    }

    [Test]
    public void VectorReloadCannotHideAnEscapedPointer()
        =>Assert.That(SpillFlow(0xd10083ff,0xf90007e0,0xfd4007e0,0x910083ff,0xd65f03c0),Is.Null);

}
