using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeExceptionEntryStateTests
{
    private static ulong At(int n)=>0x1000UL+(ulong)n*4;
    private static (List<Arm64Instruction> Code,NativeExceptionRegionGraph Graph) Body(uint[] words,
        IReadOnlyDictionary<ulong,NativeExceptionCall>? calls=null)
    {
        var code=Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),At(0),new(true,true,false)).ToList();
        return (code,NativeExceptionRegionGraph.Describe(new(0,At(0),At(words.Length),0,[],null),null,code,
            calls ?? new Dictionary<ulong,NativeExceptionCall>()));
    }
    private static NativeExceptionEntryState? Solve(uint[] words)
    {
        var (code,graph)=Body(words);
        return NativeExceptionEntryState.Describe(code,graph,_=>0xa000);
    }

    [Test] public void FullWidthCopiesPreserveReadOnlyPointerAndArgumentIdentity()
    {
        var state=Solve([0x90000057,0xf94002f7,0xaa1703f6,0xaa0003f3,0xaa1303f4,0xd65f03c0]);
        Assert.That(state,Is.Not.Null);
        Assert.That(state!.Constant([At(5)],Arm64Register.X22),Is.EqualTo(0xa000UL));
        Assert.That(state.Argument([At(5)],Arm64Register.X0,Arm64Register.X20),Is.True);
        Assert.That(state.Argument([At(5)],Arm64Register.X1,Arm64Register.X20),Is.False);
    }

    [TestCase(0x2a1703f6U)] // MOV W22,W23
    [TestCase(0xf2800036U)] // MOVK X22,#1
    [TestCase(0xa9405bf4U)] // LDP X20,X22,[SP]
    [TestCase(0xf84086c0U)] // LDR X0,[X22],#8
    public void PartialAndImplicitWritesInvalidateTheCapturedValue(uint overwrite)
    {
        var state=Solve([0x90000057,0xf94002f7,0xaa1703f6,overwrite,0xd65f03c0]);
        Assert.That(state,Is.Not.Null);
        Assert.That(state!.Constant([At(4)],Arm64Register.X22),Is.Null);
    }

    [Test] public void CallClobberDoesNotEraseCalleeSavedFactsOrPreserveVolatileOnes()
    {
        var state=Solve([0x90000057,0xf94002f7,0xaa1703e0,0xaa0003f5,0x94000400,0xaa0003f6,0xd65f03c0]);
        Assert.That(state,Is.Not.Null);
        Assert.That(state!.Constant([At(6)],Arm64Register.X21),Is.EqualTo(0xa000UL));
        Assert.That(state.Constant([At(6)],Arm64Register.X22),Is.Null);
    }

    [Test] public void BackEdgeMustInvalidateAnInitiallyKnownValue()
    {
        var state=Solve([0x90000057,0xf94002f7,0xaa1703f6,0xd503201f,
            0xb4000080,0x2a0003f6,0x17fffffd,0xd503201f,0xd65f03c0]);
        Assert.That(state,Is.Not.Null);
        Assert.That(state!.Constant([At(3)],Arm64Register.X22),Is.Null);
        Assert.That(state.WorkItems,Is.LessThan(40));
    }

    [TestCase(false)] [TestCase(true)]
    public void JoinRequiresAgreementOnAllIncomingPaths(bool overwrite)
    {
        var state=Solve([0x90000057,0xf94002f7,0xaa1703f6,0xb4000040,
            overwrite?0x2a0003f6U:0xaa1703f6U,0xd65f03c0]);
        Assert.That(state,Is.Not.Null);
        Assert.That(state!.Constant([At(5)],Arm64Register.X22),overwrite?Is.Null:Is.EqualTo(0xa000UL));
    }

    [Test] public void NeverTreatUnreachableCaptureOrUnknownMemoryAsKnown()
    {
        var (code,graph)=Body([0x90000057,0xf94002f7,0x14000002,0xd503201f,0xd65f03c0]);
        var state=NativeExceptionEntryState.Describe(code,graph,_=>0xa000)!;
        Assert.That(state.Constant([At(3)],Arm64Register.X23),Is.Null);
        Assert.That(NativeExceptionEntryState.Describe(code,graph,_=>null)!.Constant([At(4)],Arm64Register.X23),Is.Null);
        Assert.That(NativeExceptionEntryState.Describe(code,graph,_=>0xa000,0),Is.Null);
    }

    [TestCase(0xd61f0100U)] // unresolved BR X8
    [TestCase(0xd53bd053U)] // unmodelled MRS X19,TPIDR_EL0
    public void IncompleteGraphOrUnmodelledEffectFailsClosed(uint instruction)
        => Assert.That(Solve([instruction,0xd65f03c0]),Is.Null);

    [TestCase(0x910022f6U,0x9008UL)] // ADD X22,X23,#8
    [TestCase(0x914006f6U,0xa000UL)] // ADD X22,X23,#1,LSL #12
    public void PageAddressArithmeticMustNeverReadADifferentImmutableSlot(uint add,ulong expectedSlot)
    {
        var (code,graph)=Body([0x90000057,add,0xf94002d6,0xd65f03c0]);
        var state=NativeExceptionEntryState.Describe(code,graph,at=>at==expectedSlot?0xb000UL:0xc000UL);
        Assert.That(state,Is.Not.Null);
        var value=state!.Constant([At(3)],Arm64Register.X22);
        if(add==0x910022f6U) Assert.That(value,Is.EqualTo(0xb000UL));
        else Assert.That(value,Is.Null.Or.EqualTo(0xb000UL),"an unsupported shift must not become an unshifted address");
    }
}
