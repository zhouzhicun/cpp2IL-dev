using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class Arm64DefaultCatchTests
{
    // Complete FDE/LSDA fixture checked against IDA and binary bytes. Addresses
    // describe the fixture; production recognition has no address/name lookup.
    private static byte[] Body() => Convert.FromHexString("FE57BEA9F44F01A9545201F0F53901B0F30300AA88866039B5C241F9C8000037E03901B000C041F9E7E3EB972800805288862039A00240F908E040B9480000353EE4EB97E00313AA2400009446000094F44F41A9FE57C2A8C0035FD60200001401000014F30300AA3F04007101030054E00313AA5A879094F30300AAA0390190006C43F9D5E3EB97680240F9010140F971E5EB978000003655879094E0031FAAECFFFF170001805255879094680240F9080000F94121019021E00B91E2031FAA53879094F30300AA49879094E00313AA6F10F09726B3E097");
    private static ElfUnwindIndex.Frame Frame() => new(0, 0x24FCF54, 0x24FD02C, 0,
        [new(0x24FCF54,0x24FCF94,0,0),new(0x24FCF94,0x24FCF98,0x24FCFB0,3),
         new(0x24FCF98,0x24FCFA0,0x24FCFB8,3),new(0x24FCFA0,0x24FCFA4,0x24FCFB4,3),
         new(0x24FCFA4,0x24FCFD0,0,0),new(0x24FCFD0,0x24FCFE8,0x24FD018,0),
         new(0x24FCFE8,0x24FD008,0,0),new(0x24FD008,0x24FD018,0x24FD018,0),
         new(0x24FD01C,0x24FD020,0x24FD028,5),new(0x24FD020,0x24FD02C,0,0)], null)
    { ActionChains = new Dictionary<ulong,IReadOnlyList<ElfUnwindIndex.ExceptionAction>>
        { [3]=[new(0,1,0,0x49252F8),new(0,0,0,null)], [5]=[new(0,2,0,0)] } };
    private static TypedCatchProof? Prove(byte[]? bytes = null, ElfUnwindIndex.Frame? frame = null,
        CatchReturnKind kind = CatchReturnKind.Reference)
    {
        bytes ??= Body(); var data = bytes;
        var app = TestGameLoader.LoadSimple2019Game();
        var exception = app.Assemblies.Select(a=>a.GetTypeByFullName("System.Exception")).First(t=>t!=null)!;
        return Arm64TypedCatch.Describe(Disassembler.Disassemble(bytes, 0x24FCF54, new(true,true,false)).ToList(), frame ?? Frame(),
            at=>at switch {0x491ED30=>"__cxa_begin_catch",0x491ED40=>"__cxa_end_catch",0x491ED50=>"__cxa_allocate_exception",0x491ED60=>"__cxa_throw",_=>null},
            at=>at==0x4C306D8 ? exception : null, at=>at==0x1FF65A8, at=>at==0x1FF5F2C, _=>false,
            at=>at==0x49252F8, at=>at==0x1D29CC0, at=>at==0x21011E0,
            true, TestContext.Out.WriteLine, at=>BitConverter.ToUInt32(data, (int)(at-0x24FCF54)), kind);
    }
    [Test] public void MergesEquivalentLandingStubsAndPreservesAllProtectedCalls()
    {
        var proof=Prove(); Assert.That(proof,Is.Not.Null);
        Assert.That(proof!.ReturnKind,Is.EqualTo(CatchReturnKind.Reference));
        Assert.That(proof.ProtectedStart,Is.EqualTo(0x24FCF94UL));Assert.That(proof.ProtectedEnd,Is.EqualTo(0x24FCFA4UL));
        Assert.That(proof.TryAddresses,Is.EquivalentTo(new ulong[]{0x24FCF94,0x24FCF98,0x24FCF9C,0x24FCFA0}));
    }
    [TestCase(0x24FCFF0,0xAA1303E0U)] // exception object, not null
    [TestCase(0x24FCFF0,0x2A1303E0U)] // truncated exception pointer is not a default value
    [TestCase(0x24FCFEC,0xD503201FU)] // missing end_catch
    [TestCase(0x24FCFA4,0xA9414FE0U)] // overwrite return register while restoring
    [TestCase(0x24FCF64,0x910003E8U)] // frame address escapes through MOV alias
    [TestCase(0x24FCF64,0xF90003F3U)] // saved LR overwritten
    [TestCase(0x24FCFB0,0x14000000U)] // landing stub loop
    [TestCase(0x24FCF98,0xF9400260U)] // observable memory access in call setup
    public void RejectsIncorrectResultEffectsOrFrame(int at,uint word)
    { var bytes=Body();BitConverter.GetBytes(word).CopyTo(bytes,at-0x24FCF54);Assert.That(Prove(bytes),Is.Null); }
    [TestCase(0x24FCF90,0x350000E8U)] // CBNZ W8 to RET, bypassing both restore instructions
    [TestCase(0x24FCF80,0xD65F03C0U)] // early RET before any ABI restoration
    public void RejectsNormalExitThatBypassesFrameRestoration(int at,uint word)
    { var bytes=Body();BitConverter.GetBytes(word).CopyTo(bytes,at-0x24FCF54);Assert.That(Prove(bytes),Is.Null); }
    [TestCase((int)CatchReturnKind.Int32,0x2A1F03E0U)]
    [TestCase((int)CatchReturnKind.Int64,0xAA1F03E0U)]
    [TestCase((int)CatchReturnKind.Float32,0x1E2703E0U)]
    [TestCase((int)CatchReturnKind.Float64,0x9E6703E0U)]
    public void ChecksTheAbiLaneForTypedZero(int kind,uint word)
    { var bytes=Body();BitConverter.GetBytes(word).CopyTo(bytes,0x24FCFF0-0x24FCF54);Assert.That(Prove(bytes,kind:(CatchReturnKind)kind),Is.Not.Null); }
    [Test] public void NarrowZeroWriteAlsoClearsHighHalfOfReferenceReturn()
    { var bytes=Body();BitConverter.GetBytes(0x2A1F03E0U).CopyTo(bytes,0x24FCFF0-0x24FCF54);Assert.That(Prove(bytes),Is.Not.Null); }
    [Test] public void AllowsIndependentCompareAndCaptureInEitherOrder()
    {
        var bytes=Body();Array.Copy(Body(),0x24FCFBC-0x24FCF54,bytes,0x24FCFB8-0x24FCF54,4);
        Array.Copy(Body(),0x24FCFB8-0x24FCF54,bytes,0x24FCFBC-0x24FCF54,4);Assert.That(Prove(bytes),Is.Not.Null);
    }
    [Test] public void RejectsUncoveredGapAndDifferentCatchAction()
    {
        var frame=Frame();var sites=frame.CallSites.ToArray();sites[2]=sites[2] with {Start=0x24FCF9C};
        Assert.That(Prove(frame:frame with {CallSites=sites}),Is.Null);
        sites=frame.CallSites.ToArray();sites[2]=sites[2] with {Action=5};
        Assert.That(Prove(frame:frame with {CallSites=sites}),Is.Null);
    }
}
