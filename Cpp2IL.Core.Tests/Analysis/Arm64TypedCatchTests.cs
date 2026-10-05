using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Tests.Analysis;

public class Arm64TypedCatchTests
{
    // Complete ELF FDE specimen, including cold null throw, typed test, failed-test
    // rethrow and secondary cleanup. Addresses are fixture data, never matcher keys.
    private static byte[] Body() => Convert.FromHexString("fe0f1ef8f44f01a9f30302aa210100b4202040f9280c40f9221440f9e10303aa00013fd6f44f41a9fe0742f8c0035fd686dbc7973f040071f40300aaa1060054e00314aa95b32a94f40300aa8063009000e843f9fadac797880240f9010140f97edcc79700040036940240f98fb32a94b30400b4806300b0001c45f9f0dac797680240f9e10300aa095d4279290100b40a5940f94a2100914b815ff87f0101eb00010054290500f14a41009161ffff54e00313aae2031f2a984ccb9704000014490180b90811098b00e10491030840a9e00313aae10314aaf44f41a9fe0742f860001fd60001805274b32a94880240f9080000f9815500f021203691e2031faa72b32a9451dbc797f40300aa67b32a94e00314aa7fdfcd97bb02bf97");
    private static ElfUnwindIndex.Frame Frame() => new(0, 0x22E99A8, 0x22E9AC4, 0,
        [new(0x22E99C4,0x22E99DC,0x22E99DC,3),new(0x22E99F4,0x22E9A0C,0x22E9AB0,0),
         new(0x22E9A9C,0x22E9AAC,0x22E9AB0,0),new(0x22E9AB4,0x22E9AB8,0x22E9AC0,5)],null)
    {
        ActionChains = new Dictionary<ulong,IReadOnlyList<ElfUnwindIndex.ExceptionAction>>
        { [3]=[new(0,1,0,0x2D9CD88),new(0,0,0,null)], [5]=[new(0,2,0,0)] }
    };
    private static TypedCatchProof? Prove(byte[]? bytes = null, ElfUnwindIndex.Frame? frame = null,
        bool assignable = true, bool metadata = true, bool resume = true, bool wrapper = true)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var exception = app.Assemblies.Select(a => a.GetTypeByFullName("System.Exception")).First(t => t != null)!;
        return Arm64TypedCatch.Describe(Disassembler.Disassemble(bytes ?? Body(),0x22E99A8,new(true,true,false)).ToList(),frame ?? Frame(),
            at => at switch { 0x2D96840 => "__cxa_begin_catch",0x2D96850 => "__cxa_end_catch",0x2D96860 => "__cxa_allocate_exception",0x2D96870 => "__cxa_throw",_ => null },
            at => at == 0x2F597D0 ? exception : null, at => assignable && at == 0x14E0C00,
            at => metadata && at == 0x14E05E4, at => at == 0x14E07F0,
            at => wrapper && at == 0x2D9CD88, at => at == 0x12AA5AC, at => resume && at == 0x16618B8);
    }
    [Test] public void RecoversManagedTypeAndImmutableCaptureWithColdThrow()
    {
        var proof = Prove(); Assert.That(proof, Is.Not.Null);
        Assert.That(proof!.CatchType.FullName, Is.EqualTo("System.Exception"));
        Assert.That(proof.TryStart, Is.EqualTo(0x22E99B4UL));
        Assert.That(proof.HandlerStart, Is.EqualTo(0x22E9A18UL));
        Assert.That(proof.Captures[Arm64Register.X19], Is.EqualTo(Arm64Register.X2));
        Assert.That(proof.TryAddresses, Does.Contain(0x22E99D8UL));
        Assert.That(proof.HandlerAddresses, Does.Contain(0x22E9AACUL));
    }
    [TestCase(0x22E99B0,0x2A0203F3U)] // W capture erases the object
    [TestCase(0x22E99B0,0xAA0803F3U)] // full-width capture from an unproved incoming temporary
    [TestCase(0x22E99BC,0xF9400035U)] // mutate another preserved register X21 inside the try
    [TestCase(0x22E99C4,0xAA0303F3U)] // mutate captured X19 before callback
    [TestCase(0x22E99BC,0xA9414FF4U)] // LDP second destination X19 then callback
    [TestCase(0x22E99BC,0xF8408668U)] // LDR X8,[X19],#8 writes captured base
    [TestCase(0x22E99BC,0xF84107E8U)] // LDR X8,[SP],#16 changes exceptional-entry frame
    [TestCase(0x22E99BC,0xD4000001U)] // unknown SVC effects
    [TestCase(0x22E99D4,0xD65F0260U)] // RET X19 is not ABI return
    [TestCase(0x22E99DC,0x7100083FU)] // wrong selector
    [TestCase(0x22E9A04,0xB9400101U)] // truncated class pointer
    [TestCase(0x22E9A10,0xB9400294U)] // truncated managed exception
    [TestCase(0x22E9A94,0xF9400268U)] // rethrow captured owner instead of exception
    [TestCase(0x22E9A98,0xB9000008U)] // partial wrapper store
    [TestCase(0x22E9AA4,0xAA1303E2U)] // non-null wrapper destructor
    public void RejectsIncompleteNativeContract(int address,uint word)
    {
        var bytes=Body(); BitConverter.GetBytes(word).CopyTo(bytes,address-0x22E99A8);
        Assert.That(Prove(bytes),Is.Null);
    }
    [Test] public void RejectsLsdaOverlapGapBoundaryAndMissingHelperProof()
    {
        var f=Frame();
        Assert.That(Prove(frame:f with { CallSites=[new(0x22E99C8,0x22E99CC,0,0),..f.CallSites] }),Is.Null);
        Assert.That(Prove(frame:f with { CallSites=[new(0x22E99CC,0x22E99DC,0x22E99DC,3),..f.CallSites.Skip(1)] }),Is.Null);
        Assert.That(Prove(Body()[..^4]),Is.Null);
        Assert.That(Prove(assignable:false),Is.Null); Assert.That(Prove(metadata:false),Is.Null);
        Assert.That(Prove(resume:false),Is.Null); Assert.That(Prove(wrapper:false),Is.Null);
    }
    [Test] public void RejectsRuntimeBookkeepingInsideUserHandler()
    {
        var bytes=Body(); const uint at=0x22E9A24,target=0x2D96850;
        BitConverter.GetBytes(0x94000000U | ((target-at)>>2 & 0x3ffffff)).CopyTo(bytes,(int)(at-0x22E99A8));
        Assert.That(Prove(bytes),Is.Null);
    }
}
