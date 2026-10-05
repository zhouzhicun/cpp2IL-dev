using System;
using System.Collections.Generic;
using System.Linq;
using System.IO;
using System.Text.Json;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Tests.Analysis;

public class Arm64FieldFinallyTests
{
    [TestCase(false)] [TestCase(true)]
    public void MultiCallRegionFixtureRequiresEveryExceptionalReset(bool corruptForeignStore)
    {
        using var fixture = JsonDocument.Parse(File.ReadAllText(Path.Combine(TestContext.CurrentContext.TestDirectory, "Fixtures", "field-region-finally.json")));
        var frame = JsonSerializer.Deserialize<ElfUnwindIndex.Frame>(fixture.RootElement.GetProperty("frame").GetRawText())!;
        var bytes = Convert.FromHexString(fixture.RootElement.GetProperty("rawHex").GetString()!);
        if (corruptForeignStore) BitConverter.GetBytes(0xd503201fU).CopyTo(bytes, (int)(0xF64994-frame.Start));
        var code = Disassembler.Disassemble(bytes, frame.Start, new(true,true,false)).ToList();
        var primary = frame.CallSites.Where(s => s.LandingPad != 0 && s.End <= 0xF64924).ToArray();
        var uses = primary.SelectMany(s => code.Where(i => i.Address >= s.Start && i.Address < s.End).Select(i => i.Address)).ToArray();
        Assert.That(Arm64TransparentFinally.ArgumentCapture(code, uses, Arm64Register.X0, Arm64Register.X19), Is.True);
        var proof = Arm64TransparentFinally.Describe(code, frame,
            a => a switch { 0x21B97B0 => "__cxa_begin_catch", 0x21B97C0 => "__cxa_end_catch", _ => null },
            (a,t) => a == 0xE18A44 && t == 35388104, a => a == 0xCCE064,
            _ => false, _ => null, _ => false, a => BitConverter.ToUInt32(bytes, (int)(a-frame.Start)),
            resume:a => a == 0xEFCC08, initialThis:r => r==Arm64Register.X19,
            field:(offset,width) => offset==0xF8 && width==1);
        Assert.That(proof != null, Is.EqualTo(!corruptForeignStore));
    }

    private static TransparentFinallyProof? ProveWhole(uint[] words, bool receiver = true, bool field = true, bool resume = true)
        => Arm64TransparentFinally.Describe(Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),0x1000,new(true,true,false)).ToList(),
            Frame(), a => a switch { 0x3000 => "__cxa_begin_catch", 0x4000 => "__cxa_end_catch", _ => null },
            (a,t) => a == 0x5000 && t == 0x9000, a => a == 0x7000, _ => false, _ => null, _ => false,
            a => words[(a-0x1000)/4], resume:a => resume && a==0x6000,
            initialThis:r => receiver && r==Arm64Register.X19, field:(offset,width) => field && offset==0x28 && width==1);

    [Test] public void CompleteFieldProofRequiresManagedForeignAndSecondaryCleanup()
    {
        var proof=ProveWhole(Body(true));
        Assert.That(proof?.FieldClear, Is.EqualTo(new NativeFieldClear(0x28,1)));
        Assert.That(ProveWhole(Body(true),receiver:false),Is.Null);
        Assert.That(ProveWhole(Body(true),field:false),Is.Null);
        Assert.That(ProveWhole(Body(true),resume:false),Is.Null);
    }

    [TestCase(14,0xd503201fU)] // managed path skips reset
    [TestCase(18,0xd503201fU)] // foreign path skips reset
    [TestCase(20,0xd503201fU)] // secondary cleanup skips reset
    [TestCase(18,0x3900a67fU)] // another field
    [TestCase(18,0xb9002a7fU)] // another store width
    [TestCase(18,0x3900a27eU)] // nonzero register instead of ZR
    [TestCase(16,0xaa1303e0U)] // wrong exception object
    [TestCase(10,0x540000c1U)] // foreign entry goes straight to rethrow
    public void WholeFieldProofRejectsMismatchedOrMissingEffects(int index,uint word)
    {
        var words=Body(true);words[index]=word;
        Assert.That(ProveWhole(words),Is.Null);
    }

    private static uint Bl(int index, uint address) => 0x94000000U | ((address - (0x1000U + (uint)index * 4)) >> 2 & 0x3ffffff);
    private static uint ZeroBranch(int from, int to, bool nonzero = false)
        => (nonzero ? 0xb5000000U : 0xb4000000U) | ((uint)(to - from) & 0x7ffff) << 5 | 20U;
    private static uint[] Body(bool small = false)
    {
        var store = small ? 0x3900a27fU : 0xf900167fU;
        return [0xa9be4ffe, 0xf9000bf4, 0xaa0003f3, 0xaa1f03e1, Bl(4,0x2000), store,
            0xf9400bf4, 0xa8c24ffe, 0xd65f03c0,
            0x7100043f, 0x54000101, Bl(11,0x3000), 0xf9400014, Bl(13,0x4000), store,
            ZeroBranch(15,6), 0xaa1403e0, Bl(17,0x5000), store, 0x14000003, store,
            ZeroBranch(21,23,true), Bl(22,0x6000), 0xaa1403e0, Bl(24,0x5000), Bl(25,0x7000)];
    }
    private static ElfUnwindIndex.Frame Frame() => new(0,0x1000,0x1068,0x8000,
        [new(0x100c,0x1014,0x1024,3),new(0x1034,0x1038,0x1050,0),new(0x105c,0x1064,0x1064,5)], null)
    {
        ActionChains = new Dictionary<ulong,IReadOnlyList<ElfUnwindIndex.ExceptionAction>>
        { [3] = [new(0,1,0,0x9000),new(0,0,0,null)], [5] = [new(0,2,0,0)] }
    };
    private static FieldFinallyProof? Prove(uint[] words, ElfUnwindIndex.Frame? frame = null, bool allowRethrow = true, bool allowTerminate = true)
        => Arm64FieldFinally.Describe(Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),0x1000,new(true,true,false)).ToList(),
            frame ?? Frame(), a => a switch { 0x3000 => "__cxa_begin_catch", 0x4000 => "__cxa_end_catch", _ => null },
            (a,t) => allowRethrow && a == 0x5000 && t == 0x9000, a => allowTerminate && a == 0x7000);

    [TestCase(false,8)] [TestCase(true,1)]
    public void MatchesFieldIdentityWidthAndAllCleanupCopies(bool small, int bytes)
    {
        var proof = Prove(Body(small)); Assert.That(proof, Is.Not.Null);
        Assert.That(proof!.Bytes, Is.EqualTo(bytes)); Assert.That(proof.Offset, Is.EqualTo(0x28));
        Assert.That(proof.Call, Is.EqualTo(0x1010UL)); Assert.That(proof.NormalStore, Is.EqualTo(0x1014UL));
    }

    [TestCase(1,0xaa0103e0U)] // argument zero overwritten before owner capture
    [TestCase(1,0xb4000040U)] // alternate entry bypasses owner capture
    [TestCase(2,0xaa0103f3U)] // captured another argument
    [TestCase(5,0xb9002a7fU)] // normal store truncates the pointer field
    [TestCase(9,0x7100083fU)] // another type selector
    [TestCase(12,0xb9400014U)] // truncated exception object
    [TestCase(14,0xf900127fU)] // different cleanup field
    [TestCase(16,0xaa1303e0U)] // rethrows receiver, not original exception
    [TestCase(18,0xf900127fU)] // foreign path clears a different field
    [TestCase(20,0xf900127fU)] // secondary path clears a different field
    public void RejectsIncompleteReceiverFieldOrExceptionEvidence(int index, uint value)
    {
        var words = Body(); words[index] = value; Assert.That(Prove(words), Is.Null);
    }

    [Test] public void RejectsIncompleteLsdaAndUnknownRethrow()
    {
        Assert.That(Prove(Body(), allowRethrow:false), Is.Null);
        Assert.That(Prove(Body(), allowTerminate:false), Is.Null);
        Assert.That(Prove(Body(), Frame() with { ActionDataIssue = "bad action" }), Is.Null);
        Assert.That(Prove(Body(), Frame() with { CallSites = Frame().CallSites.Take(2).ToArray() }), Is.Null);
        Assert.That(Prove(Body()[..25]), Is.Null);
        Assert.That(Prove([..Body(),0xd65f03c0]), Is.Null);
    }
}
