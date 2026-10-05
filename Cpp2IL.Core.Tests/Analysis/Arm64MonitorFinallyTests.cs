using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class Arm64MonitorFinallyTests
{
    private static ulong At(int i) => 0x1000UL + (ulong)i * 4;
    private static uint Branch(int from, int to) => 0x14000000U | ((uint)(to - from) & 0x3ffffff);
    private static uint Bl(int index, uint target) => 0x94000000U | ((target - (uint)At(index)) >> 2 & 0x3ffffff);
    private static uint[] Body() =>
    [
        0xd10143ff, 0xa90357fe, 0xa9044ff4, 0x910093e9, 0x390093ff, 0xa900a7ff,
        0x9100a3e8, 0xf9000fe8, 0xf90017e0, 0x910093e1, 0xaa1f03e2,
        Bl(11,0x2000), Bl(12,0x2100), 0xaa1f03f3, 0x910093e8,
        0x39400108, 0x7100051f, 0x540000a1, 0xf9400fe8, 0xaa1f03e1,
        0xf9400100, Bl(21,0x3000), 0xb50000b3, 0xa9444ff4, 0xa94357fe,
        0x910143ff, 0xd65f03c0, 0xaa1303e0, Bl(28,0x4000),
        0xaa0003f3, 0x7100043f, 0x54000121, 0xaa1303e0, Bl(33,0x5000),
        0xf9400013, 0xf90007f3, Bl(36,0x6000), 0xf9400be8, Branch(38,15),
        0xaa0003f3, 0x910023e0, Bl(41,0x7000), 0xaa1303e0, Bl(43,0x8000), Bl(44,0x9000)
    ];
    private static ElfUnwindIndex.Frame Frame() => new(0,At(0),At(45),0xa000,
        [new(At(9),At(13),At(29),3), new(At(36),At(37),At(39),0), new(At(40),At(42),At(44),5)],null)
    {
        ActionChains = new Dictionary<ulong,IReadOnlyList<ElfUnwindIndex.ExceptionAction>>
        { [3] = [new(0,1,0,0xb000),new(0,0,0,null)], [5] = [new(0,2,0,0)] }
    };
    private static MonitorFinallyProof? Prove(uint[] words, ElfUnwindIndex.Frame? frame = null, bool rethrow = true)
        => Arm64MonitorFinally.Describe(Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),At(0),new(true,true,false)).ToList(),
            frame ?? Frame(), at => at switch { 0x5000 => "__cxa_begin_catch", 0x6000 => "__cxa_end_catch", _ => null },
            (at, enter) => at == (enter ? 0x2000UL : 0x3000UL), (at,type) => rethrow && at == 0x4000 && type == 0xb000);

    [Test] public void MatchesManagedLockCleanupAndNativeExceptionIdentity()
    {
        var proof = Prove(Body()); Assert.That(proof, Is.Not.Null);
        Assert.That(proof!.Enter, Is.EqualTo(At(11)));
        Assert.That(proof.Cleanup, Is.EqualTo(At(15)));
        Assert.That(proof.Exit, Is.EqualTo(At(21)));
        Assert.That(proof.Continuation, Is.EqualTo(At(26)));
    }

    [Test] public void NormalReturnMayPrecedeColdThrowBlocksAndManagedRethrow()
    {
        var original = Body(); var words = new List<uint>();
        for (var n = 0; n < original.Length; n++)
        {
            if (n == 27) { words.Add(Bl(27,0xa000)); words.Add(Bl(28,0xa000)); }
            var word = original[n];
            if (n >= 27 && (word & 0xfc000000) == 0x94000000) word -= 2;
            if (n == 22) word = 0xb50000f3;
            if (n == 38) word = Branch(40,15);
            words.Add(word);
        }
        var frame = Frame() with
        {
            End = At(47),
            CallSites = [new(At(9),At(13),At(31),3),new(At(27),At(29),At(31),3),
                new(At(38),At(39),At(41),0),new(At(42),At(44),At(46),5)]
        };
        var proof = Prove(words.ToArray(), frame);
        Assert.That(proof, Is.Not.Null);
        Assert.That(proof!.Continuation, Is.EqualTo(At(26)));
    }

    [TestCase(3,0x910083e9U)] // saved address points to another flag
    [TestCase(4,0xb94003e9U)] // W9 aliases and destroys captured X9
    [TestCase(9,0x910083e1U)] // Enter receives another flag
    [TestCase(12,0xf9000be0U)] // body overwrites the saved flag pointer
    [TestCase(15,0x39400508U)] // read adjacent byte
    [TestCase(16,0x7100091fU)] // different release condition
    [TestCase(18,0xf9400be8U)] // normal cleanup reads the flag address as object address
    [TestCase(20,0xb9400100U)] // truncated object reference
    [TestCase(27,0xaa1403e0U)] // rethrow a different object
    [TestCase(30,0x7100083fU)] // different LSDA selector
    [TestCase(34,0xb9400013U)] // truncated exception object
    [TestCase(37,0xf9400fe8U)] // exceptional cleanup reads object as flag
    public void RejectsIncompleteOrInconsistentNativeEvidence(int index, uint replacement)
    {
        var words = Body(); words[index] = replacement;
        Assert.That(Prove(words), Is.Null);
    }

    [Test] public void RejectsUnknownRethrowTruncatedBoundaryAndLsdaGaps()
    {
        Assert.That(Prove(Body(), rethrow:false), Is.Null);
        Assert.That(Prove(Body()[..^1]), Is.Null);
        Assert.That(Prove(Body(), Frame() with { ActionDataIssue = "unresolved" }), Is.Null);
        Assert.That(Prove(Body(), Frame() with { CallSites = Frame().CallSites.Take(2).ToArray() }), Is.Null);
        Assert.That(Prove(Body(), Frame() with { CallSites = [new(At(9),At(12),At(29),3), ..Frame().CallSites.Skip(1)] }), Is.Null,
            "A protected Enter does not prove that subsequent calls are protected.");
    }
}
