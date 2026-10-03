using System;
using System.Linq;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Isil;

public class Arm64JumpTableBoundsTests
{
    [Test]
    public void UnsignedGuardAndWordCopyProveAllThreeIndices()
    {
        Assert.That(Prove(Words()), Is.True);
        var words = Words(); words[1] = 0xF100083FU; words[4] = 0xAA0103E9U; // CMP X1,#2; MOV X9,X1
        Assert.That(Prove(words), Is.True);
        words = Words(); words[1] = 0x71000C3FU; words[2] = 0x54000102U; // CMP W1,#3; B.CS default
        Assert.That(Prove(words), Is.True);
    }

    [TestCase(2, 0x5400010CU)] // signed GT leaves negative indices unconstrained
    [TestCase(2, 0x54000109U)] // LS takes the in-range path away from the table
    [TestCase(2, 0x54000028U)] // HI branches into the protected region
    [TestCase(0, 0x14000004U)] // branch bypasses compare and guard
    [TestCase(4, 0xAA0103E9U)] // X copy after W comparison preserves unknown upper bits
    [TestCase(4, 0x52800109U)] // overwrites index with an unrelated constant
    [TestCase(6, 0x7100045FU)] // clobbers flags/address definition
    [TestCase(6, 0xD61F0140U)] // unresolved indirect control flow inside region
    [TestCase(7, 0x8B4A096BU)] // LSR is not the table resolver's LSL address calculation
    [TestCase(9, 0xD61F0140U)] // another indirect branch could bypass the guard
    [TestCase(5, 0x386A690AU)] // table index has no relation to checked register
    [TestCase(5, 0x7869690AU)] // halfword entry read with byte stride
    public void IncompleteEvidenceCannotAuthorizeReceiverReplacement(int index, uint replacement)
    {
        var words = Words(); words[index] = replacement;
        Assert.That(Prove(words), Is.False);
    }

    [Test]
    public void TableAndCaseBaseMustHaveLocalDominatingDefinitions()
    {
        Assert.That(Prove(Words(), table: 0x2001), Is.False);
        Assert.That(Prove(Words(), caseBase: 0x1044), Is.False);
        var words = Words(); words[0] = Adr(8,0x1000,0x2000); words[3] = 0xD503201FU;
        Assert.That(Prove(words), Is.False); // hoisted address needs a separate dominance proof
        Assert.That(Prove(Words(), count: 2), Is.False);
    }

    private static bool Prove(uint[] words, int count = 3, ulong table = 0x2000, ulong caseBase = 0x1040) =>
        Arm64JumpTableBounds.IsProven(Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),0x1000).ToList(),
            8,1,2,5,7,count,table,caseBase);

    [TestCase(0x51000421U, true)] // SUB W1,W1,#1 establishes zero upper bits before CMP
    [TestCase(0xD1000421U, false)] // SUB X1,X1,#1 does not
    [TestCase(0xB90003E1U, false)] // STR W1,[SP] reads W1, it does not define X1
    public void ALocalWordDefinitionBeforeTheGuardCanProveTheFullIndex(uint definition, bool expected)
    {
        var words = Words(); words[0] = definition; words[4] = 0xAA0103E9U;
        Assert.That(Prove(words), Is.EqualTo(expected));
    }

    [Test]
    public void IncomingEdgeAtCompareCannotBypassTheWordDefinition()
    {
        var words = Words(); words[0] = 0x51000421U; words[4] = 0xAA0103E9U;
        words[9] = 0x17FFFFF8U; // B from index 9 to index 1, bypasses SUB W1
        Assert.That(Prove(words), Is.False);
    }

    [TestCase(0xD503201FU, true)] // NOP keeps the earlier W definition
    [TestCase(0x294007E3U, true)] // LDP W3,W1,[SP] defines W1 as its second destination
    [TestCase(0xA94007E3U, false)] // LDP X3,X1,[SP] replaces the upper bits too
    [TestCase(0xD4000001U, false)] // SVC has unknown implicit register effects
    public void InterveningSecondDestinationsAndUnknownEffectsCannotHideAnOverwrite(uint intervening, bool expected)
    {
        uint[] words = [0x52800021, intervening, 0x7100083F, 0x54000108, Adr(8,0x1010,0x2000),
            0xAA0103E9,0x3869690A,Adr(11,0x101C,0x1040),0x8B0A096B,0xD61F0160,0xD503201F,0x52800000,0xD65F03C0];
        Assert.That(Arm64JumpTableBounds.IsProven(Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),0x1000).ToList(),
            9,2,3,6,8,3,0x2000,0x1040), Is.EqualTo(expected));
    }

    [TestCase(20, true)] [TestCase(11, false)]
    public void BitExtractionBetweenAddressCalculationAndBranchMustPreserveTheBranchRegister(int destination, bool expected)
    {
        var words = Words().ToList(); words.Insert(8, 0x53017000U | (uint)destination); // UBFX Wd,W0,#1,#28
        Assert.That(Arm64JumpTableBounds.IsProven(Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),0x1000).ToList(),
            9,1,2,5,7,3,0x2000,0x1040), Is.EqualTo(expected));
    }

    [TestCase(-8, true)] // backward default block, before the comparison
    [TestCase(-4, true)] // compare itself; the guarded fallthrough is still bounded
    [TestCase(0, false)] // looping at guard bypasses a fresh comparison
    [TestCase(4, false)] // enters table sequence
    [TestCase(24, false)] // jumps directly to BR
    [TestCase(28, true)] // immediately after BR
    public void DefaultTargetsMayPrecedeTheGuardButCannotEnterItsProtectedRegion(int displacement, bool expected)
    {
        var words = Words();
        words[2] = 0x54000008U | ((unchecked((uint)displacement) >> 2 & 0x7FFFF) << 5);
        Assert.That(Prove(words), Is.EqualTo(expected));
    }

    private static uint[] Words() => [
        0xD503201FU, // NOP
        0x7100083FU, // CMP W1,#2
        0x54000108U, // B.HI default (index 10)
        Adr(8,0x100C,0x2000),
        0x2A0103E9U, // MOV W9,W1, clearing the upper half before the address use
        0x3869690AU, // LDRB W10,[X8,X9]
        Adr(11,0x1018,0x1040),
        0x8B0A096BU, // ADD X11,X11,X10,LSL #2
        0xD61F0160U, // BR X11
        0xD503201FU,
        0x52800000U,
        0xD65F03C0U,
    ];

    private static uint Adr(uint register, long pc, long address)
    {
        var displacement = unchecked((uint)(address - pc));
        return 0x10000000U | ((displacement & 3) << 29) | (((displacement >> 2) & 0x7FFFF) << 5) | register;
    }
}
