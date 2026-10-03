using System;
using System.Linq;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Isil;

public class Arm64ManagedCloneTests
{
    private const ulong Metadata = 0x400080, Got = 0x500080, Initializer = 0x900000;
    private static uint Page(ulong pc, ulong address, uint reg)
    {
        var pages = unchecked((uint)(((long)(address & ~4095UL) - (long)(pc & ~4095UL)) >> 12)) & 0x1FFFFF;
        return 0x90000000U | (pages & 3) << 29 | (pages >> 2) << 5 | reg;
    }
    private static uint Branch(ulong from, ulong to) => 0x94000000U | (unchecked((uint)((long)to - (long)from)) >> 2 & 0x03FFFFFFU);
    private static uint[] Body(ulong at, ulong guard, bool got = false) => [
        0xA9BF4FFEU, // save x30,x19
        Page(at+4, guard, 19),
        0x39400000U | (uint)(guard & 4095) << 10 | 19U << 5 | 8,
        0x370000C8U, // tbnz w8,#0, at+36
        Page(at+16, got ? Got : Metadata, 0),
        got ? 0xF9404000U : 0x91020000U, // ldr x0,[x0,#128] or add x0,x0,#128
        Branch(at+24,Initializer), 0x52800028U,
        0x39000000U | (uint)(guard & 4095) << 10 | 19U << 5 | 8,
        0xF9400033U, // ldr x19,[x1]: guard address overwritten
        0xB4000073U, // cbz x19, at+52
        0xF9400660U, // ldr x0,[x19,#8]
        0x14000003U, // b at+60
        0xD2800000U, 0xD503201FU,
        0xA8C14FFEU, 0xD65F03C0U
    ];
    private static string[]? Normalize(uint[] words, ulong at, bool knownInit = true, bool readOnly = true, bool knownMetadata = true)
    {
        var bytes = words.SelectMany(BitConverter.GetBytes).ToArray();
        return Arm64ManagedCloneCatalog.Normalize(Disassembler.Disassemble(bytes, at).ToArray(), bytes,
            a => knownInit && a == Initializer, a => readOnly && a == Got ? Metadata : null,
            a => knownMetadata && a == Metadata);
    }

    [TestCase(false)] [TestCase(true)]
    public void RelocatedWholeBodyWithProvedMetadataGuardMatches(bool got)
    {
        var first = Normalize(Body(0x1000,0x200010),0x1000);
        var second = Normalize(Body(0xB000,0x201020,got),0xB000);
        Assert.That(first, Is.Not.Null);
        Assert.That(second, Is.EqualTo(first));
    }

    [TestCase(3,0x360000C8U)] // reversed initialization condition
    [TestCase(7,0x52800048U)] // stores two instead of one
    [TestCase(9,0xF9400273U)] // use guard as an object pointer
    [TestCase(10,0xB5000073U)] // reversed body branch
    [TestCase(11,0xF9400A60U)] // different field offset
    [TestCase(11,0xB9400A60U)] // different load width
    [TestCase(12,0x14000002U)] // different control flow
    [TestCase(14,0xF9000020U)] // additional observable store
    [TestCase(16,0xD61F0000U)] // branch instead of return
    public void NearMatchCannotBorrowManagedIdentity(int index, uint changed)
    {
        var altered = Body(0xB000,0x201020,true); altered[index] = changed;
        Assert.That(Normalize(altered,0xB000), Is.Not.EqualTo(Normalize(Body(0x1000,0x200010),0x1000)));
    }

    [TestCase(false,true,true)] [TestCase(true,false,true)] [TestCase(true,true,false)]
    public void MissingProofDoesNotNormalizeDifferentAddresses(bool init, bool readOnly, bool metadata)
    {
        Assert.That(Normalize(Body(0xB000,0x201020,true),0xB000,init,readOnly,metadata),
            Is.Not.EqualTo(Normalize(Body(0x1000,0x200010),0x1000,init,readOnly,metadata)));
    }

    [Test]
    public void DifferentExternalCallRemainsDifferent()
    {
        var altered=Body(0xB000,0x201020,true); altered[6]=Branch(0xB018,Initializer+4);
        Assert.That(Normalize(altered,0xB000), Is.Not.EqualTo(Normalize(Body(0x1000,0x200010),0x1000)));
    }

    [TestCase(14,0xAA0803E0U)] // flag escapes as a return value on only one CFG path
    [TestCase(9,0x2A1303F3U)] // W19 self-copy preserves low bits of the private address
    [TestCase(14,0xF9000028U)] // flag escapes into memory
    [TestCase(12,0x17FFFFF9U)] // branch into second metadata address instruction
    [TestCase(12,0x17FFFFF7U)] // branch into the private guard
    public void SameUnsafeUseInBothBodiesPreventsPrivateFlagNormalization(int index, uint word)
    {
        var first=Body(0x1000,0x200010); first[index]=word;
        var second=Body(0xB000,0x201020,true); second[index]=word;
        Assert.That(Normalize(second,0xB000), Is.Not.EqualTo(Normalize(first,0x1000)));
    }

    [Test]
    public void PcRelativeLiteralLoadRequiresIndependentDataProof()
    {
        var body=Body(0x1000,0x200010); body[14]=0x58000080U;
        Assert.That(Normalize(body,0x1000), Is.Null);
    }
}
