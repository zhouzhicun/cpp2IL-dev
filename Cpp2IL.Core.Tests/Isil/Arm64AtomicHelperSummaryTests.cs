using System;
using System.Linq;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Isil;

public class Arm64AtomicHelperSummaryTests
{
    private static uint[] Body() => [0xA9BF4FFE, 0xC85FFC08, 0xEB02011F, 0x540000A1,
        0xC809FC01, 0x35FFFF89, 0x52800029, 0x14000003, 0xD5033F5F, 0x2A1F03E9,
        0xD5033BBF, 0x7100013F, 0x9A881053, 0x94000100, 0xAA1303E0, 0xA8C14FFE, 0xD65F03C0];
    // Exact instructions at 0xD75D50 in the Shmup Boss Android ARM64 binary.
    private static uint[] LeafBody() => [0xC85FFC08, 0xEB02011F, 0x540000A1, 0xC809FC01,
        0x35FFFF89, 0x52800029, 0x14000003, 0xD5033F5F, 0x2A1F03E9,
        0xD5033BBF, 0x7100013F, 0x9A881040, 0xD65F03C0];
    private static NativeHelperSummary? Describe(uint[] words, ulong address = 0x1000, bool knownBarrier = true) =>
        Arm64NativeHelperSummary.Describe(Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), address).ToList(),
            (_, _) => [], at => knownBarrier && at == address + 52 + 0x400 ? "thunk(il2cpp_codegen_write_barrier)" : null);

    [TestCase(0x1000UL)] [TestCase(0x900000UL)]
    public void AtomicReferenceExchangeHasThreeInputsAndReturnsTheObservedValue(ulong address)
    {
        var summary = Describe(Body(), address);
        Assert.That(summary, Is.Not.Null, () => string.Join("\n", Disassembler.Disassemble(Body().SelectMany(BitConverter.GetBytes).ToArray(), address)
            .Select(i => $"{i} op0={i.Op0Kind}/{i.Op0Reg}/{i.Op0Imm} op1={i.Op1Kind}/{i.Op1Reg}/{i.Op1Imm} op2={i.Op2Kind}/{i.Op2Reg} mem={i.MemBase}/{i.MemIndexMode}/{i.MemOffset}/{i.MemAddendReg} cond={i.FinalOpConditionCode}")));
        Assert.That(summary!.Prototype.Name, Is.EqualTo("il2cpp_codegen_atomic_compare_exchange"));
        Assert.That(summary.Prototype.Parameters, Is.EqualTo(new[] { NativeAbiType.Pointer, NativeAbiType.Pointer, NativeAbiType.Pointer }));
        Assert.That(summary.Prototype.Result, Is.EqualTo(NativeAbiType.Pointer));
        Assert.That(summary.AtomicAccessBytes, Is.EqualTo(8));
        Assert.That(summary.EvidenceAddresses, Does.Contain(address).And.Contain(address + 52 + 0x400));
    }

    [Test] public void TemporaryRegisterAllocationDoesNotDetermineHelperIdentity()
    {
        var words = Body();
        words[0] = 0xA9BF53FE; words[1] = 0xC85FFC0A; words[2] = 0xEB02015F;
        words[4] = 0xC80BFC01; words[5] = 0x35FFFF8B; words[6] = 0x5280002B;
        words[9] = 0x2A1F03EB; words[11] = 0x7100017F; words[12] = 0x9A8A1054;
        words[14] = 0xAA1403E0; words[15] = 0xA8C153FE;
        Assert.That(Describe(words), Is.Not.Null);
    }

    [TestCase(1, 0xC85FFC28U)]
    [TestCase(2, 0xEB01011FU)]
    [TestCase(3, 0x540000A0U)]
    [TestCase(4, 0xC809FC02U)]
    [TestCase(5, 0x35FFFF69U)]
    [TestCase(7, 0x14000004U)]
    [TestCase(10, 0xD503201FU)]
    [TestCase(10, 0xD50339BFU)]
    [TestCase(10, 0xD5033ABFU)]
    [TestCase(12, 0x9A881033U)]
    [TestCase(14, 0xAA0103E0U)]
    [TestCase(15, 0xA8C24FFEU)]
    public void ChangedAtomicSemanticsRemainUnknown(int index, uint word)
    {
        var words = Body(); words[index] = word;
        Assert.That(Describe(words), Is.Null);
    }
    [Test] public void UnknownPostExchangeCallCannotBeDiscarded() => Assert.That(Describe(Body(), knownBarrier: false), Is.Null);
    [Test] public void TruncatedHelperCannotBeSummarized() => Assert.That(Describe(Body()[..^1]), Is.Null);

    [Test]
    public void LeafCompareExchangeInShmupBossHasThreeInputsAndReturnsPreviousValue()
    {
        var summary = Describe(LeafBody(), 0xD75D50, knownBarrier: false);
        Assert.That(summary, Is.Not.Null);
        Assert.That(summary!.Kind, Is.EqualTo(NativeHelperKind.AtomicCompareExchange));
        Assert.That(summary.Prototype.Parameters, Is.EqualTo(new[] { NativeAbiType.Pointer, NativeAbiType.Pointer, NativeAbiType.Pointer }));
        Assert.That(summary.EvidenceAddresses, Does.Contain(0xD75D50UL));
    }

    [TestCase(1, 0xEB01011FU)]
    [TestCase(3, 0xC809FC02U)]
    [TestCase(4, 0x35FFFF69U)]
    [TestCase(9, 0xD503201FU)]
    [TestCase(9, 0xD50339BFU)]
    [TestCase(9, 0xD5033ABFU)]
    [TestCase(11, 0x9A881041U)]
    public void AlteredLeafExchangeIsNotRecognized(int index, uint word)
    {
        var words = LeafBody();
        words[index] = word;
        Assert.That(Describe(words, 0xD75D50, knownBarrier: false), Is.Null);
    }
}
