using System;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Disarm;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Isil;

public class Arm64UnusedReceiverTests
{
    [TestCase(0xD503201FU, true)] // NOP
    [TestCase(0xAA0003E1U, false)] // MOV X1,X0 saves the incoming receiver
    [TestCase(0x2A0003E1U, false)] // MOV W1,W0 reads its low word
    [TestCase(0xF90003E0U, false)] // STR X0,[SP]
    [TestCase(0xF9400001U, false)] // LDR X1,[X0]
    [TestCase(0x94000000U, false)] // BL: incoming X0 can be an argument
    [TestCase(0xB4000021U, false)] // CBZ: not a straight-line proof
    [TestCase(0x91002000U, false)] // ADD X0,X0,#8 reads before writing
    public void RejectsEveryIncomingReceiverUseBeforeOverwrite(uint prefix, bool expected)
    {
        var bytes = new[] { prefix, 0x910023E0U }.SelectMany(BitConverter.GetBytes).ToArray(); // ADD X0,SP,#8
        Assert.That(Arm64UnusedReceiver.PrefixOverwritesX0(Disassembler.Disassemble(bytes, 0).ToList()), Is.EqualTo(expected));
    }
    [TestCase(0xD2800020U, true)] // MOV X0,#1 kills the incoming value
    [TestCase(0x52800040U, true)] // MOV W0,#2 also replaces all of X0
    [TestCase(0x90000000U, true)] // ADRP X0
    [TestCase(0x2A0103E0U, true)] // MOV W0,W1
    [TestCase(0xAA0003E2U, false)] // MOV X2,X0 exposes the old receiver
    [TestCase(0xF90003E0U, false)] // STR X0,[SP]
    [TestCase(0x94000000U, false)] // BL can read incoming arguments
    [TestCase(0xD65F03C0U, false)] // RET returns incoming X0
    [TestCase(0xF2800020U, false)] // MOVK preserves part of incoming X0
    public void EveryConditionalPathMustKillBeforeRead(uint alternate, bool expected)
    {
        uint[] words = [0xB5000061U, 0xD2800020U, 0x14000002U, alternate, 0xD65F03C0U];
        Assert.That(Arm64UnusedReceiver.IncomingReceiverIsUnused(Decode(words)), Is.EqualTo(expected));
    }

    [TestCase(0xB5000061U, true)] // CBNZ X1,+12
    [TestCase(0xB4000061U, true)] // CBZ X1,+12
    [TestCase(0x36000061U, true)] // TBZ W1,#0,+12
    [TestCase(0x37000061U, true)] // TBNZ W1,#0,+12
    [TestCase(0x54000060U, true)] // B.EQ +12
    [TestCase(0xB5000060U, false)] // CBNZ X0 reads receiver
    [TestCase(0x36000060U, false)] // TBZ W0 reads receiver
    [TestCase(0x14000020U, false)] // target outside the known body
    public void FollowsOnlyKnownBranchesThatDoNotReadReceiver(uint branch, bool expected)
    {
        Assert.That(Arm64UnusedReceiver.IncomingReceiverIsUnused(Decode([branch, 0xD2800020U, 0x14000002U, 0x52800040U, 0xD65F03C0U])), Is.EqualTo(expected));
    }

    [TestCase(true, false)] [TestCase(false, true)]
    public void ReturnRegisterIsAnImplicitRead(bool returnsInX0, bool expected)
    {
        Assert.That(Arm64UnusedReceiver.IncomingReceiverIsUnused(Decode([0xD503201FU, 0xD65F03C0U]), returnsInX0), Is.EqualTo(expected));
    }

    [TestCase(0x94000010U)] // BL to a helper
    [TestCase(0x14000010U)] // tail branch
    public void CrossingHelperRequiresItsOwnClobberBeforeReadProof(uint transfer)
    {
        var instructions = Decode([transfer, 0xD65F03C0U]);
        Assert.That(Arm64UnusedReceiver.IncomingReceiverIsUnused(instructions, true, _ => false), Is.False);
        Assert.That(Arm64UnusedReceiver.IncomingReceiverIsUnused(instructions, true, target => target == 0x1040), Is.True);
        // Saving the incoming X0 is a read, even if the next helper ignores it.
        Assert.That(Arm64UnusedReceiver.IncomingReceiverIsUnused(Decode([0xAA0003E2U, transfer]), true, _ => true), Is.False);
    }

    [TestCase(0x52800040U, true)] [TestCase(0xAA0003E2U, false)]
    public void BoundedSwitchProofCoversEveryTarget(uint secondCase, bool expected)
    {
        var instructions = Decode([0xD61F0100U, 0xD2800020U, secondCase, 0xD65F03C0U]); // BR X8
        Assert.That(Arm64UnusedReceiver.IncomingReceiverIsUnused(instructions), Is.False);
        Assert.That(Arm64UnusedReceiver.IncomingReceiverIsUnused(instructions, true, null,
            index => index == 0 ? new ulong[] { 0x1004, 0x1008 } : null), Is.EqualTo(expected));
        Assert.That(Arm64UnusedReceiver.IncomingReceiverIsUnused(instructions, true, null, _ => new ulong[] { 0x2000 }), Is.False);
    }

    private static System.Collections.Generic.List<Arm64Instruction> Decode(uint[] words) =>
        Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), 0x1000).ToList();

    [TestCase(0x1A9F27F7U, true)] // CSET W23,CC has no incoming X0 dependency
    [TestCase(0x1A9F17E0U, true)] // CSET W0,EQ replaces the entire incoming lane
    [TestCase(0x1A820020U, true)] // CSEL W0,W1,W2,EQ
    [TestCase(0x1A820000U, false)] // CSEL W0,W0,W2,EQ can retain the incoming receiver
    [TestCase(0x1A820017U, false)] // CSEL W23,W0,W2,EQ can expose the receiver
    public void ConditionalSelectionUsesTheSharedArgumentEffectRules(uint instruction, bool expected)
    {
        var body = Decode([instruction, 0x52800020U, 0xD65F03C0U]);
        Assert.That(Arm64UnusedReceiver.IncomingReceiverIsUnused(body), Is.EqualTo(expected));
    }

}
