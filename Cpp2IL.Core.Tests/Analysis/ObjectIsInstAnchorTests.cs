using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class ObjectIsInstAnchorTests
{
    // RuntimeTypeHandle contract: save obj, convert type, IsInst(obj, klass), return result != null.
    // Native call targets are relocated to synthetic addresses, never tied to a game address.
    private static uint[] Body() => [0xA9BF4FFE, 0xF9400800, 0xAA0103F3, 0x52800021,
        0x940003FC, 0xAA0003E1, 0xAA1303E0, 0x940007F9, 0xF100001F, 0x1A9F07E0, 0xA8C14FFE, 0xD65F03C0];
    private static List<Arm64Instruction> Decode(uint[] words, ulong address = 0x1000)
        => Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), address, new(true, true, false)).ToList();

    [TestCase(false)] [TestCase(true)]
    public void ProvesArgumentsAndBooleanResultWithEitherSaveOrder(bool reversed)
    {
        var body = Body();
        if (reversed) { body[0] = 0xA9BF7BF3; body[10] = 0xA8C17BF3; }
        Assert.That(Arm64ObjectIsInstAnchor.Find(0x1000, _ => Decode(body)), Is.EqualTo(0x3000UL));
    }

    [TestCase(1, 0xB9400800U)] // truncated type pointer
    [TestCase(2, 0x2A0103F3U)] // truncated object pointer
    [TestCase(2, 0xAA0203F3U)] // saves hidden MethodInfo, not obj
    [TestCase(3, 0x52800001U)] // different conversion contract
    [TestCase(4, 0xD63F0100U)] // unresolved conversion target
    [TestCase(5, 0xAA1303E1U)] // wrong klass
    [TestCase(6, 0xAA1403E0U)] // unproven object
    [TestCase(7, 0xD63F0100U)] // indirect IsInst
    [TestCase(8, 0x7100001FU)] // tests only low 32 bits of returned object
    [TestCase(8, 0xF100003FU)] // tests klass instead of result
    [TestCase(9, 0x1A9F17E0U)] // reversed boolean
    [TestCase(10, 0xA8C153FEU)] // wrong restored register
    [TestCase(11, 0xD65F0260U)] // return to obj instead of LR
    public void RejectsIncompleteArgumentOrReturnProof(int index, uint word)
    {
        var body = Body(); body[index] = word;
        Assert.That(Arm64ObjectIsInstAnchor.Find(0x1000, _ => Decode(body)), Is.Zero);
    }

    [Test] public void FollowsOnlyCompletePureThunksAndRejectsCycles()
    {
        Assert.That(Arm64ObjectIsInstAnchor.Find(0x800, a => a == 0x800 ? Decode([0x14000200], a) : Decode(Body())), Is.EqualTo(0x3000UL));
        Assert.That(Arm64ObjectIsInstAnchor.Find(0x800, a => Decode([0x14000000], a)), Is.Zero);
        Assert.That(Arm64ObjectIsInstAnchor.Find(0x800, a => Decode([0xAA0203E0, 0x140001FF], a)), Is.Zero);
        Assert.That(Arm64ObjectIsInstAnchor.Find(0x1000, _ => Decode(Body()[..11])), Is.Zero);
        Assert.That(Arm64ObjectIsInstAnchor.Find(0x1000, _ => Decode([..Body(), 0xD503201F])), Is.Zero);
        Assert.That(Arm64ObjectIsInstAnchor.Find(0x1000, _ => Decode(Body(), 0x2000)), Is.Zero);
    }
}
