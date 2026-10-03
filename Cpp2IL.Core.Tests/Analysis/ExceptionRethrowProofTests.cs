using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class ExceptionRethrowProofTests
{
    private static uint[] Body() => [0xa9bf4ffe, 0xaa0003f3, 0x52800100, 0x940003fd,
        0x90000021, 0x91022021, 0xaa1f03e2, 0xf9000013, 0x940007f8];
    private static List<Arm64Instruction> Decode(uint[] words, ulong at = 0x1000)
        => Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), at, new(true, true, false)).ToList();
    private static string? Name(ulong at) => at switch { 0x2000 => "__cxa_allocate_exception", 0x3000 => "__cxa_throw", _ => null };
    private static string? TypeName(ulong at) => at == 0x5088 ? "22Il2CppExceptionWrapper" : null;
    private static ExceptionRethrowProof? Prove(uint[] words)
        => Arm64ExceptionRethrowProof.Describe(0x1000, 0x5088, _ => Decode(words), Name, TypeName);

    [Test] public void ProvesExactWrapperSizeOriginalExceptionRttiAndNullDestructor()
    {
        var proof = Prove(Body()); Assert.That(proof, Is.Not.Null);
        Assert.That(proof!.TypeInfo, Is.EqualTo(0x5088UL));
        Assert.That(proof.Implementation, Is.EqualTo(0x1000UL));
        Assert.That(proof.EvidenceAddresses, Has.Count.EqualTo(9));
    }

    [TestCase(1, 0xaa0103f3U)] // preserve another argument
    [TestCase(1, 0x2a0003f3U)] // truncate the exception pointer
    [TestCase(2, 0x52800200U)] // larger wrapper with unknown members
    [TestCase(3, 0x940007fdU)] // calls throw instead of allocation
    [TestCase(5, 0x91024021U)] // other RTTI
    [TestCase(5, 0x91422021U)] // shifted immediate is not the same RTTI
    [TestCase(6, 0xaa1303e2U)] // non-null destructor
    [TestCase(7, 0xb9000013U)] // store only low 32 bits
    [TestCase(7, 0xf9000413U)] // write outside the allocated wrapper
    [TestCase(7, 0xf9000014U)] // throw another object
    [TestCase(8, 0xd63f0100U)] // unknown indirect throw
    public void RejectsIncompleteSemanticProof(int index, uint value)
    {
        var body = Body(); body[index] = value;
        Assert.That(Prove(body), Is.Null);
    }

    [Test] public void RequiresCompleteBoundedBodiesAndKnownTypesAndImports()
    {
        Assert.That(Prove(Body()[..8]), Is.Null);
        Assert.That(Prove([..Body(), 0xd65f03c0]), Is.Null);
        Assert.That(Arm64ExceptionRethrowProof.Describe(0x1000, 0x5088, _ => Decode(Body()), _ => null, TypeName), Is.Null);
        Assert.That(Arm64ExceptionRethrowProof.Describe(0x1000, 0x5088, _ => Decode(Body()), Name, _ => "OtherWrapper"), Is.Null);
        Assert.That(Arm64ExceptionRethrowProof.Describe(0x1000, 0x5088, _ => Decode(Body(), 0x1004), Name, TypeName), Is.Null);
    }

    [Test] public void FollowsOnlyArgumentPreservingCompleteWrappersAndRejectsCycles()
    {
        IReadOnlyList<Arm64Instruction> Read(ulong at) => at switch
        {
            0x800 => Decode([0xf81f0ffe, 0x9400007f], at), // str lr; bl a00
            0xa00 => Decode([0x14000180], at), // b 1000
            _ => Decode(Body())
        };
        var proof = Arm64ExceptionRethrowProof.Describe(0x800, 0x5088, Read, Name, TypeName);
        Assert.That(proof, Is.Not.Null); Assert.That(proof!.Implementation, Is.EqualTo(0x1000UL));
        Assert.That(Arm64ExceptionRethrowProof.Describe(0x800, 0x5088, at => Decode([0x14000000], at), Name, TypeName), Is.Null);
        Assert.That(Arm64ExceptionRethrowProof.Describe(0x800, 0x5088, at => Decode([0xaa0103e0,0x140001ff], at), Name, TypeName), Is.Null);
    }
}
