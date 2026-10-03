using System;
using System.IO;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class Arm64UnityColor32HelperTests
{
    private static byte[] Body() => File.ReadAllBytes(Path.Combine(AppContext.BaseDirectory, "Fixtures/color32-round.arm64"));
    [Test] public void WholeReviewedBodyMatchesWithoutDependingOnItsLoadAddress()
    {
        foreach (var address in new[] { 0xDE46FCUL, 0x10000UL, 0x100000000UL })
            Assert.That(Arm64UnityColor32Helper.Matches(Body(), address, _ => "modf"), Is.True);
    }
    [Test] public void EveryNonRelocationInstructionMustMatch()
    {
        var original = Body();
        for (var word = 0; word < original.Length / 4; word++)
        {
            if (word is 16 or 53 or 90 or 127) continue;
            var mutated = (byte[])original.Clone(); mutated[word * 4] ^= 1;
            Assert.That(Arm64UnityColor32Helper.Matches(mutated, 0xDE46FC, _ => "modf"), Is.False, "Changed word " + word);
        }
    }
    [TestCase("modff")] [TestCase("round")] [TestCase(null)]
    public void SimilarBodyWithWrongImportedSemanticsDoesNotMatch(string? import)
        => Assert.That(Arm64UnityColor32Helper.Matches(Body(), 0xDE46FC, _ => import), Is.False);
    [Test] public void TruncatedFunctionCannotMatch()
        => Assert.That(Arm64UnityColor32Helper.Matches(Body().AsSpan(0, Arm64UnityColor32Helper.ByteLength - 4), 0xDE46FC, _ => "modf"), Is.False);
}
