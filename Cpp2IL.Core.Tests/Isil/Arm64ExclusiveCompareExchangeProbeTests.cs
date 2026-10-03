using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Isil;

public class Arm64ExclusiveCompareExchangeProbeTests
{
    // Synthetic assembler encodings: no game offsets, member names or compiler
    // temporary-register choices are part of the recognizer's identity.
    private static uint[] Body(int bytes = 8, int observed = 8, int status = 9, bool acquireRelease = true)
    {
        var size = bytes == 8 ? 0x40000000U : 0;
        var order = acquireRelease ? 0x8000U : 0;
        return [0xD5033BBF,
            0x885F7C00U | size | order | (uint)observed,
            (bytes == 8 ? 0xEB02001FU : 0x6B02001FU) | (uint)observed << 5,
            0x54000081,
            0x88007C01U | size | order | (uint)status << 16,
            0x35FFFF80U | (uint)status,
            0x14000002, 0xD5033F5F, 0xD5033BBF,
            (bytes == 8 ? 0xAA0003E0U : 0x2A0003E0U) | (uint)observed << 16,
            0xD65F03C0];
    }
    private static List<Arm64Instruction> Decode(uint[] words, ulong address = 0x1000) =>
        Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), address).ToList();
    private static Arm64ExclusiveCompareExchangeProbe.Proof? Probe(uint[] words, ulong address = 0x1000)
        => Arm64ExclusiveCompareExchangeProbe.Describe(Decode(words, address));

    private static IEnumerable<TestCaseData> WidthOrderAndRegisterCases()
    {
        foreach (var bytes in new[] { 4, 8 })
        foreach (var acquireRelease in new[] { false, true })
        foreach (var registers in new[] { (3, 4), (8, 9), (16, 17), (17, 3) })
            yield return new TestCaseData(bytes, registers.Item1, registers.Item2, acquireRelease);
    }

    [TestCaseSource(nameof(WidthOrderAndRegisterCases))]
    public void ProvesCompleteExclusiveRetryGraph(int bytes, int observed, int status, bool acquireRelease)
    {
        var words = Body(bytes, observed, status, acquireRelease);
        var native = Decode(words);
        var before = native.Select(i => i.ToString()).ToArray();
        var proof = Arm64ExclusiveCompareExchangeProbe.Describe(native);
        Assert.That(proof, Is.Not.Null, string.Join("\n", native));
        Assert.That(proof!.AccessBytes, Is.EqualTo(bytes));
        Assert.That(proof.RetryTarget, Is.EqualTo(0x1004));
        Assert.That(proof.EvidenceAddresses, Is.EqualTo(Enumerable.Range(0, words.Length).Select(i => 0x1000UL + (ulong)i * 4)));
        Assert.That(proof.ReturnAddresses, Is.EqualTo(new[] { 0x1028UL }));
        Assert.That(native.Select(i => i.ToString()), Is.EqualTo(before), "Native evidence must not be rewritten or removed.");
        var summary = Arm64NativeHelperSummary.Describe(native, (_, _) => [], _ => null);
        Assert.That(summary?.Kind, Is.EqualTo(NativeHelperKind.AtomicCompareExchange));
        Assert.That(summary!.AtomicAccessBytes, Is.EqualTo(bytes));
        Assert.That(summary.Prototype.Parameters[0], Is.EqualTo(NativeAbiType.Pointer));
        Assert.That(summary.Prototype.Parameters[1], Is.EqualTo(bytes == 4 ? NativeAbiType.Int32 : NativeAbiType.Pointer));
    }

    [TestCase(4)] [TestCase(8)]
    public void ReorderedBlocksAndSeparateReturnsHaveTheSameSummary(int bytes)
    {
        var common = Body(bytes);
        uint[] words = [common[0], common[1], common[2], 0x540000A0, common[7], common[8], common[9], common[10],
            common[4], 0x35FFFF09, common[8], common[9], common[10]];
        var proof = Probe(words, 0x900000);
        Assert.That(proof, Is.Not.Null, string.Join("\n", Decode(words)));
        Assert.That(proof!.ReturnAddresses, Is.EqualTo(new[] { 0x90001CUL, 0x900030UL }));
    }

    [TestCase(0, 0xD50339BFU, "load-only pre-fence")]
    [TestCase(8, 0xD5033ABFU, "store-only exit fence")]
    [TestCase(0, 0xD503201FU, "missing pre-fence")]
    [TestCase(8, 0xD503201FU, "missing exit fence")]
    [TestCase(1, 0xC85FFC28U, "different load address")]
    [TestCase(4, 0xC809FC41U, "different store address")]
    [TestCase(4, 0x8809FC01U, "different store width")]
    [TestCase(4, 0xC809FC02U, "wrong replacement")]
    [TestCase(2, 0xEB01011FU, "wrong comparator")]
    [TestCase(3, 0x540000A1U, "mismatch skips CLREX")]
    [TestCase(5, 0x35FFFFA9U, "retry skips exclusive load")]
    [TestCase(5, 0x34FFFF89U, "success retries while failure returns")]
    [TestCase(9, 0xAA0103E0U, "returns replacement instead of observed value")]
    [TestCase(10, 0xD65F0100U, "returns through a non-link register")]
    [TestCase(7, 0xD503201FU, "missing CLREX")]
    public void RejectsChangedSideEffectsAndControlFlow(int index, uint instruction, string reason)
    {
        var words = Body(); words[index] = instruction;
        Assert.That(Probe(words), Is.Null, reason);
    }

    [TestCase(0)] [TestCase(1)] [TestCase(2)] [TestCase(18)] [TestCase(19)] [TestCase(30)]
    public void ObservedValueCannotOverwriteInputsOrUnsavedRegisters(int observed)
        => Assert.That(Probe(Body(observed: observed)), Is.Null);

    [TestCase(0)] [TestCase(1)] [TestCase(2)] [TestCase(8)] [TestCase(18)] [TestCase(19)]
    public void StoreStatusCannotOverwriteRequiredValuesOrUnsavedRegisters(int status)
        => Assert.That(Probe(Body(status: status)), Is.Null);

    [TestCase(0x2A0103E0U, "W0 overwrites the X0 address and zeroes its upper half")]
    [TestCase(0xAA0203E1U, "X1 overwrites the replacement before retry")]
    [TestCase(0x2A0903E2U, "W2 overwrites the X2 comparand before retry")]
    [TestCase(0x94000020U, "call-clobbered registers and memory effects")]
    [TestCase(0xB9000001U, "ordinary store is an additional memory side effect")]
    [TestCase(0x910043FFU, "SP write changes the helper ABI")]
    public void InsertedInstructionCannotInvalidateInputsBeforeRetry(uint middle, string reason)
    {
        var original = Body();
        // Insertion at the successful/failure-STXR path; all branch targets are
        // adjusted so rejection is about the effect, not malformed labels.
        uint[] words = [original[0], original[1], original[2], 0x540000A1, original[4], middle,
            0x35FFFF69, original[6], original[7], original[8], original[9], original[10]];
        Assert.That(Probe(words), Is.Null, reason);
    }

    [Test]
    public void ModifiedFlagsCannotReplaceTheComparisonEvidence()
    {
        var original = Body();
        // CMP w9,#0 inserted before B.NE, but w9 has no definition on first entry.
        uint[] words = [original[0], original[1], original[2], 0x7100013F, 0x54000081,
            original[4], 0x35FFFF69, original[6], original[7], original[8], original[9], original[10]];
        Assert.That(Probe(words), Is.Null);
    }

    [Test]
    public void LocationAliasIsTrackedByItsValueRatherThanRegisterNumber()
    {
        var original = Body();
        // Save the pointer after the load; use x10 for the store. It remains the
        // same location and all three ABI inputs survive the retry.
        uint[] words = [original[0], original[1], 0xAA0003EA, original[2], 0x54000081,
            0xC809FD41, 0x35FFFF69, original[6], original[7], original[8], original[9], original[10]];
        Assert.That(Probe(words), Is.Not.Null);
        words[2] = 0x2A0003EA; // mov w10,w0 loses the high address bits.
        Assert.That(Probe(words), Is.Null);
    }

    [Test]
    public void ThirtyTwoBitAbiInputDoesNotProveItsIncomingXUpperHalf()
    {
        var words = Body(bytes: 4);
        words[2] = 0xEB02011F; // cmp x8,x2; incoming x2 may have dirty upper bits.
        Assert.That(Probe(words), Is.Null);

        var original = Body(bytes: 4);
        uint[] aliased = [original[0], original[1], 0xAA0203EA, 0xEB0A011F, 0x54000081,
            original[4], 0x35FFFF69, original[6], original[7], original[8], original[9], original[10]];
        Assert.That(Probe(aliased), Is.Null, "Copying X2 to X10 does not erase its unknown high half.");
    }

    [Test]
    public void WDefinitionCanProveTheZeroExtendedXValue()
    {
        var original = Body(bytes: 4);
        uint[] aliased = [original[0], original[1], 0x2A0203EA, 0xEB0A011F, 0x54000081,
            original[4], 0x35FFFF69, original[6], original[7], original[8], original[9], original[10]];
        Assert.That(Probe(aliased), Is.Not.Null, "MOV W10,W2 and LDAXR W8 define both high halves as zero.");
    }

    [Test]
    public void TruncatedBodyAndNonContiguousInstructionsAreRejected()
    {
        Assert.That(Probe(Body()[..^1]), Is.Null);
        var native = Decode(Body());
        native.RemoveAt(5);
        Assert.That(Arm64ExclusiveCompareExchangeProbe.Describe(native), Is.Null);
    }

    [Test]
    public void IndependentFullSystemFencesAndRetryThroughPreFenceAreAllowed()
    {
        var words = Body();
        words[0] = words[8] = 0xD5033FBF;
        words[5] = 0x35FFFF69; // Retry through the pre-fence at index zero.
        Assert.That(Probe(words), Is.Not.Null);
    }
}
