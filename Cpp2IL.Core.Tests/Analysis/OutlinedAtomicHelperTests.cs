using System;
using System.Collections.Generic;
using System.Linq;
using System.Threading.Tasks;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class OutlinedAtomicHelperTests
{
    // Independently assembled ARM64: arguments are permuted around compiler-rt's expected/new/location ABI.
    internal static uint[] Wrapper() => [0xF81E0FFE, 0xA9014FF4, 0xAA0003F4, 0xAA0203F3, 0xAA0203E0, 0xAA1403E2,
        0x940003FA, 0xEB13001F, 0xD5033BBF, 0x9A800273, 0xAA1403E0, 0x940007F5, 0xAA1303E0, 0xA9414FF4, 0xF84207FE, 0xD65F03C0];
    internal static uint[] Leaf() => [0xD503245F, 0xD0018470, 0x394DC210, 0x34000070, 0xC8E0FC41, 0xD65F03C0,
        0xAA0003F0, 0xC85FFC40, 0xEB10001F, 0x54000061, 0xC811FC41, 0x35FFFF91, 0xD65F03C0];
    internal static List<Arm64Instruction> Decode(uint[] words, ulong address)
        => Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), address, new(true, true, false)).ToList();
    internal static NativeHelperSummary? Summary(uint[]? wrapper = null, uint[]? leaf = null, string? barrier = "il2cpp_codegen_write_barrier")
        => Arm64NativeHelperSummary.Describe(Decode(wrapper ?? Wrapper(), 0x1000),
            (address, _) => address == 0x2000 ? Decode(leaf ?? Leaf(), 0x2000) : [], address => address == 0x3000 ? barrier : null,
            readWord: address => address >= 0x2000 && (address - 0x2000) / 4 < (ulong)(leaf ?? Leaf()).Length
                ? (leaf ?? Leaf())[(address - 0x2000) / 4] : null);

    [Test]
    public void ProvesBothNativePathsAndOuterStorageEffects()
    {
        var summary = Summary();
        Assert.That(summary, Is.Not.Null, string.Join("\n", Decode(Leaf(), 0x2000)));
        Assert.That(summary!.Kind, Is.EqualTo(NativeHelperKind.AtomicCompareExchange));
        Assert.That(summary.AtomicEffects, Is.EqualTo(new NativeAtomicEffects(0, 1, 2, 8, NativeAtomicOrdering.SequentiallyConsistent, true)));
        Assert.That(summary.Dependencies, Is.EquivalentTo(new ulong[] { 0x2000, 0x3000 }));
        Assert.That(summary.EvidenceAddresses, Does.Contain(0x2030UL));
    }

    [Test]
    public void LeafIsNeverPromotedToFullManagedExchangeOnItsOwn()
    {
        var summary = Arm64NativeHelperSummary.Describe(Decode(Leaf(), 0x2000), (_, _) => [], _ => null,
            readWord: address => Leaf()[(address - 0x2000) / 4]);
        Assert.That(summary?.Kind, Is.EqualTo(NativeHelperKind.AtomicAcquireRelease));
        Assert.That(summary?.AtomicEffects?.LocationArgument, Is.EqualTo(2));
        Assert.That(summary?.AtomicEffects?.GcWriteBarrier, Is.False);
    }

    [TestCase(4, 0xC8A0FC41U)] // LSE loses acquire ordering
    [TestCase(7, 0xC85F7C40U)] // exclusive path loses acquire ordering
    [TestCase(10, 0xC8117C41U)] // exclusive path loses release ordering
    [TestCase(11, 0x35FFFFB1U)] // failed store retries comparison instead of load
    [TestCase(9, 0x54000060U)] // equality branch exits without storing
    [TestCase(10, 0xC810FC41U)] // store status destroys comparand needed by retry
    [TestCase(4, 0xC8E0FC40U)] // replacement register differs on the LSE path
    public void RejectsIncompleteOrDisagreeingAtomicPaths(int index, uint word)
    {
        var leaf = Leaf(); leaf[index] = word;
        Assert.That(Summary(leaf: leaf), Is.Null);
    }

    [TestCase(5, 0xAA1303E2U)] // passes comparand as storage
    [TestCase(8, 0xD50339BFU)] // only load barrier
    [TestCase(9, 0x9A801273U)] // selects comparand on mismatch
    [TestCase(10, 0xAA1303E0U)] // GC barrier on old value instead of storage
    [TestCase(12, 0xAA1403E0U)] // returns storage instead of observed value
    [TestCase(13, 0xA94153F3U)] // restores callee-saved registers into wrong registers
    [TestCase(14, 0xF84107FEU)] // incomplete stack restoration
    public void RejectsWrongWrapperDataFlowAndSideEffects(int index, uint word)
    {
        var wrapper = Wrapper(); wrapper[index] = word;
        Assert.That(Summary(wrapper), Is.Null);
    }

    [Test]
    public void RequiresKnownGcBarrier() => Assert.That(Summary(barrier: "unproved_function"), Is.Null);

    [Test]
    public void MissingRawEncodingCannotProveAnUnsupportedDecodedInstruction()
        => Assert.That(Arm64OutlinedAtomicProbe.AcquireReleaseSummary(Decode(Leaf(), 0x2000)), Is.Null);

    [Test]
    public void RegisterAllocationAndIndependentMovesDoNotChangeSemanticProof()
    {
        var words = Wrapper();
        foreach (var (n, shift) in new (int, int)[] { (1, 0), (1, 10), (2, 0), (3, 0), (5, 16),
            (7, 16), (9, 0), (9, 5), (10, 16), (12, 16), (13, 0), (13, 10) })
        {
            var register = (words[n] >> shift) & 31;
            Assert.That(register, Is.AnyOf(19U, 20U));
            words[n] = (words[n] & ~(31U << shift)) | ((register + 2) << shift);
        }
        (words[2], words[3]) = (words[3], words[2]);
        Assert.That(Arm64NativeHelperSummary.Describe(Decode(words, 0x1000), (_, _) => Decode(Leaf(), 0x2000),
            a => a == 0x3000 ? "il2cpp_codegen_write_barrier" : null,
            readWord: a => Leaf()[(a - 0x2000) / 4])?.Kind, Is.EqualTo(NativeHelperKind.AtomicCompareExchange));
    }

    [Test]
    public void CacheResolvesChildrenOnceAndReusesProofForParallelCallers()
    {
        var cache = new NativeHelperSemanticCache(); var counts = new Dictionary<ulong, int>();
        NativeHelperSummary? Analyze(ulong address)
        {
            counts[address] = counts.GetValueOrDefault(address) + 1;
            return Arm64NativeHelperSummary.Describe(Decode(address == 0x1000 ? Wrapper() : Leaf(), address),
                (_, _) => throw new Exception("Child must use semantic cache"), a => a == 0x3000 ? "il2cpp_codegen_write_barrier" : null,
                resolve: child => cache.Resolve(child, null, Analyze), readWord: at => Leaf()[(at - 0x2000) / 4]);
        }
        var results = new NativeHelperSummary?[32];
        Parallel.For(0, results.Length, n => results[n] = cache.Resolve(0x1000, null, Analyze));
        Assert.That(results.All(r => r != null && ReferenceEquals(r, results[0])), Is.True);
        Assert.That(counts, Is.EquivalentTo(new Dictionary<ulong, int> { [0x1000] = 1, [0x2000] = 1 }));
    }

    [Test]
    public void DeferredResultRetriesWhenNewProofArrivesButDoesNotSpinWithoutEvidence()
    {
        var cache = new NativeHelperSemanticCache(); var calls = 0; var available = false;
        NativeHelperSummary? Analyze(ulong _) { calls++; return available ? Summary() : null; }
        Assert.That(cache.Resolve(1, null, Analyze), Is.Null);
        Assert.That(cache.Resolve(1, null, Analyze), Is.Null);
        Assert.That(calls, Is.EqualTo(1));
        available = true; cache.Resolve(2, null, Analyze);
        Assert.That(cache.Resolve(1, null, Analyze), Is.Not.Null);
        Assert.That(calls, Is.EqualTo(3));
    }

    [Test]
    public void RecursiveDependenciesDeferAndLayoutChangesInvalidateProofs()
    {
        var cache = new NativeHelperSemanticCache();
        NativeHelperSummary? Cycle(ulong a) => cache.Resolve(a == 1 ? 2UL : 1UL, null, Cycle);
        Assert.That(cache.Resolve(1, null, Cycle), Is.Null);
        var layout = new object();
        Assert.That(cache.Resolve(1, layout, _ => Summary()), Is.Not.Null);
        Assert.That(cache.Resolve(1, new object(), _ => null), Is.Null);
        Assert.That(new NativeHelperSemanticCache().Resolve(1, layout, _ => null), Is.Null);
    }
}
