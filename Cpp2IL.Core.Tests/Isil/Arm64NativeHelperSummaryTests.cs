using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Isil;

public class Arm64NativeHelperSummaryTests
{
    [TestCase(24)] [TestCase(32)]
    public void ReflectionWrapperDerivesAbiFromValidatedLayout(int offset)
    {
        var summary = Arm64NativeHelperSummary.Describe(Decode([0xF9400001U | (uint)(offset / 8) << 10, Branch(0x1004, 0x2000, false)], 0x1000),
            (_, _) => [], a => a == 0x2000 ? "il2cpp_method_get_object" : null, offset);
        Assert.That(summary, Is.Not.Null);
        Assert.That(summary!.Kind, Is.EqualTo(NativeHelperKind.ReflectionMethodObject));
        Assert.That(summary.Prototype.Parameters, Is.EqualTo(new[] { NativeAbiType.Pointer }));
        Assert.That(summary.Prototype.Result, Is.EqualTo(NativeAbiType.Pointer));
    }

    [TestCase("offset")] [TestCase("base")] [TestCase("destination")]
    [TestCase("width")] [TestCase("call")] [TestCase("unknown-api")] [TestCase("missing-layout")]
    public void NearReflectionWrappersRemainUnknown(string change)
    {
        var load = 0xF9401001U;
        if (change == "offset") load += 1024;
        if (change == "base") load += 32;
        if (change == "destination") load++;
        if (change == "width") load = 0xB9402001;
        var summary = Arm64NativeHelperSummary.Describe(Decode([load, Branch(0x1004, 0x2000, change == "call")], 0x1000),
            (_, _) => [], a => change != "unknown-api" && a == 0x2000 ? "il2cpp_method_get_object" : null, change == "missing-layout" ? null : 32);
        Assert.That(summary, Is.Null);
    }
    internal static NativeHelperSummary ValidSummary() => Summarize(Guard(0x1000))!;
    private static uint Branch(ulong from, ulong to, bool link = true) => (link ? 0x94000000U : 0x14000000U) | ((uint)((long)to - (long)from) / 4 & 0x03FFFFFFU);
    private static List<Arm64Instruction> Decode(uint[] words, ulong at) => Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), at).ToList();
    private static uint[] Guard(ulong at) => [0xF81F0FFEU, 0xB40000E1U, 0xF9400008U, 0xAA0103E0U, 0xF9402108U,
        0xAA0803E1U, Branch(at + 24, 0x3000), 0xB4000060U, 0xF84107FEU, 0xD65F03C0U,
        Branch(at + 40, 0x4000), 0xAA1F03E1U, Branch(at + 48, 0x5000)];
    private static uint[] Factory() => [0xF81F0FFEU, Branch(0x6004, 0x7000), 0x90000001U, 0x90000002U,
        0x91000021U, 0x91000042U, 0xAA1F03E3U, 0xF84107FEU, Branch(0x6020, 0x8000, false)];
    private static NativeHelperSummary? Summarize(uint[] body, ulong address = 0x1000, uint[]? factory = null, string? missingName = null, bool truncateFactory = false, uint[]? raiseWrapper = null, uint? factoryThunk = null)
    {
        var functions = new Dictionary<ulong, IReadOnlyList<Arm64Instruction>>
        {
            [0x4000] = Decode([factoryThunk ?? Branch(0x4000, 0x6000, false)], 0x4000),
            [0x6000] = Decode(factory ?? Factory(), 0x6000)
        };
        var names = new Dictionary<ulong, string> { [0x3000] = "il2cpp_codegen_object_is_inst", [0x5000] = "il2cpp_codegen_raise_exception",
            [0x7000] = "il2cpp_get_corlib", [0x8000] = "il2cpp_exception_from_name_msg" };
        if (raiseWrapper != null)
        {
            functions[0x5000] = Decode(raiseWrapper, 0x5000);
            names.Remove(0x5000);
            names[0x9000] = "il2cpp_raise_exception";
        }
        return Arm64NativeHelperSummary.Describe(Decode(body, address),
            (a, n) => functions.TryGetValue(a, out var found) ? found.Take(truncateFactory ? 2 : n).ToArray() : [],
            a => names.TryGetValue(a, out var name) && name != missingName ? name : null);
    }

    [TestCase(0x1000UL)] [TestCase(0xA000UL)]
    public void ProvedGuardCarriesTwoPointerInputsAndBinaryEvidence(ulong address)
    {
        var summary = Summarize(Guard(address), address);
        Assert.That(summary, Is.Not.Null, () => string.Join("\n", Decode(Guard(address), address).Concat(Decode(Factory(), 0x6000))
            .Select(i => $"{i} op0={i.Op0Reg} op1={i.Op1Kind}/{i.Op1Reg} op2={i.Op2Kind} op3={i.Op3Kind} base={i.MemBase} index={i.MemIndexMode} add={i.MemAddendReg} offset={i.MemOffset}")));
        Assert.That(summary!.Prototype.Parameters, Is.EqualTo(new[] { NativeAbiType.Pointer, NativeAbiType.Pointer }));
        Assert.That(summary.Prototype.Result, Is.EqualTo(NativeAbiType.Pointer));
        Assert.That(summary.Kind, Is.EqualTo(NativeHelperKind.ArrayElementTypeGuard));
        Assert.That(summary.EvidenceAddresses, Does.Contain(address).And.Contain(0x4000UL).And.Contain(0x6000UL));
    }

    [TestCase(0, 0xF81F0FFDU)] // saves a different register
    [TestCase(1, 0xB40000E2U)] // reads a third argument
    [TestCase(1, 0xB40000C1U)] // null branch bypasses the restore
    [TestCase(2, 0xB9400008U)] // narrow klass pointer
    [TestCase(3, 0x2A0103E0U)] // narrow object argument
    [TestCase(4, 0xF9402508U)] // unrelated class member
    [TestCase(5, 0xAA0903E1U)] // different class argument
    [TestCase(7, 0xB5000060U)] // reversed success/failure
    [TestCase(8, 0xF84207FEU)] // wrong stack restoration
    [TestCase(9, 0xD61F0000U)] // indirect exit
    [TestCase(11, 0xAA0203E1U)] // additional argument consumed by throw
    public void ChangedNativeEvidenceDoesNotReceiveAPrototype(int offset, uint word)
    {
        var body = Guard(0x1000); body[offset] = word;
        Assert.That(Summarize(body), Is.Null);
    }

    [TestCase("il2cpp_codegen_object_is_inst")] [TestCase("il2cpp_codegen_raise_exception")]
    [TestCase("il2cpp_get_corlib")] [TestCase("il2cpp_exception_from_name_msg")]
    public void UnknownCalleesKeepTheRawAbi(string missing) => Assert.That(Summarize(Guard(0x1000), missingName: missing), Is.Null);

    [TestCase(2, 0xAA0103E1U)] // factory depends on incoming register
    [TestCase(6, 0xAA0403E3U)] // factory consumes x4
    [TestCase(7, 0xF84207FEU)] // unbalanced stack
    public void FactoryMustProveItHasNoInputs(int offset, uint word)
    {
        var factory = Factory(); factory[offset] = word;
        Assert.That(Summarize(Guard(0x1000), factory: factory), Is.Null);
    }

    [Test] public void IncompleteFactoryIsUnknown() => Assert.That(Summarize(Guard(0x1000), truncateFactory: true), Is.Null);

    private static uint[] RaiseWrapper() => [0xF81F0FFEU, 0xA903FC1FU, Branch(0x5008, 0x9000)];
    [Test] public void ProvesUnnamedThrowWrapperFromItsOwnInstructions()
    {
        var summary = Summarize(Guard(0x1000), raiseWrapper: RaiseWrapper());
        Assert.That(summary, Is.Not.Null);
        Assert.That(summary!.EvidenceAddresses, Does.Contain(0x5000UL).And.Contain(0x9000UL));
    }
    [TestCase(0, 0xF81F0FFDU)]
    [TestCase(1, 0xA903F81FU)] // reads x30 instead of clearing both fields
    [TestCase(1, 0xA903FC5FU)] // writes through a third argument
    [TestCase(2, 0xD63F0040U)] // unknown indirect callee
    public void UnprovedThrowWrapperKeepsRawAbi(int index, uint word)
    {
        var wrapper = RaiseWrapper(); wrapper[index] = word;
        Assert.That(Summarize(Guard(0x1000), raiseWrapper: wrapper), Is.Null);
    }
    [Test] public void ThrowWrapperNeedsKnownNonReturningTarget()
        => Assert.That(Summarize(Guard(0x1000), raiseWrapper: RaiseWrapper(), missingName: "il2cpp_raise_exception"), Is.Null);

    [Test] public void ConditionalFactoryForwardingCannotHideAFallthrough()
        => Assert.That(Summarize(Guard(0x1000), factoryThunk: 0x54010000U), Is.Null);
    [Test] public void ConditionalFactoryTailCannotHideAFallthrough()
    {
        var factory = Factory(); factory[8] = 0x5400FF00U;
        Assert.That(Summarize(Guard(0x1000), factory: factory), Is.Null);
    }
}
