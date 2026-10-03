using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Utils;
using Disarm;
using static Cpp2IL.Core.InstructionSets.Arm64IncomingRegisterUse;

namespace Cpp2IL.Core.Tests.Isil;

internal class Arm64IncomingRegisterUseTests
{
    private static List<Arm64Instruction> Decode(params uint[] words) =>
        Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), 0x1000).ToList();

    [TestCase(0)] [TestCase(1)] [TestCase(2)] [TestCase(3)] [TestCase(4)] [TestCase(5)] [TestCase(6)] [TestCase(7)]
    public void BothRegisterWidthsKillTheOriginalValueAndPreservationIsDistinct(int register)
    {
        Assert.That(Analyze(Decode(0xD2800020U | (uint)register, 0xD65F03C0), register), Is.EqualTo(Effect.UnreadKilled));
        Assert.That(Analyze(Decode(0x52800040U | (uint)register, 0xD65F03C0), register), Is.EqualTo(Effect.UnreadKilled));
        Assert.That(Analyze(Decode(0xD65F03C0), register), Is.EqualTo(Effect.UnreadPreserved));
        Assert.That(Analyze(Decode(0xAA0003E8U | (uint)register << 16, 0xD65F03C0), register), Is.EqualTo(Effect.Unknown));
    }

    [TestCase(0xF90003E2U)] // STR X2,[SP]
    [TestCase(0xA9000BE1U)] // STP X1,X2,[SP]
    [TestCase(0xF9400048U)] // LDR X8,[X2]
    [TestCase(0x91002042U)] // ADD X2,X2,#8
    [TestCase(0xF2800022U)] // MOVK X2 retains incoming bits
    [TestCase(0x9B0A0928U)] // MADD X8,X9,X10,X2
    [TestCase(0xB5000062U)] // CBNZ X2
    [TestCase(0x36000062U)] // TBZ W2
    [TestCase(0xD63F0100U)] // BLR X8: unknown callee can observe X2
    [TestCase(0xD61F0040U)] // BR X2
    [TestCase(0xD65F0040U)] // RET X2
    [TestCase(0xD4000001U)] // SVC: unmodelled implicit register inputs
    public void ExplicitAndImplicitReadsCannotBeErased(uint instruction)
    {
        Assert.That(Analyze(Decode(instruction, 0x52800022, 0xD65F03C0), 2), Is.EqualTo(Effect.Unknown));
    }

    [TestCase(Effect.UnreadPreserved, Effect.Unknown)]
    [TestCase(Effect.UnreadKilled, Effect.UnreadKilled)]
    [TestCase(Effect.Unknown, Effect.Unknown)]
    public void ACallDoesNotAutomaticallyKillCallerSavedRegisters(Effect callee, Effect expected)
    {
        var body = Decode(0x94000010, 0xAA0203E8, 0xD65F03C0); // BL 1040; MOV X8,X2
        Assert.That(Analyze(body, 2, address => address == 0x1040 ? callee : Effect.Unknown), Is.EqualTo(expected));
    }

    [TestCase(0x52800022U, Effect.UnreadKilled)]
    [TestCase(0xD503201FU, Effect.UnreadPreserved)]
    [TestCase(0xAA0203E8U, Effect.Unknown)]
    public void EveryBranchContributesItsEffect(uint otherPath, Effect expected)
    {
        // CBNZ X1,+12; MOV W2,#1; B +8; alternate; RET
        Assert.That(Analyze(Decode(0xB5000061, 0x52800022, 0x14000002, otherPath, 0xD65F03C0), 2), Is.EqualTo(expected));
    }

    [TestCase(Effect.UnreadPreserved)] [TestCase(Effect.UnreadKilled)] [TestCase(Effect.Unknown)]
    public void TailBranchesUseTheCalleesWholeSummary(Effect callee)
    {
        Assert.That(Analyze(Decode(0x14000010), 2, address => address == 0x1040 ? callee : Effect.Unknown), Is.EqualTo(callee));
    }

    [TestCase(false, Effect.Unknown)] [TestCase(true, Effect.UnreadPreserved)]
    public void JumpTablesRequireAllBoundedDestinations(bool known, Effect expected)
    {
        var body = Decode(0xD61F0100, 0x52800022, 0xD65F03C0); // BR X8; MOV W2,#1; RET
        Assert.That(Analyze(body, 2, jumpTargets: (_, _) => known ? new ulong[] { 0x1004, 0x1008 } : null), Is.EqualTo(expected));
    }

    [Test]
    public void PreservingHelpersContinueToTheCallersOverwriteAndBarriersAreKept()
    {
        Assert.That(Analyze(Decode(0x94000010, 0xD5033BBF, 0x52800022, 0xD65F03C0), 2, _ => Effect.UnreadPreserved), Is.EqualTo(Effect.UnreadKilled));
        Assert.That(Analyze(Decode(0xA9400BE1, 0xD65F03C0), 2), Is.EqualTo(Effect.UnreadKilled)); // LDP X1,X2
        Assert.That(Analyze(Decode(0x52800022, 0x94000010), 2), Is.EqualTo(Effect.UnreadKilled)); // unknown call after kill cannot observe original
    }

    [TestCase(0xC85FFC22U, Arm64Mnemonic.LDAXR, Effect.UnreadKilled)] // LDAXR X2,[X1]
    [TestCase(0xC85FFC40U, Arm64Mnemonic.LDAXR, Effect.Unknown)] // LDAXR X0,[X2]
    [TestCase(0xC802FC20U, Arm64Mnemonic.STLXR, Effect.UnreadKilled)] // STLXR W2,X0,[X1]
    [TestCase(0xC800FC22U, Arm64Mnemonic.STLXR, Effect.Unknown)] // STLXR W0,X2,[X1]
    [TestCase(0x53017002U, Arm64Mnemonic.UBFX, Effect.UnreadKilled)]
    [TestCase(0x53017040U, Arm64Mnemonic.UBFX, Effect.Unknown)]
    [TestCase(0xD5033F5FU, Arm64Mnemonic.CLREX, Effect.UnreadPreserved)]
    public void AtomicStatusAndBitExtractionHaveExplicitReadWriteRoles(uint word, Arm64Mnemonic mnemonic, Effect expected)
    {
        var body = Decode(word, 0xD65F03C0);
        Assert.That(body[0].Mnemonic, Is.EqualTo(mnemonic));
        Assert.That(Analyze(body, 2), Is.EqualTo(expected));
    }

    [TestCase("pthread_self", 0, Effect.UnreadKilled)]
    [TestCase("pthread_self", 2, Effect.UnreadPreserved)]
    [TestCase("pthread_mutex_lock", 0, Effect.Unknown)]
    [TestCase("pthread_mutex_lock", 1, Effect.UnreadPreserved)]
    [TestCase("pthread_mutex_unlock", 2, Effect.UnreadPreserved)]
    [TestCase("memcpy", 2, Effect.Unknown)]
    [TestCase("memcpy", 3, Effect.UnreadPreserved)]
    [TestCase("malloc", 0, Effect.Unknown)]
    [TestCase("malloc", 7, Effect.UnreadPreserved)]
    [TestCase("printf", 7, Effect.Unknown)] // no fixed arity contract
    [TestCase("Unknown", 2, Effect.Unknown)]
    public void ExactImportContractsExcludeOnlyRegistersOutsideTheirArguments(string name, int register, Effect expected)
    {
        Assert.That(ImportedEffect(Cpp2IL.Core.Utils.NativeCallPrototype.Find(name), register), Is.EqualTo(expected));
    }

    private static FunctionBody Function(ulong address, params uint[] words) =>
        new(Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), address).ToList());

    [TestCase(0xD503201FU, Effect.UnreadPreserved)]
    [TestCase(0x52800022U, Effect.UnreadPreserved)] // the base path still preserves X2
    [TestCase(0xAA0203E8U, Effect.Unknown)]
    [TestCase(0xD4000001U, Effect.Unknown)]
    public void RecursiveCallsPreserveTheObligationToCheckEveryContinuation(uint continuation, Effect expected)
    {
        // CBNZ X1,RET; BL self; continuation; RET
        var body = Function(0x1000, 0xB5000061, 0x97FFFFFF, continuation, 0xD65F03C0);
        Assert.That(AnalyzeGraph(0x1000, 2, address => address == 0x1000 ? body : null), Is.EqualTo(expected));
    }

    [TestCase(0xD503201FU, Effect.UnreadPreserved)]
    [TestCase(0xAA0203E8U, Effect.Unknown)]
    [TestCase(0x9400001CU, Effect.Unknown)] // unresolved BL 0x10C0
    public void MutualRecursionChecksTheOuterBodyAfterItsProvisionalInnerProof(uint continuation, Effect expected)
    {
        var bodies = new Dictionary<ulong, FunctionBody>
        {
            [0x1000] = Function(0x1000, 0xB5000061, 0x9400000F, continuation, 0xD65F03C0),
            [0x1040] = Function(0x1040, 0x97FFFFF0, 0xD65F03C0),
        };
        Assert.That(AnalyzeGraph(0x1000, 2, address => bodies.GetValueOrDefault(address)), Is.EqualTo(expected));
    }

    [Test]
    public void ActualOverwriteAfterARecursiveCallCanKillButAnAssumedCallClobberCannot()
    {
        var kill = Function(0x1000, 0x94000000, 0x52800022, 0xD65F03C0);
        Assert.That(AnalyzeGraph(0x1000, 2, _ => kill), Is.EqualTo(Effect.UnreadKilled));
        var read = Function(0x1000, 0x94000000, 0xAA0203E8, 0x52800022, 0xD65F03C0);
        Assert.That(AnalyzeGraph(0x1000, 2, _ => read), Is.EqualTo(Effect.Unknown));
    }

    [TestCase(11, Effect.UnreadPreserved)] [TestCase(12, Effect.Unknown)]
    public void DepthLimitsFailClosedEvenForOtherwisePreservingChains(int calls, Effect expected)
    {
        Assert.That(AnalyzeGraph(0x1000, 2, address => address == (ulong)(0x1000 + calls * 0x40)
            ? Function(address, 0xD65F03C0) : Function(address, 0x94000010, 0xD65F03C0)), Is.EqualTo(expected));
    }

    [Test]
    public void RecursiveProofsAreIndependentOfPreviousQueryOrder()
    {
        var bodies = new Dictionary<ulong, FunctionBody>
        {
            [0x1000] = Function(0x1000, 0x94000010, 0xAA0203E8, 0xD65F03C0),
            [0x1040] = Function(0x1040, 0x97FFFFF0, 0xD503201F, 0xD65F03C0),
        };
        FunctionBody? Load(ulong address) => bodies.GetValueOrDefault(address);
        for (var i = 0; i < 2; i++)
        {
            Assert.That(AnalyzeGraph(0x1000, 2, Load), Is.EqualTo(Effect.Unknown));
            Assert.That(AnalyzeGraph(0x1040, 2, Load), Is.EqualTo(Effect.Unknown));
        }
    }

    [TestCase(-1, Effect.UnreadPreserved)] // unreachable unrelated BR after all returns
    [TestCase(1, Effect.UnreadPreserved)] // entry at the W definition re-proves the whole guard
    [TestCase(2, Effect.Unknown)] // skips the W definition needed by the X-address index
    [TestCase(4, Effect.Unknown)] // skips compare and range check
    [TestCase(7, Effect.Unknown)] // skips entry load as well
    [TestCase(9, Effect.Unknown)] // directly to BR
    [TestCase(13, Effect.Unknown)] // a genuinely reachable unknown indirect transfer
    public void JumpProofsUseTheActualArrivalFragmentRatherThanTheWholeEstimatedRange(int destination, Effect expected)
    {
        var body = GuardedTable();
        if (destination >= 0) body[0] = Decode(0xB5000003U | (uint)destination << 5)[0]; // CBNZ X3
        Assert.That(Analyze(body, 2, jumpTargets: (entry, branch) => ProveFragment(body, entry, branch, [0x1028, 0x102C, 0x1030])), Is.EqualTo(expected));
    }

    [TestCase(1, Effect.UnreadPreserved)]
    [TestCase(2, Effect.Unknown)]
    [TestCase(3, Effect.Unknown)]
    [TestCase(5, Effect.Unknown)]
    public void ASecondArrivalAtTheSameJumpCannotReuseTheFirstArrivalsGuard(int destination, Effect expected)
    {
        var body = GuardedTable();
        body[13] = Disassembler.Disassemble(BitConverter.GetBytes(0x14000000U | unchecked((uint)(destination - 13)) & 0x3FFFFFF), 0x1034).Single();
        var arrivals = new HashSet<int>();
        var result = Analyze(body, 2, jumpTargets: (entry, branch) =>
        {
            arrivals.Add(entry);
            return ProveFragment(body, entry, branch, [0x1028, 0x102C, 0x1034]);
        });
        Assert.That(result, Is.EqualTo(expected));
        Assert.That(arrivals, Does.Contain(0));
        Assert.That(arrivals, Does.Contain(destination));
    }

    private static IReadOnlyList<ulong>? ProveFragment(List<Arm64Instruction> body, int entry, int branch, ulong[] targets)
    {
        if (branch != 9) return null;
        var fragment = body.GetRange(entry, branch - entry + 1);
        return Arm64JumpTableBounds.IsProven(fragment, branch - entry, 2 - entry, 3 - entry, 6 - entry, 8 - entry, 3, 0x2000, 0x1028)
            ? targets : null;
    }

    private static List<Arm64Instruction> GuardedTable()
    {
        uint Adr(uint register, uint pc, uint address)
        {
            var displacement = address - pc;
            return 0x10000000U | ((displacement & 3) << 29) | (((displacement >> 2) & 0x7FFFF) << 5) | register;
        }
        return Decode(0xD503201F, 0x51000421, 0x7100083F, 0x54000128,
            Adr(8, 0x1010, 0x2000), 0xAA0103E9, 0x3869690A, Adr(11, 0x101C, 0x1028),
            0x8B0A096B, 0xD61F0160, 0xD65F03C0, 0xD65F03C0, 0xD65F03C0, 0xD61F01E0);
    }

    [TestCase(0x9BC47C62U, Arm64Mnemonic.UMULH, Effect.UnreadKilled)] // UMULH X2,X3,X4
    [TestCase(0x9B447C62U, Arm64Mnemonic.SMULH, Effect.UnreadKilled)]
    [TestCase(0x9BC47C43U, Arm64Mnemonic.UMULH, Effect.Unknown)] // UMULH X3,X2,X4
    [TestCase(0x9B447C43U, Arm64Mnemonic.SMULH, Effect.Unknown)]
    [TestCase(0x9BC27C83U, Arm64Mnemonic.UMULH, Effect.Unknown)] // UMULH X3,X4,X2
    [TestCase(0x9B427C83U, Arm64Mnemonic.SMULH, Effect.Unknown)]
    public void HighHalfMultiplicationWritesOnlyItsDestinationAndReadsBothFullWidthOperands(uint word, Arm64Mnemonic mnemonic, Effect expected)
    {
        var body = Decode(word, 0xD65F03C0);
        Assert.That(body[0].Mnemonic, Is.EqualTo(mnemonic));
        Assert.That(Analyze(body, 2), Is.EqualTo(expected));
    }

    [TestCase(0x2A2303E2U, Arm64Mnemonic.ORN, Effect.UnreadKilled)] // MVN W2,W3 before alias rewriting
    [TestCase(0x2A2203E3U, Arm64Mnemonic.ORN, Effect.Unknown)]
    [TestCase(0xCA2303E2U, Arm64Mnemonic.EON, Effect.UnreadKilled)]
    [TestCase(0xCA2203E3U, Arm64Mnemonic.EON, Effect.Unknown)]
    [TestCase(0xCB0303E2U, Arm64Mnemonic.SUB, Effect.UnreadKilled)] // NEG X2,X3
    [TestCase(0xCB0203E3U, Arm64Mnemonic.SUB, Effect.Unknown)]
    public void UnaliasedLogicalComplementsAndNegationKeepTheirActualOperandRoles(uint word, Arm64Mnemonic mnemonic, Effect expected)
    {
        var body = Disassembler.Disassemble(new[] { word, 0xD65F03C0U }.SelectMany(BitConverter.GetBytes).ToArray(), 0x1000,
            new Disassembler.Options(true, true, false)).ToList();
        Assert.That(body[0].Mnemonic, Is.EqualTo(mnemonic));
        Assert.That(Analyze(body, 2), Is.EqualTo(expected));
    }
}
