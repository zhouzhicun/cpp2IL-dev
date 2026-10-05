using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Tests.Isil;

public class Arm64NoReturnProofTests
{
    private const ulong Terminal = 0x2000;
    private static uint Branch(ulong source, ulong target, bool link = false) =>
        (link ? 0x94000000U : 0x14000000U) | (uint)(((long)target - (long)source) / 4 & 0x3FFFFFF);

    private static Arm64NoReturnProof Proof(Dictionary<ulong, uint[]> functions, int budget = 8192)
    {
        var instructions = functions.SelectMany(kv => Disassembler.Disassemble(
                kv.Value.SelectMany(BitConverter.GetBytes).ToArray(), kv.Key).ToList())
            .ToDictionary(i => i.Address);
        return new(address => instructions.TryGetValue(address, out var i) ? i : null,
            entry => functions.TryGetValue(entry, out var words) ? entry + (ulong)words.Length * 4 : null,
            entry => entry == Terminal, budget);
    }

    [Test]
    public void MetadataInitializerWithNestedReturningCallIsNotTerminal()
    {
        // BL wrapper; DMB ISH; RET. Wrapper tail-calls a function with a conditional normal return.
        var proof = Proof(new() {
            [0x1000] = [Branch(0x1000,0x1100,true),0xD5033BBFU,0xD65F03C0U],
            [0x1100] = [Branch(0x1100,0x1200)],
            [0x1200] = [0x36000040U,Branch(0x1204,Terminal,true),0xD65F03C0U]
        });
        Assert.That(proof.Proves(0x1000), Is.False);
        Assert.That(proof.Proves(0x1100), Is.False);
    }

    [TestCase(0x54000040U)] // B.EQ +8
    [TestCase(0xB4000040U)] // CBZ X0,+8
    [TestCase(0xB5000040U)] // CBNZ X0,+8
    [TestCase(0x36000040U)] // TBZ W0,#0,+8
    [TestCase(0x37000040U)] // TBNZ W0,#0,+8
    public void OneReturningArmVetoesTerminalClassification(uint branch)
    {
        var proof = Proof(new() { [0x1000] = [branch, Branch(0x1004,Terminal,true),0xD65F03C0U] });
        Assert.That(proof.Proves(0x1000), Is.False);
    }

    [Test]
    public void GenuineThrowWrapperStopsBeforeUnreachableReturn()
    {
        var proof = Proof(new() {
            [0x1000] = [Branch(0x1000,0x1100,true),0xD65F03C0U],
            [0x1100] = [Branch(0x1100,Terminal)]
        });
        Assert.That(proof.Proves(0x1000), Is.True);
        Assert.That(proof.Proves(0x1100), Is.True);
    }

    [TestCase(false)] [TestCase(true)]
    public void IndependentlyProvedCalleesAreRetainedEvenIfTheCandidateCanReturn(bool returningArm)
    {
        var proof=Proof(new()
        {
            [0x1000]=[returningArm?0xb4000040U:0xd503201fU,Branch(0x1004,0x1100,true),0xd65f03c0U],
            [0x1100]=[Branch(0x1100,0x1200)],
            [0x1200]=[Branch(0x1200,Terminal,true)]
        });
        Assert.That(proof.Proves(0x1000),Is.EqualTo(!returningArm));
        Assert.That(proof.ProvenEntries.Contains(0x1100UL),Is.True);
        Assert.That(proof.ProvenEntries.Contains(0x1200UL),Is.True);
        Assert.That(proof.ProvenEntries.Contains(0x1000UL),Is.EqualTo(!returningArm));
        Assert.That(proof.ProvenEntries.Contains(0x1008UL),Is.False);
    }

    [Test]
    public void ReturningCallBeforeThrowDoesNotInvalidateTerminalCaller()
    {
        var proof = Proof(new() {
            [0x1000] = [Branch(0x1000,0x1100,true),Branch(0x1004,Terminal,true)],
            [0x1100] = [0xD65F03C0U]
        });
        Assert.That(proof.Proves(0x1000), Is.True);
        Assert.That(proof.Proves(0x1100), Is.False);
    }

    [TestCase(0xD65F03C0U)] // RET
    [TestCase(0xD65F0BFFU)] // RETAA
    [TestCase(0xD65F0FFFU)] // RETAB
    [TestCase(0xD61F0100U)] // unknown BR X8
    [TestCase(0xD503201FU)] // NOP falling outside independently supplied range
    [TestCase(0xD4200000U)] // BRK: debugger/signal behaviour is unknown
    public void UnknownOrReturningExitCannotBorrowAdjacentThrow(uint operation)
    {
        var proof = Proof(new() {
            [0x1000] = [operation], [0x1004] = [Branch(0x1004,Terminal,true)]
        });
        Assert.That(proof.Proves(0x1000), Is.False);
    }

    [Test]
    public void RecursiveCandidatesCannotProveEachOther()
    {
        var proof = Proof(new() {
            [0x1000] = [Branch(0x1000,0x1100)], [0x1100] = [Branch(0x1100,0x1000)]
        });
        Assert.That(proof.Proves(0x1000), Is.False);
        Assert.That(proof.Proves(0x1100), Is.False);
    }

    [Test]
    public void BudgetExhaustionIsNotTerminalEvidence()
    {
        var proof = Proof(new() { [0x1000] = [0xD503201FU,Branch(0x1004,Terminal,true)] },1);
        Assert.That(proof.Proves(0x1000), Is.False);
    }

    [Test]
    public void MissingOrAmbiguousExtentCannotProveTerminalBehaviour()
    {
        var proof = new Arm64NoReturnProof(_ => throw new Exception("must not read without extent"),
            _ => null, _ => false);
        Assert.That(proof.Proves(0x1000), Is.False);
    }
}
