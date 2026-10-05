using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class ExceptionRuntimeProofTests
{
    [TestCase(false)] [TestCase(true)]
    public void ResolvesMultipleCallAndTailWrappersAndPublishesProvenSuffixes(bool stripped)
    {
        const ulong end=0xD000;
        IReadOnlyList<Arm64Instruction> Read(ulong at) => at == end ? []
            : Decode((at/0x1000)%2==0 ? [0x14000400U] : [0xf81f0ffeU,0x940003ffU],at);
        var proofs=new Dictionary<ulong,ExceptionRuntimeProof>();var nativeChecks=new List<ulong>();
        var proof=Arm64ExceptionRuntimeProof.Describe(0x1000,Read,
            at=>!stripped&&at==end?"_Unwind_Resume":null,
            at=>{nativeChecks.Add(at);return stripped&&at==end;},p=>proofs.Add(p.Entry,p));
        Assert.That(proof,Is.Not.Null);
        Assert.That(proof!.Operation,Is.EqualTo(NativeExceptionOperation.ResumeUnwind));
        Assert.That(proofs.Count,Is.EqualTo(13));
        Assert.That(proofs[0x2000].EvidenceAddresses[0],Is.EqualTo(0x2000UL));
        Assert.That(proofs[0x2000].EvidenceAddresses[^1],Is.EqualTo(end));
        Assert.That(nativeChecks,Is.EqualTo(stripped?new[]{end}:Array.Empty<ulong>()));
    }

    [TestCase("__cxa_end_catch")] [TestCase("__cxa_rethrow")] [TestCase(null)]
    public void CallWrapperRequiresResumeAndNeverPublishesFailedChains(string? symbol)
    {
        var published=0;
        var proof=Arm64ExceptionRuntimeProof.Describe(0x1000,
            at=>at==0x1000?Decode([0xf81f0ffe,0x940003ff]):[],
            at=>at==0x2000?symbol:null,publish:_=>published++);
        Assert.That(proof,Is.Null);Assert.That(published,Is.Zero);
    }

    [TestCase(0xb4000040U)] // conditional path: ordinary function, not an ABI wrapper
    [TestCase(0xaa0103e0U)] // substitutes the exception argument
    [TestCase(0xf9000001U)] // observable store through the exception argument
    public void RejectsNontransparentWrappersEvenWithKnownResumeTarget(uint prefix)
    {
        Assert.That(Arm64ExceptionRuntimeProof.Describe(0x1000,
            _=>Decode([prefix,0x140003ff]),at=>at==0x2000?"_Unwind_Resume":null),Is.Null);
    }

    [Test] public void CyclesAndExcessiveDepthFailWithoutPublishingPartialProofs()
    {
        var published=0;
        Assert.That(Arm64ExceptionRuntimeProof.Describe(0x1000,
            at=>Decode([0xf81f0ffe,0x97ffffff],at),_=>null,publish:_=>published++),Is.Null);
        Assert.That(Arm64ExceptionRuntimeProof.Describe(0x1000,
            at=>Decode([0x14000400],at),_=>null,publish:_=>published++),Is.Null);
        Assert.That(published,Is.Zero);
    }

    private static uint[] Body() => [0xf81f0ffe, 0x940003ff, 0x940007fe];
    private static List<Arm64Instruction> Decode(uint[] code, ulong at = 0x1000)
        => Disassembler.Disassemble(code.SelectMany(BitConverter.GetBytes).ToArray(), at, new(true, true, false)).ToList();
    private static string? Name(ulong at) => at switch
    { 0x2000 => "__cxa_begin_catch", 0x3000 => "_ZSt9terminatev", _ => null };
    private static ExceptionRuntimeProof? Prove(uint[] words)
        => Arm64ExceptionRuntimeProof.Describe(0x1000, _ => Decode(words), Name);

    [Test] public void RecordsTheBeginCatchEffectBeforeTermination()
    {
        var proof = Prove(Body());
        Assert.That(proof, Is.Not.Null);
        Assert.That(proof!.Operation, Is.EqualTo(NativeExceptionOperation.BeginCatchAndTerminate));
        Assert.That(proof.DoesNotReturn, Is.True);
        Assert.That(proof.EvidenceAddresses, Is.EqualTo(new ulong[] {0x1000,0x1004,0x1008,0x2000,0x3000}));
    }

    [TestCase("__cxa_begin_catch", "BeginCatch", false)]
    [TestCase("__cxa_end_catch", "EndCatch", false)]
    [TestCase("_Unwind_Resume", "ResumeUnwind", true)]
    [TestCase("_ZSt9terminatev", "Terminate", true)]
    public void RecognizesOnlyExactRuntimeSymbolContracts(string symbol, string operation, bool terminal)
    {
        var proof = Arm64ExceptionRuntimeProof.Describe(0x1000,
            _ => throw new Exception("Imported ABI contracts must not scan adjoining functions"), _ => symbol);
        Assert.That(proof!.Operation.ToString(), Is.EqualTo(operation));
        Assert.That(proof.DoesNotReturn, Is.EqualTo(terminal));
    }

    [TestCase(0, 0xb81f0ffeU)] // truncated LR save
    [TestCase(0, 0xf81f0fe0U)] // extra memory side effect saves argument instead
    [TestCase(0, 0xf80107feU)] // post-index changes original SP before save
    [TestCase(1, 0x940007ffU)] // terminate instead of begin_catch
    [TestCase(1, 0xaa0103e0U)] // replaces original exception
    [TestCase(2, 0x940003feU)] // second call returns instead of terminating
    [TestCase(2, 0xd65f03c0U)] // return
    [TestCase(2, 0xd63f0100U)] // unknown indirect target
    public void RejectsChangedArgumentsMemoryOrCallees(int position, uint instruction)
    {
        var body = Body(); body[position] = instruction;
        Assert.That(Prove(body), Is.Null);
    }

    [Test] public void RequiresCompleteBodiesAndIndependentCalleeIdentities()
    {
        Assert.That(Prove(Body()[..2]), Is.Null);
        Assert.That(Prove([..Body(),0xd65f03c0]), Is.Null);
        Assert.That(Arm64ExceptionRuntimeProof.Describe(0x1000, _ => Decode(Body()), _ => null), Is.Null);
        Assert.That(Arm64ExceptionRuntimeProof.Describe(0x1000, _ => Decode(Body(), 0x1004), Name), Is.Null);
        Assert.That(Arm64ExceptionRuntimeProof.Describe(0x1000, _ => [], _ => "fake_Unwind_Resume"), Is.Null);
    }

    [Test] public void FollowsOnlyCompleteArgumentPreservingBranches()
    {
        IReadOnlyList<Arm64Instruction> Read(ulong at) => at == 0x800 ? Decode([0x14000200], at) : Decode(Body());
        var proof = Arm64ExceptionRuntimeProof.Describe(0x800, Read, Name);
        Assert.That(proof!.Entry, Is.EqualTo(0x800UL));
        Assert.That(proof.Operation, Is.EqualTo(NativeExceptionOperation.BeginCatchAndTerminate));
        Assert.That(Arm64ExceptionRuntimeProof.Describe(0x800, at => Decode([0x14000000], at), Name), Is.Null);
        Assert.That(Arm64ExceptionRuntimeProof.Describe(0x800, at => Decode([0xaa0103e0,0x140001ff], at), Name), Is.Null);
    }
}
