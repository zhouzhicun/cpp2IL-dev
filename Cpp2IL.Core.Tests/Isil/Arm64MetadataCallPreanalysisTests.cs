using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;

namespace Cpp2IL.Core.Tests.Isil;

public class Arm64MetadataCallPreanalysisTests
{
    private ApplicationAnalysisContext _app = null!;
    private MethodAnalysisContext _target = null!;
    private IOperand _info = null!;
    [OneTimeSetUp] public void Load()
    {
        _app = TestGameLoader.LoadSimple2019Game();
        _target = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType,"Arbitrary",_app.SystemTypes.SystemInt32Type,MethodAttributes.Static,[]);
        _info = new RuntimeMethodInfoAnalysisContext(_target,_app.Assemblies.First());
    }
    private Dictionary<ulong,MethodAnalysisContext> Find(uint[] words) => Arm64MetadataCallPreanalysis.Find(
        Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),0x1000).ToList(),
        new() { [Arm64Register.X1] = _info }, (source,offset) => ReferenceEquals(source,_info) && offset==8 ? _target : null);

    [TestCase(0xD63F0100U)] [TestCase(0xD61F0100U)]
    public void KnownMetadataPointerDeterminesIndirectAndTailCall(uint transfer)
    {
        Assert.That(Find([0xF9400428U,transfer])[0x1004],Is.SameAs(_target)); // LDR X8,[X1,#8]
    }

    [Test]
    public void PreservesCalleeSavedMetadataAcrossCallsAndAgreeingBranches()
    {
        // MOV X19,X1; CBZ X0,join; BL external; join:LDR X8,[X19,#8]; BLR X8
        Assert.That(Find([0xAA0103F3U,0xB4000040U,0x94000080U,0xF9400668U,0xD63F0100U])[0x1010],Is.SameAs(_target));
    }

    [TestCase(0x2A0003F3U)] // W19 write clears the complete pointer
    [TestCase(0xA9404FE0U)] // LDP X0,X19,[SP]
    [TestCase(0xF8408673U)] // post-index load writes X19
    [TestCase(0x91000673U)] // arithmetic is not a metadata identity copy
    public void OneDisagreeingPredecessorDropsTheFact(uint overwrite)
    {
        Assert.That(Find([0xAA0103F3U,0xB4000040U,overwrite,0xF9400668U,0xD63F0100U]),Is.Empty);
    }

    [Test]
    public void CallerSavedMetadataDoesNotSurviveUnrelatedCall()
    {
        Assert.That(Find([0x94000080U,0xF9400428U,0xD63F0100U]),Is.Empty);
    }

    [TestCase(0x1A9B0763U)] // CINC W3,W27,NE
    [TestCase(0x9A810008U)] // CSEL X8,X0,X1,EQ
    [TestCase(0x9B1C2128U)] // MADD X8,X9,X28,X8
    [TestCase(0x9B1CA128U)] // MSUB X8,X9,X28,X8
    public void PureRegisterOperationsPreserveUnchangedMetadataAcrossALoop(uint operation)
    {
        // Metadata is held in X19, independently of condition flags and arithmetic destination.
        Assert.That(Find([0xAA0103F3U,operation,0xB5FFFFE0U,0xF9400668U,0xD63F0100U])[0x1010],Is.SameAs(_target));
    }

    [TestCase(0x1A9B0763U)] [TestCase(0x9A810008U)]
    [TestCase(0x9B1C2128U)] [TestCase(0x9B1CA128U)]
    public void ConditionalAndMultiplyDestinationsKillMetadataEvenWhenOnlyTheWordIsWritten(uint operation)
    {
        var writing19 = (operation & ~31U) | 19U;
        Assert.That(Find([0xAA0103F3U,0xB4000040U,writing19,0xF9400668U,0xD63F0100U]),Is.Empty);
    }

    [Test]
    public void LoopBackedgeParticipatesInTheAgreement()
    {
        uint[] words=[0xAA0103F3U,0xF9400668U,0xD63F0100U,0x2A0003F3U,0xB5FFFFA0U,0xD65F03C0U];
        Assert.That(Find(words),Is.Empty); // backedge to LDR, after W19 overwrite
        words[3]=0xD503201FU;
        Assert.That(Find(words)[0x1008],Is.SameAs(_target));
    }

    [TestCase(0xB9400428U)] // four-byte load cannot produce a metadata pointer
    [TestCase(0xF9400828U)] // unrelated offset
    [TestCase(0xF8408428U)] // post-index load
    [TestCase(0xF8626828U)] // indexed load
    public void LoadNeedsPointerWidthAndExactMetadataOffset(uint load)
    {
        Assert.That(Find([load,0xD63F0100U]),Is.Empty);
    }

    [Test]
    public void UnknownIndirectBranchCanInvalidateAnOtherwiseKnownCall()
    {
        Assert.That(Find([0xAA0103F3U,0xB4000060U,0xD61F0120U,0xD503201FU,0xF9400668U,0xD63F0100U]),Is.Empty);
    }

    [TestCase(false)] [TestCase(true)]
    public void OnlyProvenNoReturnCallsRemoveTheFallthroughPredecessor(bool noReturn)
    {
        // CBZ X0,pad; MOV X19,X1; B join; NOP; pad:BL external; B join; join:LDR X8,[X19,#8]; BLR X8
        uint[] words = [0xB4000080U, 0xAA0103F3U, 0x14000004U, 0xD503201FU, 0x94000100U, 0x14000001U,
            0xF9400668U, 0xD63F0100U, 0xD65F03C0U];
        var body = Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), 0x1000).ToList();
        var calls = Arm64MetadataCallPreanalysis.Find(body, new() { [Arm64Register.X1] = _info },
            (source, offset) => ReferenceEquals(source, _info) && offset == 8 ? _target : null,
            address => noReturn && address == 0x1410);
        if (noReturn) Assert.That(calls[0x101C], Is.SameAs(_target));
        else Assert.That(calls, Is.Empty, "a returning call leaves a path where X19 was never assigned metadata");
    }

    [TestCase(0UL)] [TestCase(0x20000UL)]
    public void EarlyMetadataCallUsesTheSuppliedFrameReturnBufferBeforeSsa(ulong nativeAddress)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","LargeResult",_app.SystemTypes.SystemValueTypeType,TypeAttributes.Public|TypeAttributes.SequentialLayout);
        for(var i=0;i<3;i++)owner.InjectFieldContext("Part"+i,_app.SystemTypes.SystemInt64Type,FieldAttributes.Public);
        var type=new GenericInstanceTypeAnalysisContext(owner,[]);
        var method=new NativeMethod(owner,type,nativeAddress);
        uint[] words=[0x910043E8U,0xF9400409U,0xD63F0120U]; // X8=SP+16; X9=[entry MethodInfo X0+8]; BLR X9
        var body=Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),0x1000).ToList();
        List<Instruction> lifted=[];var set=new NewArmV8InstructionSet();
        for(var i=0;i<body.Count;i++)set.ConvertInstructionStatement(body[i],body,i,lifted,[],method);
        var call=lifted.Single(i=>i.IsCall);var store=lifted.Single(i=>i.AggregateStoreSize==24);
        Assert.That(call.PreResolvedMethod,Is.SameAs(method));
        Assert.That(store.Operands[1],Is.EqualTo(call.Destination));
        method.ControlFlowGraph=new ISILControlFlowGraph([..lifted,new(100,OpCode.Return)]);
        StackAnalyzer.Analyze(method);FramePointerDereference.Run(method);
        Assert.That(store.Operands[0],Is.TypeOf<Register>());
        Assert.That(((Register)store.Operands[0]).Name,Is.EqualTo("stack_10"));
        SsaForm.Build(method.ControlFlowGraph,new DominatorInfo(method.ControlFlowGraph));
        Assert.That(((Register)store.Operands[0]).Version,Is.GreaterThanOrEqualTo(0));
    }

    private sealed class NativeMethod(TypeAnalysisContext parent,TypeAnalysisContext result,ulong address)
        : InjectedMethodAnalysisContext(parent,"ArbitraryReturn",result,MethodAttributes.Static,[])
    { public override ulong UnderlyingPointer=>address; }
}
