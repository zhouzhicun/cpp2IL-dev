using System;
using System.Collections.Generic;
using System.Linq;
using System.IO;
using System.Text.Json;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Tests.Analysis;

public class TransparentFinallyTests
{
    [TestCase(false)] [TestCase(true)]
    public void CompleteNativeFixtureRequiresEveryCleanupToBeEmpty(bool sideEffect)
    {
        using var fixture=JsonDocument.Parse(File.ReadAllText(Path.Combine(TestContext.CurrentContext.TestDirectory,"Fixtures","transparent-finally.json")));
        var frame=JsonSerializer.Deserialize<ElfUnwindIndex.Frame>(fixture.RootElement.GetProperty("frame").GetRawText())!;
        var bytes=Convert.FromHexString(fixture.RootElement.GetProperty("rawHex").GetString()!);
        var code=Disassembler.Disassemble(bytes,frame.Start,new(true,true,false)).ToList();
        uint Word(ulong a)=>BitConverter.ToUInt32(bytes,(int)(a-frame.Start));
        var uses=frame.CallSites.Where(s=>s.LandingPad!=0 && s.End<=0xA33454)
            .SelectMany(s=>code.Where(i=>i.Address>=s.Start && i.Address<s.End).Select(i=>i.Address)).ToArray();
        var captured=Arm64TransparentFinally.ConstantCapture(code,uses,Arm64Register.X21,
            slot=>slot==0x1638648 ? 0x16993D8UL : null);
        Assert.That(captured,Is.EqualTo(0x16993D8UL));
        var proof=Arm64TransparentFinally.Describe(code,frame,
            at=>at switch {0x1598780=>"__cxa_begin_catch",0x1598790=>"__cxa_end_catch",_=>null},
            (at,type)=>at==0x9097C0 && type==0x159E9C8,at=>at==0x831F5C,
            at=>!sideEffect && at==0xE522E4,r=>r==Arm64Register.X21 ? captured : null,
            at=>at==0x16993D8,Word,resume:at=>at==0x9ED258);
        Assert.That(proof!=null,Is.EqualTo(!sideEffect));
    }

    private static ulong At(int index) => 0x1000UL + (ulong)index * 4;
    private static uint Bl(int index, uint target) => 0x94000000U | ((target - (uint)At(index)) >> 2 & 0x3ffffff);
    private static uint Cb(int from, int to, bool nonzero) => (nonzero ? 0xb5000000U : 0xb4000000U) | ((uint)(to-from) & 0x7ffff) << 5 | 19;
    private static uint[] Body() =>
    [
        0x90000057, 0xf94002f7, Bl(2,0x2000), 0xf94002e1, 0x910083e0, Bl(5,0x3000), 0xd65f03c0,
        0x7100043f, 0xaa0003f5, 0x54000161, 0xaa1503e0, Bl(11,0x4000), 0xf9400013, Bl(13,0x5000),
        0xf94002e1, 0x910083e0, Bl(16,0x3000), Cb(17,6,false), 0xaa1303e0, Bl(19,0x6000),
        0xaa1f03f3, 0x14000002, 0xaa0003f5, 0xf94002e1, 0x910083e0, Bl(25,0x3000),
        Cb(26,29,true), 0xaa1503e0, Bl(28,0x7000), 0xaa1303e0, Bl(30,0x6000), Bl(31,0x8000)
    ];
    private static ElfUnwindIndex.Frame Frame() => new(0, At(0), At(32), 0xb000,
        [new(At(2),At(3),At(7),3),new(At(13),At(14),At(22),0),new(At(24),At(26),At(31),5),new(At(29),At(31),At(31),5)],null)
    {
        ActionChains = new Dictionary<ulong,IReadOnlyList<ElfUnwindIndex.ExceptionAction>>
        { [3]=[new(0,1,0,0x9000),new(0,0,0,null)], [5]=[new(0,2,0,0)] }
    };
    private static List<Arm64Instruction> Decode(uint[] words)
        => Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),At(0),new(true,true,false)).ToList();
    private static TransparentFinallyProof? Prove(uint[] words, ElfUnwindIndex.Frame? frame = null, bool empty = true,
        bool metadata = true, bool resume = true, bool terminate = true)
        => Arm64TransparentFinally.Describe(Decode(words),frame ?? Frame(),
            a => a switch { 0x4000=>"__cxa_begin_catch",0x5000=>"__cxa_end_catch",0x7000 when resume=>"_Unwind_Resume",_=>null },
            (a,t)=>a==0x6000 && t==0x9000,a=>terminate && a==0x8000,a=>empty && a==0x3000,
            r=>r==Arm64Register.X23 ? 0xa000UL : null,a=>metadata && a==0xa000,a=>words[(a-At(0))/4]);

    [Test] public void ProvesManagedAndForeignPathsAndSecondaryCleanup()
    {
        var proof=Prove(Body()); Assert.That(proof,Is.Not.Null);
        Assert.That(proof!.LandingPads,Is.EqualTo(new[]{At(7)}));
        Assert.That(proof.EmptyCalls,Is.EqualTo(new[]{At(16),At(25)}));
    }

    [TestCase(false)] [TestCase(true)]
    public void EntryCaptureUsesThrowingCallsInsteadOfRegisterPreparation(bool indirect)
    {
        uint[] words=[0x90000057,0xf94002f7,0xd503201f,indirect ? 0xd63f0100U : Bl(3,0x2000),
            0xd65f03c0,0xd65f03c0];
        var code=Decode(words);
        var region=new ElfUnwindIndex.CallSite(At(0),At(4),At(5),0);
        var graph=NativeExceptionRegionGraph.Describe(new(0,At(0),At(words.Length),0,[region],null),null,code,
            new Dictionary<ulong,NativeExceptionCall>());
        var uses=Arm64TransparentFinally.CaptureUses(code,[region],graph);
        Assert.That(uses,Is.EqualTo(new[]{At(3)}));
        Assert.That(Arm64TransparentFinally.ConstantCapture(code,uses,Arm64Register.X23,_=>0xa000,graph),Is.EqualTo(0xa000UL));
        Assert.That(Arm64TransparentFinally.ConstantCapture(code,Arm64TransparentFinally.CaptureUses(code,[region],null),
            Arm64Register.X23,_=>0xa000),Is.Null,"without the graph every location remains an obligation");
    }

    [Test] public void EveryCallAtASharedEntryMustAgreeIncludingTruncation()
    {
        uint[] words=[0x90000057,0xf94002f7,Bl(2,0x2000),0x2a0003f7,Bl(4,0x2000),0xd65f03c0,0xd65f03c0];
        var code=Decode(words);
        var regions=new[]{new ElfUnwindIndex.CallSite(At(0),At(3),At(6),0),new ElfUnwindIndex.CallSite(At(3),At(5),At(6),0)};
        var graph=NativeExceptionRegionGraph.Describe(new(0,At(0),At(words.Length),0,regions,null),null,code,
            new Dictionary<ulong,NativeExceptionCall>());
        var uses=Arm64TransparentFinally.CaptureUses(code,regions,graph);
        Assert.That(uses,Is.EqualTo(new[]{At(2),At(4)}));
        Assert.That(Arm64TransparentFinally.ConstantCapture(code,uses,Arm64Register.X23,_=>0xa000,graph),Is.Null);
    }

    [Test] public void SecondaryCleanupKeepsItsOwnPrimaryEntryInputs()
    {
        var first=Body(); var second=(uint[])first.Clone();
        var decoded=Decode(first);
        for(var n=0;n<second.Length;n++)
            if(decoded[n].Mnemonic==Arm64Mnemonic.BL) second[n]=Bl(n+32,(uint)decoded[n].BranchTarget);
        var words=first.Concat(second).ToArray();
        var original=Frame();
        var frame=original with {End=At(words.Length),CallSites=[..original.CallSites,
            ..original.CallSites.Select(r=>r with {Start=r.Start+128,End=r.End+128,LandingPad=r.LandingPad+128})]};
        var inputs=new List<ulong>(); var reads=new List<ulong>();
        var proof=Arm64TransparentFinally.Describe(Decode(words),frame,
            a=>a switch {0x4000=>"__cxa_begin_catch",0x5000=>"__cxa_end_catch",0x7000=>"_Unwind_Resume",_=>null},
            (a,t)=>a==0x6000 && t==0x9000,a=>a==0x8000,a=>a==0x3000,_=>null,
            a=>{reads.Add(a);return a is 0xa000 or 0xb000;},a=>words[(a-At(0))/4],
            entryInputs:regions=>
            {
                Assert.That(regions.Count,Is.EqualTo(1));
                inputs.Add(regions[0].LandingPad);
                var value=regions[0].LandingPad==At(7)?0xa000UL:0xb000UL;
                return new(r=>r==Arm64Register.X23?value:null);
            });
        Assert.That(proof,Is.Not.Null);
        Assert.That(inputs,Is.EqualTo(new[]{At(7),At(39)}));
        Assert.That(reads,Is.EqualTo(new ulong[]{0xa000,0xa000,0xb000,0xb000,0xa000,0xb000}),
            "secondary cleanup must retain the originating entry context");
    }

    [TestCase(false)] [TestCase(true)]
    public void ProtectedCallAfterTheHandlerUsesTheSameActionContract(bool sideEffect)
    {
        var words=Body().Concat(new[]{Bl(32,0x2000),0xd65f03c0U}).ToArray();
        words[2]=0x1400001e; // normal entry jumps over all handlers to index 32
        if(sideEffect) words[14]=0xf90002e1;
        var frame=Frame() with {End=At(words.Length),CallSites=[..Frame().CallSites.Skip(1),new(At(32),At(33),At(7),3)]};
        var proof=Prove(words,frame);
        Assert.That(proof,sideEffect ? Is.Null : Is.Not.Null);
        if(proof!=null) Assert.That(proof.ProtectedRegions,Is.EqualTo(new[]{frame.CallSites[^1]}));
    }

    [TestCase(2,true)] [TestCase(3,false)]
    public void SelectorComesFromTheActionTableAndMustMatchNativeDispatch(int nativeSelector,bool expected)
    {
        var words=Body(); words[7]=0x7100003fU | (uint)nativeSelector<<10;
        var frame=Frame() with {ActionChains=new Dictionary<ulong,IReadOnlyList<ElfUnwindIndex.ExceptionAction>>
            { [3]=[new(0,2,0,0x9000),new(0,0,0,null)], [5]=[new(0,3,0,0)] }};
        Assert.That(Prove(words,frame)!=null,Is.EqualTo(expected));
    }

    [Test] public void DifferentSelectorsAtSharedEntryMustEachBeProved()
    {
        var original=Frame();
        var actions=original.ActionChains.ToDictionary(p=>p.Key,p=>p.Value);
        actions[7]=new ElfUnwindIndex.ExceptionAction[]{new(0,2,0,0x9000),new(0,0,0,null)};
        var frame=original with {CallSites=[..original.CallSites,new(At(5),At(6),At(7),7)],ActionChains=actions};
        Assert.That(Prove(Body(),frame),Is.Null,"same landing pad and RTTI do not make different selectors equivalent");
    }

    [TestCase(false)] [TestCase(true)]
    public void UnreachableInterleavedInstructionsDoNotInvalidateConstantCapture(bool reachable)
    {
        uint[] words=[0x90000057,0xf94002f7,reachable ? 0xd503201fU : 0x14000002U,
            0xd53bd057,Bl(4,0x2000),0xd65f03c0]; // MRS X23, TPIDR_EL0 has unmodelled effects
        Assert.That(Arm64TransparentFinally.ConstantCapture(Decode(words),[At(4)],Arm64Register.X23,_=>0xa000UL),
            reachable ? Is.Null : Is.EqualTo(0xa000UL));
    }

    [TestCase(false)] [TestCase(true)]
    public void ExceptionCaptureReusesOnlyCompleteProvenJumpTableEdges(bool complete)
    {
        uint[] words=[0xaa0103f3,0x90000057,0xf94002f7,0xd61f0100,
            Bl(4,0x2000),0xd65f03c0,Bl(6,0x2000),0xd65f03c0];
        var code=Decode(words);
        var graph=NativeExceptionRegionGraph.Describe(new(0,At(0),At(words.Length),0,[],null),null,code,
            new Dictionary<ulong,NativeExceptionCall>(),indirectTargets:_=>complete ? new[]{At(4),At(6)} : null);
        Assert.That(Arm64TransparentFinally.ArgumentCapture(code,[At(4),At(6)],Arm64Register.X1,Arm64Register.X19,graph),Is.EqualTo(complete));
        Assert.That(Arm64TransparentFinally.ConstantCapture(code,[At(4),At(6)],Arm64Register.X23,_=>0xa000UL,graph),
            complete ? Is.EqualTo(0xa000UL) : Is.Null);
    }

    [Test] public void CaptureMustAgreeAcrossEveryResolvedBranch()
    {
        uint[] words=[0xaa0103f3,0xd61f0100,0xd503201f,0x14000002,0x2a0103f3,Bl(5,0x2000),0xd65f03c0];
        var code=Decode(words);
        var graph=NativeExceptionRegionGraph.Describe(new(0,At(0),At(words.Length),0,[],null),null,code,
            new Dictionary<ulong,NativeExceptionCall>(),indirectTargets:_=>new[]{At(2),At(4)});
        Assert.That(graph.IsComplete,Is.True);
        Assert.That(Arm64TransparentFinally.ArgumentCapture(code,[At(5)],Arm64Register.X1,Arm64Register.X19,graph),Is.False);
    }

    [TestCase(false)] [TestCase(true)]
    public void OnlyProvedNoReturnMayExcludeTheClobberingContinuation(bool noReturn)
    {
        uint[] words=[0xaa0103f3,0x90000057,0xf94002f7,0xb40000a0,Bl(4,0x2000),
            0x2a0003f7,0x2a0003f3,0x14000001,Bl(8,0x3000),0xd65f03c0];
        var code=Decode(words);
        var calls=new Dictionary<ulong,NativeExceptionCall>
        { [At(4)]=new(At(4),0x2000,false,noReturn ? NativeExceptionOperation.Throw : null,NativeExceptionRoute.Caller,null) };
        var graph=NativeExceptionRegionGraph.Describe(new(0,At(0),At(words.Length),0,[],null),null,code,calls);
        Assert.That(graph.IsComplete,Is.True);
        Assert.That(Arm64TransparentFinally.ArgumentCapture(code,[At(8)],Arm64Register.X1,Arm64Register.X19,graph),Is.EqualTo(noReturn));
        Assert.That(Arm64TransparentFinally.ConstantCapture(code,[At(8)],Arm64Register.X23,_=>0xa000UL,graph),
            noReturn ? Is.EqualTo(0xa000UL) : Is.Null);
    }

    [TestCase(12,0xb9400013U)] // truncated managed exception
    [TestCase(14,0xf90002e1U)] // observable write instead of metadata read
    [TestCase(14,0xf94006e1U)] // unknown metadata layout, not the proven slot
    [TestCase(18,0xaa1503e0U)] // native wrapper instead of managed exception
    [TestCase(20,0xaa0003f3U)] // pending exception not cleared for foreign unwind
    [TestCase(23,0xf90002e1U)] // write on foreign/secondary path
    [TestCase(27,0xaa1303e0U)] // resume with null instead of original native exception
    [TestCase(29,0xaa1503e0U)] // secondary path rethrows wrong object
    [TestCase(20,0x910003f3U)] // MOV x19, SP is not MOV x19, XZR
    public void RejectsNontransparentOrUnprovedEffects(int index,uint value)
    {
        var words=Body();words[index]=value;Assert.That(Prove(words),Is.Null);
    }

    [Test] public void RequiresEveryHelperAndMetadataReadToBeProved()
    {
        Assert.That(Prove(Body(),empty:false),Is.Null);
        Assert.That(Prove(Body(),metadata:false),Is.Null);
        Assert.That(Prove(Body(),resume:false),Is.Null);
        Assert.That(Prove(Body(),terminate:false),Is.Null);
        Assert.That(Prove(Body(),Frame() with {ActionDataIssue="invalid"}),Is.Null);
        Assert.That(Prove(Body()[..31]),Is.Null);
    }

    [Test] public void CannotHideAnotherHandlerInTheSameFunction()
    {
        var frame=Frame();
        Assert.That(Prove(Body(),frame with {CallSites=[..frame.CallSites,new(At(4),At(5),At(6),0)]}),Is.Null);
    }

    [Test] public void ReadsOnlyAnImmutableCapturedPointer()
    {
        Assert.That(Arm64TransparentFinally.ConstantCapture(Decode(Body()),[At(2)],Arm64Register.X23,
            _=>0xa000UL),Is.EqualTo(0xa000UL));
        Assert.That(Arm64TransparentFinally.ConstantCapture(Decode(Body()),[At(2)],Arm64Register.X23,_=>null),Is.Null);
        Assert.That(Arm64TransparentFinally.ConstantCapture(Decode(Body()),[At(2)],Arm64Register.X0,_=>0xa000UL),Is.Null);
    }

    [TestCase(0x14000003U)] // branch straight to LDR, bypassing ADRP
    [TestCase(0x14000004U)] // branch to protected use, bypassing capture
    public void RejectsBypassedCapture(uint branch)
    {
        uint[] words=[branch,0x90000057,0xd503201f,0xf94002f7,Bl(4,0x2000),0xd65f03c0];
        Assert.That(Arm64TransparentFinally.ConstantCapture(Decode(words),[At(4)],Arm64Register.X23,_=>0xa000UL),Is.Null);
    }

    [TestCase(0x2a0103f7U)] // W alias overwrites pointer
    [TestCase(0xa9405ff6U)] // second destination of LDP is X23
    public void RejectsCaptureClobbers(uint clobber)
    {
        uint[] words=[0x90000057,0xf94002f7,clobber,Bl(3,0x2000),0xd65f03c0];
        Assert.That(Arm64TransparentFinally.ConstantCapture(Decode(words),[At(3)],Arm64Register.X23,_=>0xa000UL),Is.Null);
    }

    [TestCase(false)] [TestCase(true)]
    public void EpilogueRestoreOnlyClobbersPathsThatActuallyReachTheProtectedCall(bool reachesCall)
    {
        uint[] words=[0x90000057,0xf94002f7,0xb4000080,0xa9405ff6,
            reachesCall ? 0x14000002U : 0xd65f03c0U,0xd503201f,Bl(6,0x2000),0xd65f03c0];
        var captured=Arm64TransparentFinally.ConstantCapture(Decode(words),[At(6)],Arm64Register.X23,_=>0xa000UL);
        Assert.That(captured,Is.EqualTo(reachesCall ? (ulong?)null : 0xa000UL));
    }

    [Test] public void RejectsOverlappingAndOutOfRangeExceptionRows()
    {
        var frame=Frame();
        Assert.That(Prove(Body(),frame with {CallSites=[..frame.CallSites,new(At(2),At(4),At(7),3)]}),Is.Null);
        Assert.That(Prove(Body(),frame with {CallSites=[..frame.CallSites,new(At(31),At(33),At(7),3)]}),Is.Null);
        Assert.That(Prove(Body(),frame with {CallSites=[..frame.CallSites,new(At(4),At(5),At(32),3)]}),Is.Null);
    }

    [TestCase(false)] [TestCase(true)]
    public void SharedNormalCleanupStillRequiresTransparentExceptionPath(bool sideEffect)
    {
        var words=Body();
        words[14]=0x14000000U | (unchecked((uint)(3-14))&0x3ffffff); // handler branches back to normal cleanup
        words[6]=0x14000000U | (17U-6U); // same exception decision after cleanup
        if(sideEffect) words[4]=0xf90002e1; // real write cannot disappear
        Assert.That(Prove(words),sideEffect ? Is.Null : Is.Not.Null);
    }

    [Test] public void EarlierRegisterReuseDoesNotInvalidateLaterDominatingCapture()
    {
        uint[] words=[0x90000057,0xf94002f7,0x6f00e400,0x90000057,0xf94006f7,Bl(5,0x2000),0xd65f03c0];
        ulong? Pointer(ulong slot)=>slot+0x10000;
        var original=Arm64TransparentFinally.ConstantCapture(Decode(words),[At(1)],Arm64Register.X23,Pointer);
        Assert.That(original,Is.Null,"ADRP alone does not capture the pointer before its load");
        var first=Arm64TransparentFinally.ConstantCapture(Decode(words),[At(2)],Arm64Register.X23,Pointer);
        var last=Arm64TransparentFinally.ConstantCapture(Decode(words),[At(5)],Arm64Register.X23,Pointer);
        Assert.That(first,Is.Not.Null); Assert.That(last,Is.EqualTo(first+8));
    }

    [TestCase(false)] [TestCase(true)]
    public void BranchCapturesMustAgreeAtEveryProtectedUse(bool conflict)
    {
        uint[] words=[0x90000057,0xf94002f7,0xb4000060,0x90000057,
            conflict ? 0xf94006f7U : 0xf94002f7U,Bl(5,0x2000),0xd65f03c0];
        var proof=Arm64TransparentFinally.ConstantCapture(Decode(words),[At(5)],Arm64Register.X23,slot=>slot+0x10000);
        Assert.That(proof,conflict ? Is.Null : Is.Not.Null);
    }

    [TestCase(false)] [TestCase(true)]
    public void CleanupCanReloadOnlyProvenReadOnlyAddresses(bool writable)
    {
        var words=Body(); words[14]=0x90000041; words[15]=0xf9400021;
        var proof=Arm64TransparentFinally.Describe(Decode(words),Frame(),
            a=>a switch {0x4000=>"__cxa_begin_catch",0x5000=>"__cxa_end_catch",0x7000=>"_Unwind_Resume",_=>null},
            (a,t)=>a==0x6000&&t==0x9000,a=>a==0x8000,a=>a==0x3000,
            r=>r==Arm64Register.X23?0xa000UL:null,a=>a==0xa000,a=>words[(a-At(0))/4],
            readOnlyPointer:_=>writable?null:0xa000UL);
        Assert.That(proof,writable?Is.Null:Is.Not.Null);
    }

    [TestCase("valid",true)] [TestCase("bypass",false)] [TestCase("word",false)]
    [TestCase("late",false)] [TestCase("link",false)] [TestCase("restore",false)]
    public void HiddenMethodInfoCaptureRequiresUnclobberedNativeArgument(string mutation,bool expected)
    {
        uint[] words=[0xd503201f,0xaa0103f3,Bl(2,0x2000),0xd503201f,Bl(4,0x2000),0xd65f03c0];
        if(mutation=="bypass") words[0]=0xb4000040;
        if(mutation=="word") words[1]=0x2a0103f3;
        if(mutation=="late") { words[1]=0xd503201f;words[3]=0xaa0103f3; }
        if(mutation=="link") { words[1]=0xaa0103fe;words[3]=0xaa1e03f3; }
        if(mutation=="restore") words[3]=0xa9404ff4;
        Assert.That(Arm64TransparentFinally.ArgumentCapture(Decode(words),[At(4)],Arm64Register.X1,Arm64Register.X19),Is.EqualTo(expected));
    }

    [TestCase(8L,true)] [TestCase(9L,false)] [TestCase(16L,false)] [TestCase(-8L,false)]
    public void OpaqueConstrainedSlotNeedsMetadataBounds(long offset,bool expected)
    {
        Assert.That(Arm64TransparentFinally.OpaqueRgctxSlot(2,offset,
            _=>LibCpp2IL.BinaryStructures.Il2CppRGCTXDataType.IL2CPP_RGCTX_DATA_CONSTRAINED),Is.EqualTo(expected));
    }
}
