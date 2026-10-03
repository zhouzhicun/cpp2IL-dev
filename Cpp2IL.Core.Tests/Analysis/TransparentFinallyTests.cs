using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Tests.Analysis;

public class TransparentFinallyTests
{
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
}
