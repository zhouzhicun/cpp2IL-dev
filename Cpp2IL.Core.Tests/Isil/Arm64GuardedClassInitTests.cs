using System;
using System.Linq;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Isil;

public class Arm64GuardedClassInitTests
{
    [TestCase(false, 0xE0)] [TestCase(true, 0xE0)] [TestCase(false, 0xD0)] [TestCase(true, 0xD0)]
    public void RecognizesBothBranchOrdersUsingConfiguredOffset(bool inverted, int offset)
    {
        var words=Body(inverted,offset);var body=Decode(words);
        Assert.That(Arm64GuardedClassInit.Target(body[0],body[1],body[2],body[3],offset,a=>a==0x2000),Is.EqualTo(0x2000UL));
    }

    [TestCase("offset")] [TestCase("test-register")] [TestCase("base")]
    [TestCase("wide")] [TestCase("class-clobber")] [TestCase("return-clobber")]
    [TestCase("target")] [TestCase("condition")] [TestCase("link")] [TestCase("return-register")]
    [TestCase("branch-target")] [TestCase("conditional-tail")]
    public void RejectsNearMatches(string reason)
    {
        var words=Body(false,0xE0);
        if(reason=="test-register") words[1]++;
        if(reason=="base") words[0]+=32;
        if(reason=="wide")words[0]=0xF9407008;
        if(reason=="class-clobber"){words[0]-=8;words[1]-=8;}
        if(reason=="return-clobber"){words[0]+=22;words[1]+=22;}
        if(reason=="condition")words[1]=0xB4000048; // X test instead of W
        if(reason=="link")words[3]|=0x80000000;
        if(reason=="return-register")words[2]=0xD65F0000; // RET X0
        if(reason=="branch-target")words[1]+=32; // branch beyond the proved body
        if(reason=="conditional-tail")words[3]=0x54007FA0; // B.EQ instead of an unconditional tail call
        var b=Decode(words);
        Assert.That(Arm64GuardedClassInit.Target(b[0],b[1],b[2],b[3],reason=="offset"?0xD0:0xE0,
            a=>reason!="target"&&a==0x2000),Is.Zero);
    }

    private static uint[] Body(bool inverted,int offset)=> inverted
        ? [0xB9400008U|((uint)offset/4<<10),0x35000048,Branch(0x1008,0x2000),0xD65F03C0]
        : [0xB9400008U|((uint)offset/4<<10),0x34000048,0xD65F03C0,Branch(0x100C,0x2000)];
    private static uint Branch(uint from,uint to)=>0x14000000|((to-from)/4&0x3ffffff);
    private static Arm64Instruction[] Decode(uint[] words)=>Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),0x1000).ToArray();
}
