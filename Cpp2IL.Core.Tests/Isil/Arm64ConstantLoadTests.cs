using System;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Disarm;

namespace Cpp2IL.Core.Tests.Isil;

public class Arm64ConstantLoadTests
{
    [TestCase(0x39400000U,1,32,false)] [TestCase(0x39C00000U,1,32,true)]
    [TestCase(0x39800000U,1,64,true)] [TestCase(0x79400000U,2,32,false)]
    [TestCase(0x79C00000U,2,32,true)] [TestCase(0x79800000U,2,64,true)]
    [TestCase(0xB9400000U,4,32,false)] [TestCase(0xB9800000U,4,64,true)]
    [TestCase(0xF9400000U,8,64,false)]
    public void ExactTransferBytesAndSignedExtensionDoNotReadPastTheConstant(uint word,int size,int width,bool signed)
    {
        var native=Disassembler.Disassemble(BitConverter.GetBytes(word),0).Single();
        var random=new Random(418+size+width);var bytes=new byte[size];
        Assert.That(Arm64ConstantLoad.Read(new byte[size-1],native),Is.Null);
        for(var n=0;n<100;n++)
        {
            random.NextBytes(bytes);if(n==0)Array.Fill(bytes,(byte)255);
            ulong expected=0;for(var j=0;j<size;j++)expected|=(ulong)bytes[j]<<(8*j);
            if(signed && size<8 && (bytes[^1]&128)!=0)expected|=ulong.MaxValue<<(size*8);
            if(width==32)expected&=uint.MaxValue;
            Assert.That(((Immediate)Arm64ConstantLoad.Read(bytes,native)!).UnsignedValue,Is.EqualTo(expected));
        }
    }
    [TestCase(0x88DFFC00U)] [TestCase(0xC8DFFC00U)]
    public void OrderedReadCannotBeRemovedByConstantFolding(uint word)
    {
        var native=Disassembler.Disassemble(BitConverter.GetBytes(word),0).Single();
        Assert.That(Arm64ConstantLoad.Read(new byte[8],native),Is.Null);
    }
}
