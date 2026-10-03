using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Isil;

public class WritebackAddressWidthTests
{
    [TestCase(0xF8058E60U, true)] // STR X0,[X19,#88]!
    [TestCase(0xF8058660U, false)] // STR X0,[X19],#88
    public void WritebackIs64BitAddressArithmeticOnTheCorrectSideOfTheStore(uint word, bool pre)
    {
        var app=TestGameLoader.LoadSimple2019Game();
        var owner=new InjectedTypeAnalysisContext(app.Assemblies.First(),"Independent","Writeback",app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Store",app.SystemTypes.SystemVoidType,MethodAttributes.Static);
        var native=Disassembler.Disassemble(BitConverter.GetBytes(word),0x1000).ToList();
        var body=new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0],native,0,body,[],method);
        var add=body.Single(i=>i.OpCode==OpCode.Add);
        Assert.That(add.IntegerArithmeticWidth,Is.EqualTo(64));
        Assert.That(((Immediate)add.Operands[2]).Value,Is.EqualTo(88));
        var store=body.Single(i=>i.Destination is MemoryOperand);
        Assert.That(body.IndexOf(add)<body.IndexOf(store),Is.EqualTo(pre));
        long address=0x100000000,storedAt=-1;
        foreach(var instruction in body)
        {
            if(instruction==add) address+=88;
            else if(instruction==store) storedAt=address+((MemoryOperand)store.Destination!).Addend;
        }
        Assert.That(address,Is.EqualTo(0x100000058));
        Assert.That(storedAt,Is.EqualTo(pre?0x100000058:0x100000000));
    }
}
