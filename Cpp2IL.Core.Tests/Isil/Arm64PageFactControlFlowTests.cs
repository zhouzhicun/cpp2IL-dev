using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Isil;

public class Arm64PageFactControlFlowTests
{
    private static List<Instruction> Lift(params uint[] words)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "PageFacts",
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Read", app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var native = Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), 0x1000).ToList();
        var lifter = new NewArmV8InstructionSet(); var body = new List<Instruction>();
        for (var n = 0; n < native.Count; n++) lifter.ConvertInstructionStatement(native[n], native, n, body, [], method);
        return body;
    }

    [Test]
    public void TakenBranchCannotBorrowAnotherPathsAdrpPage()
    {
        // ADRP X21,page1; CBZ X0,target; ADRP X21,page2; B end;
        // target: LDR X0,[X21,#56]; end: RET.
        var body = Lift(0x90000015, 0xb4000060, 0xb0000015, 0x14000002, 0xf9401ea0, 0xd65f03c0);
        var load = body.Single(i => i.Address == 0x1010 && i.Operands.LastOrDefault() is MemoryOperand);
        var memory = (MemoryOperand)load.Operands[1];
        Assert.That(memory.Base, Is.TypeOf<Register>());
        Assert.That(((Register)memory.Base!).Name, Is.EqualTo("X21"));
        Assert.That(memory.Addend, Is.EqualTo(56));
    }

    [Test]
    public void StraightLineAdrpLoadStillUsesProvenPage()
    {
        var body = Lift(0x90000015, 0xf9401ea0, 0xd65f03c0);
        var load = body.Single(i => i.Address == 0x1004 && i.Operands.LastOrDefault() is MemoryOperand);
        var memory = (MemoryOperand)load.Operands[1];
        Assert.That(memory.Base, Is.Null);
        Assert.That(memory.Addend, Is.EqualTo(0x1038));
    }

    [Test]
    public void PairLoadsSecondDestinationInvalidatesItsOldPage()
    {
        // ADRP X21; LDP X20,X21,[X0]; LDR X0,[X21,#56].
        var body = Lift(0x90000015, 0xa9405414, 0xf9401ea0, 0xd65f03c0);
        var load = body.Single(i => i.Address == 0x1008 && i.Operands.LastOrDefault() is MemoryOperand);
        Assert.That(((MemoryOperand)load.Operands[1]).Base, Is.TypeOf<Register>());
    }
}
