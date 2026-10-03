using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Isil;

public class PairLoadAddressSnapshotTests
{
    [TestCase(0x29462000U, 4)]
    [TestCase(0xa9432000U, 8)]
    [TestCase(0x28462000U, 4)] // LDNP W0,W8,[X0,#48]
    [TestCase(0xa8432000U, 8)] // LDNP X0,X8,[X0,#48]
    [TestCase(0x69462000U, 4)] // LDPSW X0,X8,[X0,#48]: 64-bit destinations, four-byte elements.
    public void FirstDestinationMayAliasTheAddressWithoutChangingSecondLoad(uint word, int width)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Pairs",
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Read", app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var native = Disassembler.Disassemble(BitConverter.GetBytes(word), 0).ToList();
        var body = new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        var registers = new Dictionary<string, long> { ["X0"] = 0x1000 };
        var memory = new Dictionary<long, long> { [0x1030] = 5, [0x1030 + width] = 90 };
        foreach (var instruction in body)
        {
            Assert.That(instruction.OpCode, Is.EqualTo(OpCode.Move));
            var destination = (Register)instruction.Operands[0];
            var value = instruction.Operands[1] switch
            {
                Register r => registers[r.Name],
                MemoryOperand { Base: Register r } m => memory[registers[r.Name] + m.Addend],
                _ => throw new InvalidOperationException(instruction.ToString())
            };
            registers[destination.Name] = value;
        }
        Assert.That(registers["X0"], Is.EqualTo(5));
        Assert.That(registers["X8"], Is.EqualTo(90));
    }

    [TestCase(0x28030500U, 4)] // STNP W0,W1,[X8,#24]
    [TestCase(0xa8030500U, 8)] // STNP X0,X1,[X8,#48]
    public void NonTemporalPairStoresKeepBothValuesAndElementWidths(uint word, int width)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "PairStores", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Write", app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var native = Disassembler.Disassemble(BitConverter.GetBytes(word), 0).ToList();
        Assert.That(native[0].Mnemonic, Is.EqualTo(Arm64Mnemonic.STNP));
        var body = new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        Assert.That(body.Count, Is.EqualTo(2));
        for (var n = 0; n < 2; n++)
        {
            Assert.That(body[n].OpCode, Is.EqualTo(OpCode.Move));
            Assert.That(body[n].Operands[0], Is.TypeOf<MemoryOperand>());
            var memory = (MemoryOperand)body[n].Operands[0];
            Assert.That(((Register)memory.Base!).Name, Is.EqualTo("X8"));
            Assert.That(memory.Addend, Is.EqualTo((6+n)*width));
            Assert.That(((Register)body[n].Operands[1]).Name, Is.EqualTo("X"+n));
            Assert.That(body[n].NativeMemoryAccess, Is.EqualTo(new NativeMemoryAccess(width,width*8,false,false,false)));
        }
    }
}
