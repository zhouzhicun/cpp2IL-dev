using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Isil;

public class WideMemoryLaneTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    [TestCase(0x3d8013e0U, "STR", 16)] [TestCase(0x3dc013e0U, "LDR", 16)]
    [TestCase(0x3c8003e0U, "STUR", 16)] [TestCase(0x3cc003e0U, "LDUR", 16)]
    [TestCase(0xad0107e0U, "STP", 32)] [TestCase(0xad4107e0U, "LDP", 32)]
    public void DecodedQuadTransfersRetainTheirWholeRangeWithoutPretendingToBeScalar(uint word, string mnemonic, int width)
    {
        var native = Disassembler.Disassemble(BitConverter.GetBytes(word), 0).ToList();
        Assert.That(native.Single().Mnemonic.ToString(), Is.EqualTo(mnemonic));
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Lanes", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Flow", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var body = new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        var moves = body.Where(i => i.OpCode == OpCode.Move && i.MemoryAccessSize != 0).ToArray();
        Assert.That(moves.Length, Is.EqualTo(width / 8));
        var field = typeof(Instruction).GetField("NativeMemoryLane");
        Assert.That(field, Is.Not.Null, "the older core did not retain split-range provenance");
        for (var i = 0; i < moves.Length; i++)
        {
            var lane = field!.GetValue(moves[i]); Assert.That(lane, Is.Not.Null);
            object Property(string name) => lane!.GetType().GetProperty(name)!.GetValue(lane)!;
            Assert.That(Property("TransferByteCount"), Is.EqualTo(width));
            Assert.That(Property("Offset"), Is.EqualTo(i * 8));
            Assert.That(Property("ByteCount"), Is.EqualTo(8));
            Assert.That(Property("Ordered"), Is.EqualTo(false));
            Assert.That(moves[i].NativeMemoryAccess, Is.Null);
            moves[i].OpCode = OpCode.Move; Assert.That(field.GetValue(moves[i]), Is.SameAs(lane));
            moves[i].OpCode = OpCode.Nop; Assert.That(field.GetValue(moves[i]), Is.Null);
        }
    }
}
