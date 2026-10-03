using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Isil;

public class Arm64ConditionalWidthTests
{
    [TestCase(0x1A93A669U, "CINC", OpCode.Add)]
    [TestCase(0x1A820420U, "CSINC", OpCode.Add)]
    [TestCase(0x5A820020U, "CSINV", OpCode.Xor)]
    [TestCase(0x5A820420U, "CSNEG", OpCode.Negate)]
    [TestCase(0x5A810020U, "CSINV", OpCode.Xor)]
    [TestCase(0x5A810420U, "CNEG", OpCode.Negate)]
    public void BothDataArmsRetainWidthWithoutTypingTheBooleanGuard(uint word, string mnemonic, OpCode operation)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Conditional",
            app.SystemTypes.SystemVoidType, MethodAttributes.Static, []);
        foreach (var width in new[] { 32, 64 })
        {
            var native = Disassembler.Disassemble(BitConverter.GetBytes(width == 64 ? word | 0x80000000U : word), 0x1000).ToList();
            Assert.That(native.Single().Mnemonic.ToString(), Is.EqualTo(mnemonic));
            var body = new List<Instruction>();
            new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
            var data = body.Where(i => i.OpCode != OpCode.Convert && i.Destination is Register r && r.Name == (word == 0x1A93A669U ? "X9" : "X0")).ToList();
            Assert.That(data.Count, Is.EqualTo(2), string.Join("\n", body));
            Assert.That(data.Single(i => i.OpCode == OpCode.Move).IntegerMoveWidth, Is.EqualTo(width));
            Assert.That(data.Single(i => i.OpCode == operation).IntegerArithmeticWidth, Is.EqualTo(width));
            Assert.That(body.Where(i => !data.Contains(i)).All(i => i.IntegerArithmeticWidth == 0 && i.IntegerMoveWidth == 0), Is.True);
        }
    }
}
