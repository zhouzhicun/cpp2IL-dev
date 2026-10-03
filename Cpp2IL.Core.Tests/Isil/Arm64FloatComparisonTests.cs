using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Isil;

public class Arm64FloatComparisonTests
{
    [Test]
    public void ConditionalFloatingComparisonUsesFloatingFlags()
    {
        // Shmup Boss VectorToEightDirection: FCCMP S0, S2, #8, MI at 0xE2D300.
        var app = TestGameLoader.LoadSimple2019Game();
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "ConditionalFloat",
            app.SystemTypes.SystemVoidType, MethodAttributes.Static, []);
        var native = Disassembler.Disassemble(BitConverter.GetBytes(0x1E224408U), 0xE2D300).ToList();
        Assert.That(native.Single().Mnemonic.ToString(), Is.EqualTo("FCCMP"));
        var body = new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        Assert.That(body.Any(i => i is { OpCode: OpCode.CheckLess, Operands: [_, Register, Register] }), Is.True,
            string.Join("\n", body));
        Assert.That(body.Any(i => i.OpCode is OpCode.Subtract or OpCode.Xor), Is.False);
        Assert.That(body.Any(i => i is { OpCode: OpCode.Move, Address: 0xE2D301 }), Is.True,
            "The false arm still has to apply the instruction's NZCV immediate.");
    }

    [TestCase(1.0, 2.0, 0b1000)]
    [TestCase(2.0, 1.0, 0b0010)]
    [TestCase(1.0, 1.0, 0b0110)]
    [TestCase(0.0, -0.0, 0b0110)]
    [TestCase(double.PositiveInfinity, double.PositiveInfinity, 0b0110)]
    [TestCase(double.NegativeInfinity, double.NegativeInfinity, 0b0110)]
    [TestCase(double.NegativeInfinity, double.PositiveInfinity, 0b1000)]
    [TestCase(double.MaxValue, -double.MaxValue, 0b0010)]
    [TestCase(double.Epsilon, 0.0, 0b0010)]
    [TestCase(double.NaN, 1.0, 0b0011)]
    [TestCase(1.0, double.NaN, 0b0011)]
    [TestCase(double.NaN, double.NaN, 0b0011)]
    public void MatchesArmNzcvTable(double left, double right, int expected)
    {
        var instructions = new List<Instruction>();
        Arm64FloatComparison.Emit(new DoubleLiteral(left), new DoubleLiteral(right),
            (op, operands) => instructions.Add(new(instructions.Count, op, operands)));
        var values = new Dictionary<string, double>();
        double Read(IOperand operand) => operand switch
        {
            DoubleLiteral d => d.Value,
            Register r => values[r.Name!],
            _ => throw new InvalidOperationException($"Unexpected operand {operand}")
        };
        foreach (var instruction in instructions)
        {
            var a = Read(instruction.Operands[1]);
            var b = instruction.Operands.Count > 2 ? Read(instruction.Operands[2]) : 0;
            values[((Register)instruction.Operands[0]).Name!] = instruction.OpCode switch
            {
                OpCode.CheckLess => a < b ? 1 : 0,
                OpCode.CheckEqual => a == b ? 1 : 0,
                OpCode.CheckNotEqual => a != b ? 1 : 0,
                OpCode.Not => a == 0 ? 1 : 0,
                OpCode.Or => (int)a | (int)b,
                _ => throw new InvalidOperationException($"Unexpected operation {instruction.OpCode}")
            };
        }
        var nzcv = ((int)values["N"] << 3) | ((int)values["Z"] << 2) | ((int)values["C"] << 1) | (int)values["V"];
        Assert.That(nzcv, Is.EqualTo(expected));
        Assert.That(instructions.Any(i => i.OpCode is OpCode.Subtract or OpCode.Xor), Is.False);
    }
}
