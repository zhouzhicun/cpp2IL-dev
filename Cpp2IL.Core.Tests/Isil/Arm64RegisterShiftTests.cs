using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Tests.Isil;

public class Arm64RegisterShiftTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp]
    public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase(0, Arm64ShiftType.LSL)]
    [TestCase(1, Arm64ShiftType.LSR)]
    [TestCase(2, Arm64ShiftType.ASR)]
    [TestCase(3, Arm64ShiftType.ROR)]
    public void ReadsDecoderShiftOnImmediateOperand(int encoding, Arm64ShiftType expected)
    {
        // EOR W1,W12,W1,<shift> #6. Disarm stores the shift on operand 3, not FinalOpShiftType.
        var instruction = Disassembler.Disassemble(BitConverter.GetBytes(0x4A011981U | ((uint)encoding << 22)), 0x1DF1E60).Single();
        Assert.That(Arm64RegisterShift.TryDecode(instruction, 2, out var shift, out var count), Is.True);
        Assert.That(shift, Is.EqualTo(expected));
        Assert.That(count, Is.EqualTo(6));
    }

    [TestCase(32, Arm64ShiftType.LSR, 0x80000000UL, 6, 0x02000000UL)]
    [TestCase(32, Arm64ShiftType.ASR, 0x80000000UL, 6, 0xFE000000UL)]
    [TestCase(32, Arm64ShiftType.LSL, 0x10000001UL, 4, 0x10UL)]
    [TestCase(32, Arm64ShiftType.ROR, 0x80000001UL, 4, 0x18000000UL)]
    [TestCase(64, Arm64ShiftType.LSR, 0x8000000000000000UL, 6, 0x0200000000000000UL)]
    [TestCase(64, Arm64ShiftType.ASR, 0x8000000000000000UL, 6, 0xFE00000000000000UL)]
    [TestCase(64, Arm64ShiftType.ROR, 0x8000000000000001UL, 4, 0x1800000000000000UL)]
    public void PreservesWidthAndShiftSemantics(int width, Arm64ShiftType shift, ulong value, int count, ulong expected)
    {
        var instructions = new List<Instruction>();
        var result = (Register)Arm64RegisterShift.Emit(new Immediate(unchecked((long)value)), new Immediate(count),
            width == 32 ? Arm64Register.W1 : Arm64Register.X1, shift, _app,
            (op, operands) => instructions.Add(new(instructions.Count, op, operands)));
        var values = new Dictionary<string, ulong>();
        ulong Read(IOperand operand) => operand is Immediate imm ? unchecked((ulong)imm.Value) : values[((Register)operand).Name!];
        foreach (var instruction in instructions)
        {
            ulong computed;
            if (instruction.OpCode == OpCode.Convert)
            {
                computed = Read(instruction.Operands[2]);
                var type = (TypeAnalysisContext)instruction.Operands[1];
                if (type.FullName == "System.UInt32") computed = (uint)computed;
                if (type.FullName == "System.Int32") computed = unchecked((ulong)(int)computed);
            }
            else
            {
                var a = Read(instruction.Operands[1]); var b = Read(instruction.Operands[2]);
                computed = instruction.OpCode switch
                {
                    OpCode.ShiftRightUnsigned => a >> (int)(b & (ulong)(width - 1)),
                    OpCode.ShiftRight => unchecked((ulong)((long)a >> (int)(b & (ulong)(width - 1)))),
                    OpCode.ShiftLeft => a << (int)(b & (ulong)(width - 1)),
                    OpCode.Or => a | b,
                    OpCode.Subtract => a - b,
                    _ => throw new InvalidOperationException(instruction.ToString())
                };
            }
            values[((Register)instruction.Operands[0]).Name!] = computed;
        }
        Assert.That(values[result.Name!] & (width == 32 ? uint.MaxValue : ulong.MaxValue), Is.EqualTo(expected));
        Assert.That(instructions.Any(i => i.OpCode == OpCode.ShiftRightUnsigned), Is.EqualTo(shift is Arm64ShiftType.LSR or Arm64ShiftType.ROR));
    }

    [TestCase(32, 0x02000000L)]
    [TestCase(64, 0x03FFFFFFFE000000L)]
    public void ConstantFoldUsesLogicalShiftAndDeclaredWidth(int width, long expected)
    {
        var dest = new LocalVariable("result", new Register(null, "RESULT"), width == 32 ? _app.SystemTypes.SystemUInt32Type : _app.SystemTypes.SystemUInt64Type);
        var shift = new Instruction(0, OpCode.ShiftRightUnsigned, dest, new Immediate(unchecked((int)0x80000000)), new Immediate(6));
        var cfg = new ISILControlFlowGraph([shift, new(1, OpCode.Return, dest)]);
        Assert.That(ConstantFolder.Run(cfg), Is.True);
        Assert.That(((Immediate)shift.Operands[1]).Value, Is.EqualTo(expected));
    }
    [TestCase(0xF100054AU, 1L, 0L)] // SUBS X10,X10,#1
    [TestCase(0xEB0A016AU, 3L, 3L)] // SUBS X10,X11,X10
    public void FlaggedSubtractReadsBothOperandsBeforeWritingDestination(uint encoding, long x10, long x11)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "FlaggedSubtract", _app.SystemTypes.SystemObjectType, System.Reflection.TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", _app.SystemTypes.SystemVoidType, System.Reflection.MethodAttributes.Static);
        var arm = Disassembler.Disassemble(BitConverter.GetBytes(encoding), 0).ToList();
        var instructions = new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(arm[0], arm, 0, instructions, [], method);
        var values = new Dictionary<string, long> { ["X10"] = x10, ["X11"] = x11 };
        long Read(IOperand operand) => operand is Immediate imm ? imm.Value : values[((Register)operand).Name!];
        foreach (var instruction in instructions)
        {
            var a = Read(instruction.Operands[1]); var b = instruction.Operands.Count > 2 ? Read(instruction.Operands[2]) : 0;
            values[((Register)instruction.Operands[0]).Name!] = instruction.OpCode switch
            {
                OpCode.CheckLess => a < b ? 1 : 0,
                OpCode.CheckLessUnsigned => instruction.IntegerComparisonWidth == 32 ? (uint)a < (uint)b ? 1 : 0 : (ulong)a < (ulong)b ? 1 : 0,
                OpCode.CheckEqual => a == b ? 1 : 0,
                OpCode.Not => a == 0 ? 1 : 0,
                OpCode.Subtract => a - b,
                OpCode.Xor => a ^ b,
                OpCode.And => a & b,
                _ => throw new InvalidOperationException(instruction.ToString())
            };
        }
        Assert.That(values["X10"], Is.Zero);
        Assert.That(values["Z"], Is.EqualTo(1));
    }

    [TestCase(0x80000000UL, -2147483648L)]
    [TestCase(0xFFFFFFFFUL, -1L)]
    [TestCase(0x1234567880000001UL, -2147483647L)]
    [TestCase(0xFFFFFFFF7FFFFFFFUL, 2147483647L)]
    public void SignedWordExtensionDiscardsHighBitsBeforeWidening(ulong source, long expected)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "ExtendWord", _app.SystemTypes.SystemObjectType, System.Reflection.TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", _app.SystemTypes.SystemVoidType, System.Reflection.MethodAttributes.Static);
        var arm = Disassembler.Disassemble(BitConverter.GetBytes(0x93407D08U), 0).ToList(); // SXTW X8,W8
        Assert.That(arm[0].Mnemonic, Is.EqualTo(Arm64Mnemonic.SXTW));
        var instructions = new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(arm[0], arm, 0, instructions, [], method);
        Assert.That(instructions.Select(x => x.OpCode), Is.EqualTo(new[] { OpCode.Convert, OpCode.Convert }));
        Assert.That(instructions[0].Operands[1], Is.SameAs(_app.SystemTypes.SystemInt32Type));
        Assert.That(instructions[1].Operands[1], Is.SameAs(_app.SystemTypes.SystemInt64Type));
        var values = new Dictionary<string, long> { ["X8"] = unchecked((long)source) };
        foreach (var instruction in instructions)
        {
            var value = values[((Register)instruction.Operands[2]).Name!];
            values[((Register)instruction.Operands[0]).Name!] = instruction.Operands[1] == _app.SystemTypes.SystemInt32Type ? unchecked((int)value) : value;
        }
        Assert.That(values["X8"], Is.EqualTo(expected));
    }

    [TestCase(0x9B1C2128U, OpCode.Add)] // MADD X8,X9,X28,X8
    [TestCase(0x9B1CA128U, OpCode.Subtract)] // MSUB X8,X9,X28,X8
    public void PointerMultiplyAccumulatePreservesNativeWidthOnBothOperations(uint encoding, OpCode combine)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "MultiplyAccumulate", _app.SystemTypes.SystemObjectType, System.Reflection.TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", _app.SystemTypes.SystemVoidType, System.Reflection.MethodAttributes.Static);
        var arm = Disassembler.Disassemble(BitConverter.GetBytes(encoding), 0).ToList();
        var instructions = new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(arm[0], arm, 0, instructions, [], method);
        Assert.That(instructions.Single(i => i.OpCode == OpCode.Multiply).IntegerArithmeticWidth, Is.EqualTo(64));
        Assert.That(instructions.Single(i => i.OpCode == combine).IntegerArithmeticWidth, Is.EqualTo(64));
    }
}
