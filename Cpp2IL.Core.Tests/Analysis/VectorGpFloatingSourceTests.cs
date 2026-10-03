using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class VectorGpFloatingSourceTests
{
    [TestCase(8, false)] [TestCase(16, false)] [TestCase(32, false)] [TestCase(64, false)]
    [TestCase(8, true)] [TestCase(16, true)] [TestCase(32, true)] [TestCase(64, true)]
    public void SharedFloatAndGpConsumersKeepTheirOwnRepresentations(int width, bool insert)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var scalar = width == 64 ? t.SystemDoubleType : t.SystemSingleType;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "GpBits" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemUInt64Type, MethodAttributes.Public | MethodAttributes.Static,
            scalar, t.SystemUInt64Type, t.SystemUInt64Type, new SzArrayTypeAnalysisContext(scalar));
        var size = System.Numerics.BitOperations.TrailingZeroCount((uint)(width / 8));
        var index = 128 / width - 1;
        var imm5 = insert ? index << (size + 1) | 1 << size : 1 << size;
        var word = (insert ? 0x4E001C60U : 0x4E000C60U) | (uint)imm5 << 16;
        var bytes = BitConverter.GetBytes(word); method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
        List<Instruction> body = [];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        Register R(string name) => new(null, name);
        // CreateAll only materializes parameters that are read before SSA; the
        // actual array consumer is attached after registers have become locals.
        body.Add(new(-1, OpCode.Move, R("CAPTURE_KEEP"), R("CAPTURE")));
        body.Add(new(-1, OpCode.Return, R(insert ? "V0_H" : "V0_L")));
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ParameterOperands = [R("X3"), R("V0"), R("V0_H"), R("CAPTURE")];
        method.AnalysisWarnings = []; method.ControlFlowGraph = new(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method);
        var exit = method.ControlFlowGraph.Blocks.Single(b => b.Instructions.Any(i => i.OpCode == OpCode.Return));
        exit.Instructions.Insert(exit.Instructions.Count - 1, new(-1, OpCode.Move,
            new ArrayAccess(method.ParameterLocals.Single(p => p.ParameterIndex == 3), new Immediate(0)),
            method.ParameterLocals.Single(p => p.ParameterIndex == 0)));
        for (var pass = 0; pass < 5; pass++)
        {
            LocalVariables.ResolveTypesAndFields(method); IntegerWordExtractionRecovery.Run(method);
            SsaSimplifier.Run(method); DeadCodeEliminator.Run(method);
        }
        Assert.That(method.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.ExtractIntegerWord), Is.False);
        SsaForm.Remove(method); CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        ulong[] values = width == 64
            ? [0, 0x8000000000000000, 0x7FEFFFFFFFFFFFFF, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8123456789ABC, 0xFFF0123456789ABC]
            : [0, 0x80000000, 0x7F7FFFFF, 0x7F800000, 0xFF800000, 0x7FC12345, 0xFF812345];
        const ulong prior = 0xA1B2C3D4E5F60718;
        foreach (var raw in values)
        {
            object floating = width == 64 ? (object)BitConverter.Int64BitsToDouble(unchecked((long)raw))
                : BitConverter.Int32BitsToSingle(unchecked((int)raw));
            var captured = Array.CreateInstance(width == 64 ? typeof(double) : typeof(float), 1);
            var mask = width == 64 ? ulong.MaxValue : (1UL << width) - 1;
            var element = raw & mask;
            ulong expected = 0;
            if (insert)
            {
                var shift = index * width % 64;
                expected = prior & ~(mask << shift) | element << shift;
            }
            else for (var shift = 0; shift < 64; shift += width) expected |= element << shift;
            Assert.That(run.Invoke(null, [floating, prior, prior, captured]), Is.EqualTo(expected), $"word={word:X8} raw={raw:X16}");
            var saved = width == 64 ? unchecked((ulong)BitConverter.DoubleToInt64Bits((double)captured.GetValue(0)!))
                : unchecked((uint)BitConverter.SingleToInt32Bits((float)captured.GetValue(0)!));
            Assert.That(saved, Is.EqualTo(raw), "the ordinary float consumer must keep its original bits too");
        }
    }

    [TestCase(false, 0)] [TestCase(true, 0)] [TestCase(true, 4)]
    public void FoldedFloatingConstantsAreReadAsBits(bool wide, int offset)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "LiteralBits" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        ulong[] values = wide ? [0x8000000000000000, 0x7FEFFFFFFFFFFFFF, 0xFFF0123456789ABC] : [0x80000000, 0x7F7FFFFF, 0xFF812345];
        foreach (var raw in values)
        {
            var method = owner.InjectMethodContext("Read" + raw, t.SystemUInt32Type, MethodAttributes.Static);
            var destination = new LocalVariable("word", new(null, "WORD"), t.SystemUInt32Type);
            IOperand literal = wide ? new DoubleLiteral(BitConverter.Int64BitsToDouble(unchecked((long)raw)))
                : new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)raw)));
            var extract = new Instruction(0, OpCode.ExtractIntegerWord, destination, t.SystemUInt32Type, literal, new Immediate(offset));
            method.ControlFlowGraph = new([extract, new(1, OpCode.Return, destination)]);
            Assert.That(IntegerWordExtractionRecovery.Run(method), Is.True);
            Assert.That(extract.Operands[2], Is.EqualTo(new Immediate(unchecked((uint)(raw >> (offset * 8))))));
        }
    }
}
