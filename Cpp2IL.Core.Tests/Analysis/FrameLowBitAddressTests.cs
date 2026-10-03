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

public class FrameLowBitAddressTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static Register R(string name) => new(null, name);
    private static Register Slot(long offset) => R(offset < 0 ? $"stack_-{-offset:X}" : $"stack_{offset:X}");
    private MethodAnalysisContext Method()
    {
        var t = _app.SystemTypes;
        return new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "FrameBits" + Guid.NewGuid().ToString("N"),
            t.SystemObjectType, TypeAttributes.Public).InjectMethodContext("Run", t.SystemUInt64Type,
            MethodAttributes.Public | MethodAttributes.Static, t.SystemUInt64Type, t.SystemUInt64Type);
    }

    [Test, Combinatorial]
    public void LowBitAddressingReadsTheCorrectFrameCell([Values(-112, -104, 48, 56)] int offset, [Values(0, 8)] int mask)
        => Execute(offset, mask, false);

    [TestCase(-112), TestCase(-104), TestCase(48), TestCase(56)]
    public void DecodedNativeOrPreservesOverlappingAddressBits(int offset) => Execute(offset, 8, true);

    private void Execute(int offset, int mask, bool decoded)
    {
        var method = Method();
        var original = _app.InstructionSet;
        try
        {
            _app.InstructionSet = new NewArmV8InstructionSet();
            List<Instruction> body = [new(0, OpCode.Move, Slot(offset), R("X0")), new(1, OpCode.Move, Slot(offset + 8), R("X1")),
                new(2, OpCode.Move, R("X19"), new AddressOf(Slot(offset)))];
            if (decoded)
            {
                // orr x8,x19,#8
                var native = Disassembler.Disassemble(BitConverter.GetBytes(0xb27d0268U), 0).ToList();
                Assert.That(native.Single().Mnemonic, Is.EqualTo(Arm64Mnemonic.ORR));
                new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
            }
            else body.Add(new(3, OpCode.Or, R("X8"), R("X19"), new Immediate(mask)) { IntegerArithmeticWidth = 64 });
            var address = body[^1];
            body.Add(new(4, OpCode.Move, R("X0"), new MemoryOperand(R("X8")))
                { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) });
            body.Add(new(5, OpCode.Return, R("X0")));
            for (var i = 0; i < body.Count; i++) body[i].Index = i;
            method.ParameterOperands = [R("X0"), R("X1")]; method.AnalysisWarnings = []; method.ControlFlowGraph = new(body);
            Assert.That(FramePointerDereference.Run(method), Is.True);
            Assert.That(address.Operands[1], Is.TypeOf<AddressOf>());
            Assert.That(((AddressOf)address.Operands[1]).Target, Is.EqualTo(Slot(offset | mask)));
            Assert.That(FramePointerDereference.Run(method), Is.False);
            method.DominatorInfo = new(method.ControlFlowGraph);
            SsaForm.Build(method); LocalVariables.CreateAll(method); LocalVariables.ResolveTypesAndFields(method);
            SsaSimplifier.Run(method); DeadCodeEliminator.Run(method); SsaForm.Remove(method); CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
            var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
            var random = new Random(398); var bytes = new byte[8];
            for (var trial = 0; trial < 2000; trial++)
            {
                random.NextBytes(bytes); var first = BitConverter.ToUInt64(bytes);
                random.NextBytes(bytes); var second = BitConverter.ToUInt64(bytes);
                // Compute using an independently chosen aligned absolute entry address.
                var entry = 0x100000000L + 16L * trial;
                var absolute = (entry + offset) | mask;
                var expected = absolute == entry + offset ? first : second;
                Assert.That(run.Invoke(null, [first, second]), Is.EqualTo(expected));
            }
        }
        finally { _app.InstructionSet = original; }
    }

    [TestCase("unknown_alignment"), TestCase("unknown_width"), TestCase("word_width"), TestCase("high_mask"),
     TestCase("negative_mask"), TestCase("unknown_address"), TestCase("pseudo_frame"), TestCase("call_clobber")]
    public void UnprovedAddressBitsRemainOpaque(string shape)
    {
        var method = Method(); var original = _app.InstructionSet;
        try
        {
            if (shape != "unknown_alignment") _app.InstructionSet = new NewArmV8InstructionSet();
            var source = R(shape == "call_clobber" ? "X1" : "X19");
            var address = new Instruction(2, OpCode.Or, R("X8"), source,
                new Immediate(shape == "high_mask" ? 16 : shape == "negative_mask" ? -1 : 8))
                { IntegerArithmeticWidth = shape == "word_width" ? 32 : shape == "unknown_width" ? 0 : 64 };
            List<Instruction> body = [new(0, OpCode.Move, source, shape == "unknown_address" ? R("X0") : new AddressOf(Slot(shape == "pseudo_frame" ? 0x10000 : -112)))];
            if (shape == "call_clobber") body.Add(new(1, OpCode.CallVoid, new Immediate(0x1234)));
            body.Add(address); body.Add(new(3, OpCode.Return)); method.ControlFlowGraph = new(body);
            FramePointerDereference.Run(method);
            Assert.That(address.OpCode, Is.EqualTo(OpCode.Or));
        }
        finally { _app.InstructionSet = original; }
    }
}
