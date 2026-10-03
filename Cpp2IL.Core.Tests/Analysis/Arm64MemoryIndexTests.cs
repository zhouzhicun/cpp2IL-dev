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

public class Arm64MemoryIndexTests
{
    [Test, Combinatorial]
    public void IndexedLoadUsesExtensionBeforeScaling([Values(2,3,6,7)] int option, [Values(0,1)] int scaled,
        [Values(false,true)] bool stack, [Values(false,true)] bool zeroIndex)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        // LDR X0,[X8/SP,W1/X1/ZR,{UXTW,LSL,SXTW,SXTX} #0/#3]
        var word = 0xF8600800U | (uint)(zeroIndex ? 31 : 1) << 16 | (uint)option << 13
            | (uint)scaled << 12 | (uint)(stack ? 31 : 8) << 5;
        var bytes = BitConverter.GetBytes(word);
        var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true,true,false)).ToList();
        Assert.That(native[0].Mnemonic, Is.EqualTo(Arm64Mnemonic.LDR));
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "MemoryIndex"+Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemUInt64Type, MethodAttributes.Public | MethodAttributes.Static, t.SystemUInt64Type);
        method.RawBytes = new BinarySlice(bytes); method.AnalysisWarnings = [];
        List<Instruction> lifted = [];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, lifted, [], method);
        var load = lifted.Single(i => i.Operands.Count == 2 && i.Operands[1] is MemoryOperand);
        var memory = (MemoryOperand)load.Operands[1];
        Assert.That(memory.Scale, Is.EqualTo(scaled == 0 ? 1 : 8));
        if (stack)
            Assert.That(lifted.Any(i => i.Operands is [Register { Name: "INDEXED_STACK_BASE" }, AddressOf { Target: StackOffset }]), Is.True,
                "An indexed SP access must not be collapsed to a constant frame slot.");
        // Execute the decoder's address-index expression without dereferencing potentially huge/negative addresses.
        lifted.Remove(load);
        lifted.RemoveAll(i => i.Operands is [Register { Name: "INDEXED_STACK_BASE" }, _]);
        var result = new Register(null,"RESULT");
        lifted.Add(new(-1, OpCode.Multiply, result, memory.Index!, new Immediate(memory.Scale)) { IntegerArithmeticWidth = 64 });
        lifted.Add(new(-1, OpCode.Return, result));
        for (var i=0;i<lifted.Count;i++) lifted[i].Index=i;
        method.ParameterOperands = [new Register(null,"X1")];
        method.ControlFlowGraph = new(lifted); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method); LocalVariables.ResolveTypesAndFields(method);
        SsaSimplifier.Run(method); DeadCodeEliminator.Run(method); SsaForm.Remove(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        foreach (var input in new ulong[] { 0,1,0x80000000,0xffffffff,0x1234567800000001,0x8000000000000000,ulong.MaxValue })
        {
            var index = zeroIndex ? 0UL : option == 2 ? (uint)input : option == 6 ? unchecked((ulong)(long)(int)input) : input;
            Assert.That(run.Invoke(null,[input]),Is.EqualTo(unchecked(index * (ulong)memory.Scale)), $"{word:X8}, input={input:X16}");
        }
    }
}
