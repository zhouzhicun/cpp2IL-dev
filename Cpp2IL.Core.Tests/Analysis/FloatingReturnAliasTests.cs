using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

[NonParallelizable]
public class FloatingReturnAliasTests
{
    [TestCase(false, false)] [TestCase(true, false)] [TestCase(false, true)] [TestCase(true, true)]
    public void KnownReturnsRefreshSpillAliasesWithoutZeroingUnspecifiedBits(bool wide, bool aggregate)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var scalar = wide ? t.SystemDoubleType : t.SystemSingleType;
        var shape = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "AbiReturn" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < 4; i++) shape.InjectFieldContext("f" + i, scalar, FieldAttributes.Public);
        TypeAnalysisContext resultType = aggregate ? new GenericInstanceTypeAnalysisContext(shape, []) : scalar;
        var target = shape.InjectMethodContext("Produce", resultType, MethodAttributes.Static);
        var method = shape.InjectMethodContext("Caller", scalar, MethodAttributes.Static);
        const ulong address = 0x8800;
        app.MethodsByAddress.TryGetValue(address, out var previous);
        try
        {
            app.MethodsByAddress[address] = [target];
            var native = Disassembler.Disassemble(BitConverter.GetBytes(0x94000200U), 0x8000).Single();
            List<Instruction> lifted = [];
            new NewArmV8InstructionSet().ConvertInstructionStatement(native, [native], 0, lifted, [], method);
            var index = aggregate ? 3 : 0;
            var low = lifted.Single(i => i.Destination is Register r && r.Name == $"V{index}_L");
            var high = lifted.Single(i => i.Destination is Register r && r.Name == $"V{index}_H");
            Assert.That(low.OpCode, Is.EqualTo(OpCode.Move));
            Assert.That(low.NativeMemoryLane, Is.EqualTo(new NativeMemoryLane(16, 0, wide ? 8 : 4, false)));
            Assert.That(low.FloatingMoveWidth, Is.Zero, "the ABI does not promise an architectural S-write zero-extension");
            Assert.That(high.OpCode, Is.EqualTo(OpCode.ReadCallResult));
            Assert.That(high.NativeMemoryLane!.Offset, Is.EqualTo(8));
            var oldLow = new Instruction(-2, OpCode.Move, new Register(null, $"V{index}_L"), new FloatLiteral(77));
            var oldHigh = new Instruction(-1, OpCode.Move, new Register(null, $"V{index}_H"), new Immediate(99));
            var useLow = new Instruction(100, OpCode.Move, new Register(null, "SAVED_L"), new Register(null, $"V{index}_L"));
            var useHigh = new Instruction(101, OpCode.Move, new Register(null, "SAVED_H"), new Register(null, $"V{index}_H"));
            var cfg = new ISILControlFlowGraph([oldLow, oldHigh, .. lifted, useLow, useHigh, new(102, OpCode.Return)]);
            SsaForm.Build(cfg, new DominatorInfo(cfg));
            Assert.That(((Register)useLow.Operands[1]).Version, Is.EqualTo(((Register)low.Destination!).Version));
            Assert.That(((Register)useLow.Operands[1]).Version, Is.Not.EqualTo(((Register)oldLow.Destination!).Version));
            Assert.That(((Register)useHigh.Operands[1]).Version, Is.EqualTo(((Register)high.Destination!).Version));
            Assert.That(((Register)useHigh.Operands[1]).Version, Is.Not.EqualTo(((Register)oldHigh.Destination!).Version));
        }
        finally
        {
            if (previous == null) app.MethodsByAddress.Remove(address); else app.MethodsByAddress[address] = previous;
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void LatePrototypeProvesOnlyLowScalarBits(bool wide)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var scalar = wide ? t.SystemDoubleType : t.SystemSingleType;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "LateReturn" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var caller = owner.InjectMethodContext("Caller", t.SystemVoidType, MethodAttributes.Static);
        var target = owner.InjectMethodContext("Target", scalar, MethodAttributes.Static);
        LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new(null, name), type);
        var result = L("RESULT"); var low = L("V0_L"); var high = L("V0_H"); var word = L("WORD", t.SystemUInt32Type);
        var call = new Instruction(0, OpCode.Call, target, result);
        var readLow = new Instruction(1, OpCode.ReadCallResult, low, call, new Immediate(0)) { NativeMemoryLane = new(16, 0, 8, false) };
        var readHigh = new Instruction(2, OpCode.ReadCallResult, high, call, new Immediate(0)) { NativeMemoryLane = new(16, 8, 8, false) };
        var highWord = new Instruction(3, OpCode.ExtractIntegerWord, word, t.SystemUInt32Type, low, new Immediate(4));
        caller.ControlFlowGraph = new([call, readLow, readHigh, highWord, new(4, OpCode.Return)]);
        caller.Locals = [result, low, high, word];
        Assert.That(CallResultRecovery.Run(caller), Is.True);
        Assert.That(readLow.NativeMemoryLane!.ByteCount, Is.EqualTo(wide ? 8 : 4));
        Assert.That(readHigh.OpCode, Is.EqualTo(OpCode.ReadCallResult), "the upper 64 bits are unspecified by the return prototype");
        IntegerWordExtractionRecovery.Run(caller);
        Assert.That(highWord.OpCode, wide ? Is.Not.EqualTo(OpCode.ExtractIntegerWord) : Is.EqualTo(OpCode.ExtractIntegerWord),
            "a float return does not prove or zero bits 63:32, while a double defines all 64 low bits");
    }
}
