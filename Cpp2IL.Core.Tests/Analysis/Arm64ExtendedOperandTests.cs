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

public class Arm64ExtendedOperandTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [Test, Combinatorial]
    public void ExtendedSubtractExecutesTruncationBeforeSignExtensionAndShift(
        [Values(0,1,2,3,4,5,6,7)] int option, [Values(0,3)] int shift, [Values(32,64)] int width)
    {
        // SUB W/X0,W/X0,W/X1,<extend> #shift. Include dirty high bits and Rd == Rn.
        var encoding = 0x4B210000U | (uint)option << 13 | (uint)shift << 10 | (width == 64 ? 0x80000000U : 0);
        var run = Emit(encoding, width);
        ulong[] inputs = [0, 1, 0x7F, 0x80, 0xFF, 0x8000, 0xFFFF, 0x80000000, 0xFFFFFFFF, 0x1234567887654381, ulong.MaxValue];
        foreach (var source in inputs)
        {
            var bits = Math.Min(8 << (option & 3), width);
            var masked = bits == 64 ? source : source & ((1UL << bits) - 1);
            var value = (option & 4) != 0 && bits < 64 ? unchecked((ulong)((long)(masked << (64-bits)) >> (64-bits))) : masked;
            var expected = unchecked(300UL - (value << shift));
            var actual = run.Invoke(null, [300UL, source]);
            Assert.That(actual, Is.EqualTo(width == 32 ? (object)(uint)expected : expected), $"{encoding:X8}, input={source:X16}");
        }
    }

    [TestCase(0x53001C20U, false, 8)] // UXTB W0,W1
    [TestCase(0x53003C20U, false, 16)] // UXTH W0,W1
    [TestCase(0x13001C20U, true, 8)] // SXTB W0,W1
    [TestCase(0x13003C20U, true, 16)] // SXTH W0,W1
    public void StandaloneExtensionDoesNotCopyTheWholeRegister(uint encoding, bool signed, int bits)
    {
        var run = Emit(encoding, 32);
        const ulong source = 0x123456788765F381;
        var low = source & ((1UL << bits) - 1);
        var expected = signed ? unchecked((uint)((long)(low << (64-bits)) >> (64-bits))) : (uint)low;
        Assert.That(run.Invoke(null, [0UL, source]), Is.EqualTo(expected));
    }

    private MethodInfo Emit(uint encoding, int width)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Extend"+Guid.NewGuid().ToString("N"),
            t.SystemObjectType, TypeAttributes.Public);
        var resultType = width == 32 ? t.SystemUInt32Type : t.SystemUInt64Type;
        var method = owner.InjectMethodContext("Run", resultType, MethodAttributes.Public | MethodAttributes.Static, t.SystemUInt64Type, t.SystemUInt64Type);
        var p = method.Parameters.Select((v,i) => new LocalVariable(v.ParameterName,new Register(null,"X"+i),v.ParameterType){ParameterIndex=i}).ToArray();
        method.ParameterLocals=[..p]; method.Locals=[..p]; method.AnalysisWarnings=[];
        var arm = Disassembler.Disassemble(BitConverter.GetBytes(encoding), 0xDDFDDC).ToList();
        List<Instruction> lifted=[];
        new NewArmV8InstructionSet().ConvertInstructionStatement(arm[0],arm,0,lifted,[],method);
        var registers = new Dictionary<string,LocalVariable>{{"X0",p[0]},{"X1",p[1]}};
        foreach(var instruction in lifted)
        {
            var dest=(Register)instruction.Operands[0];
            for(var i=1;i<instruction.Operands.Count;i++)
                if(instruction.Operands[i] is Register source) instruction.SetOperand(i,registers[source.Name]);
            var type = instruction.OpCode==OpCode.Convert ? (TypeAnalysisContext)instruction.Operands[1] : resultType;
            var local=new LocalVariable("v"+method.Locals.Count,dest,type);
            instruction.SetOperand(0,local); registers[dest.Name]=local; method.Locals.Add(local);
        }
        method.ControlFlowGraph=new([..lifted,new(-1,OpCode.Return,registers["X0"])]);
        return new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
    }
}
