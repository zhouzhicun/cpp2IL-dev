using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class CarryArithmeticTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [Test, Combinatorial]
    public void NativeAddWithCarryMatchesUnboundedArithmetic(
        [Values] bool word, [Values] bool subtract, [Values] bool flags, [Values] bool overlap,
        [Values("RESULT", "N", "Z", "C", "V")] string observed)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Carry" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", observed == "RESULT" ? t.SystemUInt64Type : t.SystemBooleanType,
            MethodAttributes.Public | MethodAttributes.Static, t.SystemUInt64Type, t.SystemUInt64Type, t.SystemBooleanType);
        uint rd = overlap ? 1U : 0U;
        var encoded = 0x1A000000U | (word ? 0U : 0x80000000U) | (subtract ? 0x40000000U : 0U)
            | (flags ? 0x20000000U : 0U) | 2U << 16 | 1U << 5 | rd;
        var bytes = BitConverter.GetBytes(encoded); method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
        List<Instruction> body = [new(0, OpCode.Move, new Register(null, "N"), new Immediate(0)),
            new(1, OpCode.Move, new Register(null, "Z"), new Immediate(1)), new(2, OpCode.Move, new Register(null, "V"), new Immediate(1))];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        Assert.That(body.Any(i => i.OpCode == OpCode.NotImplemented), Is.False);
        body.Add(new(-1, OpCode.Return, new Register(null, observed == "RESULT" ? "X" + rd : observed)));
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ParameterOperands = [new Register(null, "X1"), new Register(null, "X2"), new Register(null, "C")];
        method.AnalysisWarnings = []; method.ControlFlowGraph = new(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method); LocalVariables.ResolveTypesAndFields(method);
        SsaSimplifier.Run(method); DeadCodeEliminator.Run(method);
        SsaForm.Remove(method); CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var width = word ? 32 : 64; var modulus = BigInteger.One << width; var sign = modulus >> 1; var mask = modulus - 1;
        ulong[] values = [0, 1, 2, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x100000000, 0x7FFFFFFFFFFFFFFF, 0x8000000000000000, ulong.MaxValue];
        foreach (var a in values)
        foreach (var b in values)
        foreach (var carry in new[] { false, true })
        {
            var left = (BigInteger)a & mask; var right = (BigInteger)b & mask;
            var unsignedSum = left + (subtract ? mask - right : right) + (carry ? 1 : 0);
            var result = unsignedSum & mask;
            var signedLeft = left >= sign ? left - modulus : left;
            var signedRight = right >= sign ? right - modulus : right;
            var signedSum = subtract ? signedLeft - signedRight - (carry ? 0 : 1) : signedLeft + signedRight + (carry ? 1 : 0);
            object expected = observed == "RESULT" ? (object)(ulong)result : !flags ? observed switch
                { "N" => false, "C" => carry, _ => true } : observed switch
                { "N" => result >= sign, "Z" => result.IsZero, "C" => unsignedSum >= modulus, _ => signedSum < -sign || signedSum >= sign };
            Assert.That(run.Invoke(null, [a, b, carry]), Is.EqualTo(expected), $"a={a:X16}, b={b:X16}, C={carry}, observation={observed}");
        }
    }
}
