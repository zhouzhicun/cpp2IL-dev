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
public class Arm64AdditionFlagTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static Register R(string name) => new(null, name);
    [Test]
    public void FiniteWidthAdditionProducesAllFourNativeFlags([Values(32,64)] int width,
        [Values("left", "right", "discard", "immediate", "immediate-discard", "conditional-register", "conditional-immediate")] string form) => Execute(width, form, false);
    [Test]
    public void FlagCalculationsDoNotChangeTheArithmeticDestination([Values(32,64)] int width, [Values("left", "right", "immediate")] string form) => Execute(width, form, true);
    [Test]
    public void NativeConditionsConsumeFiniteWidthAdditionFlags([Values(32,64)] int width,
        [Values(0,1,2,3,4,5,6,7,8,9,10,11,12,13)] int condition) => Execute(width, "left", false, condition);
    private void Execute(int width, string form, bool returnValue, int conditionCode = -1)
    {
        uint word = form switch { "left" => 0x2B010000, "right" => 0x2B010001, "discard" => 0x2B01001F,
            "immediate" => 0x31017C00, "immediate-discard" => 0x31017C1F,
            "conditional-register" => 0x3A41000A, _ => 0x3A45080A };
        if (width == 64) word |= 0x80000000;
        var bytes = BitConverter.GetBytes(word);
        if (conditionCode >= 0) bytes = bytes.Concat(BitConverter.GetBytes(0x1A9F07E3U | ((uint)(conditionCode ^ 1) << 12))).ToArray(); // CSET W3,cond
        var native = Disassembler.Disassemble(bytes, 0x9000).ToList();
        var conditional = form.StartsWith("conditional");
        Assert.That(native[0].Mnemonic.ToString(), Is.EqualTo(conditional ? "CCMN" : "ADDS"));
        if (conditionCode >= 0) Assert.That(native[1].Mnemonic.ToString(), Is.EqualTo("CSET"));
        var t = _app.SystemTypes; var integer = width == 32 ? t.SystemInt32Type : t.SystemInt64Type;
        var method = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "AdditionFlags" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public)
            .InjectMethodContext("Run", returnValue ? integer : t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, integer, integer, t.SystemBooleanType);
        method.ParameterOperands = [R("X0"), R("X1"), R("X2")]; method.AnalysisWarnings = [];
        List<Instruction> body = [new(0, OpCode.Move, R("Z"), R("X2"))];
        var instructionSet = new NewArmV8InstructionSet();
        for (var i = 0; i < native.Count; i++) instructionSet.ConvertInstructionStatement(native[i], native, i, body, [], method);
        foreach (var branch in body.Where(i => i.OpCode is OpCode.Jump or OpCode.ConditionalJump && i.Operands[0] is Immediate).ToArray())
            branch.SetOperand(0, body.First(i => i.Address == ((Immediate)branch.Operands[0]).UnsignedValue));
        if (!returnValue && conditionCode < 0)
        {
            void Add(OpCode op, string result, IOperand a, IOperand b) => body.Add(new(body.Count, op, R(result), a, b) { IntegerArithmeticWidth = 32, IntegerShiftWidth = op == OpCode.ShiftLeft ? 32 : 0 });
            Add(OpCode.ShiftLeft, "NZ_N", R("N"), new Immediate(3)); Add(OpCode.ShiftLeft, "NZ_Z", R("Z"), new Immediate(2)); Add(OpCode.ShiftLeft, "NZ_C", R("C"), new Immediate(1));
            Add(OpCode.Or, "NZ_1", R("NZ_N"), R("NZ_Z")); Add(OpCode.Or, "NZ_2", R("NZ_1"), R("NZ_C")); Add(OpCode.Or, "NZCV", R("NZ_2"), R("V"));
        }
        body.Add(new(body.Count, OpCode.Return, R(conditionCode >= 0 ? "X3" : returnValue ? form == "right" ? "X1" : "X0" : "NZCV")));
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ControlFlowGraph = new ISILControlFlowGraph(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method); LocalVariables.ResolveTypesAndFields(method);
        for (var i = 0; i < 4; i++) { FlagConditionRecovery.Run(method); ConstantFolder.Run(method); SsaSimplifier.Run(method); LocalVariables.PropagateTypes(method); }
        DeadCodeEliminator.Run(method); SsaForm.Remove(method); CopyCoalescer.Run(method); Simplifier.Simplify(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var mask = width == 32 ? uint.MaxValue : ulong.MaxValue; var sign = 1UL << (width - 1);
        ulong[] edges = [0, 1, 5, 95, sign - 1, sign, sign + 1, mask - 1, mask]; var random = new Random(374 + width);
        for (var trial = 0; trial < 3000; trial++)
        {
            ulong Next() => unchecked((ulong)random.NextInt64(long.MinValue, long.MaxValue)) & mask;
            var a = trial < edges.Length * edges.Length ? edges[trial / edges.Length] : Next(); var inputB = trial < edges.Length * edges.Length ? edges[trial % edges.Length] : Next();
            var b = form.Contains("immediate") ? conditional ? 5UL : 95UL : inputB;
            var condition = trial % 2 == 0; var wide = (UInt128)a + b; var wrapped = (ulong)wide & mask;
            Int128 Signed(ulong value) => (value & sign) == 0 ? (Int128)value : (Int128)value - ((Int128)1 << width);
            var signed = Signed(a) + Signed(b); var overflow = signed < -((Int128)1 << (width - 1)) || signed >= ((Int128)1 << (width - 1));
            var flags = (wrapped >= sign ? 8 : 0) | (wrapped == 0 ? 4 : 0) | ((wide >> width) != 0 ? 2 : 0) | (overflow ? 1 : 0);
            if (conditional && !condition) flags = 10;
            object first = width == 32 ? (object)unchecked((int)a) : unchecked((long)a); object second = width == 32 ? (object)unchecked((int)inputB) : unchecked((long)inputB);
            object expected = returnValue ? width == 32 ? (object)unchecked((int)wrapped) : unchecked((long)wrapped) : flags;
            if (conditionCode >= 0)
            {
                var n = (flags & 8) != 0; var z = (flags & 4) != 0; var c = (flags & 2) != 0; var v = (flags & 1) != 0;
                var selected = conditionCode switch { 0 => z, 1 => !z, 2 => c, 3 => !c, 4 => n, 5 => !n, 6 => v, 7 => !v,
                    8 => c && !z, 9 => !c || z, 10 => n == v, 11 => n != v, 12 => !z && n == v, _ => z || n != v };
                expected = selected ? 1 : 0;
            }
            Assert.That(run.Invoke(null, [first, second, condition]), Is.EqualTo(expected), $"{width}/{form}/{returnValue}: {a:X}+{b:X} condition={condition}");
        }
    }
}
