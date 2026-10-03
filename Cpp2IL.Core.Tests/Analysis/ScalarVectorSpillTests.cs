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

public class ScalarVectorSpillTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase(false)] [TestCase(true)]
    public void ScalarArithmeticCanBeSpilledAndReloadedThroughQRegisters(bool wide)
    {
        var type = wide ? _app.SystemTypes.SystemDoubleType : _app.SystemTypes.SystemSingleType;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "ScalarSpill" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Static | MethodAttributes.Public, type, type);
        // FMUL S5/S8/S9 (or D5/D8/D9), STR Q5,[SP], LDR Q2,[SP].
        uint[] words = [wide ? 0x1E690905U : 0x1E290905U, 0x3D8003E5U, 0x3DC003E2U];
        var bytes = words.SelectMany(BitConverter.GetBytes).ToArray(); method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
        List<Instruction> body = [];
        var lifter = new NewArmV8InstructionSet();
        for (var index = 0; index < native.Count; index++) lifter.ConvertInstructionStatement(native[index], native, index, body, [], method);
        var arithmetic = body.Single(i => i.OpCode == OpCode.Multiply);
        var spill = body.First(i => i.Operands[0] is StackOffset);
        var low = body.FirstOrDefault(i => i is { OpCode: OpCode.Move, Operands: [Register { Name: "V5_L" }, Register { Name: "V5" }] });
        Assert.That(low, Is.Not.Null, "STR Q5 must capture the executed scalar result in its low half");
        Assert.That(body.IndexOf(low!), Is.GreaterThan(body.IndexOf(arithmetic)).And.LessThan(body.IndexOf(spill)));
        foreach (var instruction in body)
        {
            // Model the two resolved stack slots as separate locals; exercise the real
            // scalar result aliases, SSA, type recovery and CIL emission around them.
            for (var i = 0; i < instruction.Operands.Count; i++)
                if (instruction.Operands[i] is StackOffset slot) instruction.SetOperand(i, new Register(null, "FRAME" + slot.Offset));
            instruction.MemoryAccessSize = 0; instruction.NativeMemoryAccess = null; instruction.NativeMemoryLane = null;
        }
        body.Add(new(body.Count, OpCode.Return, new Register(null, "V2")));
        method.ParameterOperands = [new Register(null, "V8"), new Register(null, "V9")]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method); LocalVariables.ResolveTypesAndFields(method);
        SsaForm.Remove(method); Simplifier.Simplify(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        object a = wide ? (object)1.25d : 1.25f; object b = wide ? (object)6d : 6f;
        Assert.That(run.Invoke(null, [a, b]), Is.EqualTo(wide ? (object)7.5d : 7.5f));
    }
}
