using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class UnsignedConditionRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private (MethodAnalysisContext Method, Instruction Combined, Instruction Zero, Instruction Difference, LocalVariable Left) Build(int width, bool greater, bool difference)
    {
        var t = _app.SystemTypes;
        var integer = width == 32 ? t.SystemUInt32Type : t.SystemUInt64Type;
        LocalVariable L(string name, TypeAnalysisContext type) => new(name, new Register(null, name), type);
        var a = L("a", integer); var b = L("b", integer);
        var less = L("less", t.SystemBooleanType); var zero = L("zero", t.SystemBooleanType);
        var sub = L("sub", integer); var carry = L("carry", t.SystemBooleanType);
        var borrow = L("borrow", t.SystemBooleanType); var nz = L("nz", t.SystemBooleanType);
        var result = L("result", t.SystemBooleanType);
        var subtract = new Instruction(1, OpCode.Subtract, sub, a, b) { IntegerArithmeticWidth = width };
        var equal = new Instruction(2, OpCode.CheckEqual, zero, difference ? sub : a, difference ? new Immediate(0) : b)
            { IntegerComparisonWidth = width };
        var combined = new Instruction(6, greater ? OpCode.And : OpCode.Or, result, greater ? carry : borrow, greater ? nz : zero);
        var instructions = new List<Instruction>
        {
            new(0, OpCode.CheckLessUnsigned, less, a, b) { IntegerComparisonWidth = width },
            subtract, equal,
            new(3, OpCode.Not, carry, less), new(4, OpCode.Not, borrow, carry),
            new(5, OpCode.Not, nz, zero), combined, new(7, OpCode.Return, result),
        };
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "UnsignedFlags",
            t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Compare", t.SystemBooleanType, MethodAttributes.Public | MethodAttributes.Static, integer, integer);
        method.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        method.ParameterLocals = [a, b]; method.Locals = [a, b, less, zero, sub, carry, borrow, nz, result]; method.AnalysisWarnings = [];
        for (var i = 0; i < 2; i++) method.ParameterLocals[i].Name = method.Parameters[i].ParameterName;
        return (method, combined, equal, subtract, a);
    }

    [TestCase(32, false, false)] [TestCase(32, false, true)]
    [TestCase(32, true, false)] [TestCase(32, true, true)]
    [TestCase(64, false, false)] [TestCase(64, false, true)]
    [TestCase(64, true, false)] [TestCase(64, true, true)]
    public void EmittedComparisonMatchesUnsignedOracle(int width, bool greater, bool difference)
    {
        var flow = Build(width, greater, difference);
        UnsignedConditionRecovery.Run(flow.Method.ControlFlowGraph!);
        Assert.That(flow.Combined.OpCode, Is.EqualTo(greater ? OpCode.CheckGreaterUnsigned : OpCode.CheckLessOrEqualUnsigned));
        Assert.That(flow.Combined.IntegerComparisonWidth, Is.EqualTo(width));
        DeadCodeEliminator.Run(flow.Method); LocalVariables.RemoveUnused(flow.Method);
        var run = new AggregateExecutionHarness(_app).Emit(flow.Method).GetMethod("Compare")!;
        ulong[] values = [0, 1, 2, 0x7FFFFFFF, 0x80000000, uint.MaxValue, 0x100000000, long.MaxValue, 0x8000000000000000, ulong.MaxValue];
        foreach (var a in values)
        foreach (var b in values)
        {
            var left = width == 32 ? (uint)a : a; var right = width == 32 ? (uint)b : b;
            object x = width == 32 ? (object)(uint)a : a; object y = width == 32 ? (object)(uint)b : b;
            Assert.That(run.Invoke(null, [x, y]), Is.EqualTo(greater ? left > right : left <= right));
        }
    }

    [TestCase("zero-width")] [TestCase("subtract-width")] [TestCase("different-operands")]
    [TestCase("clobber")] [TestCase("wrong-negation")]
    public void RejectsInsufficientOrConflictingEvidence(string conflict)
    {
        var flow = Build(64, false, true);
        switch (conflict)
        {
            case "zero-width": flow.Zero.IntegerComparisonWidth = 32; break;
            case "subtract-width": flow.Difference.IntegerArithmeticWidth = 32; break;
            case "different-operands": flow.Difference.SetOperand(2, new Immediate(9)); break;
            case "clobber":
                var block = flow.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(flow.Combined));
                block.Instructions.Insert(block.Instructions.IndexOf(flow.Combined), new(99, OpCode.Move, flow.Left, new Immediate(9)));
                block.Instructions.Insert(0, new(98, OpCode.Move, flow.Left, new Immediate(8)));
                break;
            case "wrong-negation": flow.Combined.OpCode = OpCode.And; break;
        }
        var before = flow.Combined.OpCode;
        UnsignedConditionRecovery.Run(flow.Method.ControlFlowGraph!);
        Assert.That(flow.Combined.OpCode, Is.EqualTo(before));
    }
}
