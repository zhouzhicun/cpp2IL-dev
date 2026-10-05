using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FiniteIntegerBranchRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private (MethodAnalysisContext Method, Instruction Compare, Instruction Phi) Create(
        long left = 0, long right = 9, long against = 1, OpCode code = OpCode.CheckEqual, int width = 32)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Finite" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, t.SystemBooleanType);
        var choose = new Register(null, "X0"); var value = new Register(null, "X8"); var flag = new Register(null, "FLAG");
        var alternative = new Instruction(3, OpCode.Move, value, new Immediate(right));
        var compare = new Instruction(4, code, flag, value, new Immediate(against)) { IntegerComparisonWidth = width };
        var result = new Register(null, "RESULT");
        var yes = new Instruction(8, OpCode.Move, result, new Immediate(1));
        method.ControlFlowGraph = new([
            new(0, OpCode.ConditionalJump, alternative, choose), new(1, OpCode.Move, value, new Immediate(left)),
            new(2, OpCode.Jump, compare), alternative, compare, new(5, OpCode.ConditionalJump, yes, flag),
            new(6, OpCode.Move, result, new Immediate(0)), new(7, OpCode.Return, result), yes, new(9, OpCode.Return, result)]);
        method.ParameterOperands = [choose]; method.AnalysisWarnings = [];
        method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method);
        return (method, compare, method.ControlFlowGraph.Instructions.Single(i => i.OpCode == OpCode.Phi
            && ReferenceEquals(i.Destination, compare.Operands[1])));
    }

    private MethodInfo Emit(MethodAnalysisContext method)
    {
        LocalVariables.ResolveTypesAndFields(method); SsaForm.Remove(method);
        CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
        return new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
    }

    [TestCase(0L, 9L, 1L, OpCode.CheckEqual, 32, false)]
    [TestCase(0L, 9L, 1L, OpCode.CheckNotEqual, 64, true)]
    [TestCase(-1L, -2L, 0L, OpCode.CheckLess, 32, true)]
    [TestCase(-1L, -2L, 0L, OpCode.CheckLessUnsigned, 32, false)]
    [TestCase(0L, 0x100000000L, 0L, OpCode.CheckEqual, 32, true)]
    [TestCase(long.MinValue, -1L, 0L, OpCode.CheckGreaterUnsigned, 64, true)]
    [TestCase(long.MinValue, -1L, 0L, OpCode.CheckGreater, 64, false)]
    public void ProvesEveryIncomingValueAndExecutes(long left, long right, long against, OpCode code, int width, bool expected)
    {
        var (method, compare, _) = Create(left, right, against, code, width);
        Assert.That(FiniteIntegerBranchRecovery.Run(method), Is.True);
        Assert.That(compare.OpCode, Is.EqualTo(OpCode.Nop).Or.EqualTo(OpCode.Move));
        Assert.That(FiniteIntegerBranchRecovery.Run(method), Is.False);
        var run = Emit(method);
        Assert.That(run.Invoke(null, [false]), Is.EqualTo(expected ? 1 : 0));
        Assert.That(run.Invoke(null, [true]), Is.EqualTo(expected ? 1 : 0));
    }

    [TestCase(0L, 9L, 9L, 32)]
    [TestCase(0L, 0x100000000L, 0L, 64)]
    [TestCase(0L, 9L, 1L, 0)]
    public void MixedResultsOrMissingWidthKeepBothEdges(long left, long right, long against, int width)
    {
        var (method, compare, _) = Create(left, right, against, width: width);
        Assert.That(FiniteIntegerBranchRecovery.Run(method), Is.False);
        Assert.That(compare.OpCode, Is.EqualTo(OpCode.CheckEqual));
    }

    [TestCase("unknown")] [TestCase("memory")] [TestCase("float")]
    [TestCase("mutable")] [TestCase("address")] [TestCase("stale-phi")]
    [TestCase("call-evidence")] [TestCase("pure-cycle")]
    public void InsufficientProducerEvidenceMustNotFold(string kind)
    {
        var (method, compare, phi) = Create();
        var local = (LocalVariable)phi.Operands[1];
        var definition = method.ControlFlowGraph!.Instructions.Single(i => ReferenceEquals(i.Destination, local));
        switch (kind)
        {
            case "unknown": definition.SetOperand(1, method.ParameterLocals[0]); break;
            case "memory": definition.MemoryAccessSize = 4; break;
            case "float": definition.FloatingMoveWidth = 32; break;
            case "call-evidence": definition.ResolvedCallName = "opaque"; break;
            case "mutable": method.ControlFlowGraph.EntryBlock.Instructions.Insert(0, new(-1, OpCode.Move, local, new Immediate(1))); break;
            case "address":
                method.ControlFlowGraph.EntryBlock.Instructions.Insert(0, new(-1, OpCode.Move,
                    new LocalVariable("pointer", new Register(null, "P")), new AddressOf(local))); break;
            case "stale-phi": phi.SetOperands(phi.Operands.Take(2).ToList()); break;
            case "pure-cycle": definition.SetOperand(1, local); break;
        }
        Assert.That(FiniteIntegerBranchRecovery.Run(method), Is.False);
        Assert.That(compare.OpCode, Is.EqualTo(OpCode.CheckEqual));
    }

    [TestCase(32, true)] [TestCase(64, false)]
    public void WordMoveZeroExtendsBeforeWideComparison(int width, bool folds)
    {
        var (method, compare, phi) = Create(0, 0x100000000, 0, width: 64);
        foreach (var input in phi.Operands.Skip(1))
            method.ControlFlowGraph!.Instructions.Single(i => ReferenceEquals(i.Destination, input)).IntegerMoveWidth = width;
        Assert.That(FiniteIntegerBranchRecovery.Run(method), Is.EqualTo(folds));
        if (!folds) Assert.That(compare.OpCode, Is.EqualTo(OpCode.CheckEqual));
    }

    [Test]
    public void NarrowingAfterPhiPreservesItsPossibleValues()
    {
        var (method, compare, phi) = Create(0, 9, 1);
        var block = method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(compare));
        var original = (LocalVariable)phi.Destination!;
        var narrowed = new LocalVariable("narrow", new Register(null, "NARROW"));
        method.Locals.Add(narrowed);
        block.Instructions.Insert(block.Instructions.IndexOf(compare), new(-1, OpCode.Convert,
            narrowed, _app.SystemTypes.SystemUInt32Type, original));
        compare.SetOperand(1, narrowed);
        Assert.That(FiniteIntegerBranchRecovery.Run(method), Is.True);
        Assert.That(Emit(method).Invoke(null, [true]), Is.EqualTo(0));
    }

    [TestCase(3, true)] [TestCase(16, true)] [TestCase(17, false)]
    public void NestedJoinsRespectFiniteSetBudget(int values, bool folds)
    {
        var (method, _, _) = Create();
        var choose = new Register(null, "X0"); var value = new Register(null, "X8"); var flag = new Register(null, "FLAG");
        var instructions = new List<Instruction> { new(0, OpCode.Move, value, new Immediate(0)) };
        for (var n = 1; n < values; n++)
        {
            var skip = new Instruction(instructions.Count + 2, OpCode.Nop);
            instructions.Add(new(instructions.Count, OpCode.ConditionalJump, skip, choose));
            instructions.Add(new(instructions.Count, OpCode.Move, value, new Immediate(n)));
            instructions.Add(skip);
        }
        instructions.Add(new(instructions.Count, OpCode.CheckEqual, flag, value, new Immediate(100)) { IntegerComparisonWidth = 32 });
        instructions.Add(new(instructions.Count, OpCode.Return, flag));
        method.ControlFlowGraph = new(instructions); method.ParameterOperands = [choose];
        method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method);
        Assert.That(FiniteIntegerBranchRecovery.Run(method), Is.EqualTo(folds));
    }

    [TestCase(false, true)] [TestCase(true, false)]
    public void LoopBackedgeMustBeIncludedInTheValueSet(bool backedgeMatches, bool folds)
    {
        var (method, _, _) = Create();
        var choose = new Register(null, "X0"); var value = new Register(null, "X8"); var flag = new Register(null, "FLAG");
        var compare = new Instruction(1, OpCode.CheckEqual, flag, value, new Immediate(1)) { IntegerComparisonWidth = 32 };
        var exit = new Instruction(6, OpCode.Return, value);
        method.ControlFlowGraph = new([
            new(0, OpCode.Move, value, new Immediate(0)), compare, new(2, OpCode.ConditionalJump, exit, flag),
            new(3, OpCode.ConditionalJump, exit, choose),
            new(4, OpCode.Move, value, new Immediate(backedgeMatches ? 1 : 9)), new(5, OpCode.Jump, compare), exit]);
        method.ParameterOperands = [choose]; method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method);
        Assert.That(FiniteIntegerBranchRecovery.Run(method), Is.EqualTo(folds));
        if (!folds) Assert.That(compare.OpCode, Is.EqualTo(OpCode.CheckEqual));
    }
}
