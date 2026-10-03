using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Pipeline;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ConstantBranchSsaTests
{
    [TestCase(0, false)] [TestCase(1, false)] [TestCase(0, true)] [TestCase(1, true)] [TestCase(-1, false)]
    public void FeasibleEdgesKeepTheirOwnPhiValueAndOriginalEvidence(int condition, bool reversePredecessors)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Conditional", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Select", app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static);
        LocalVariable Local(string name) => new(name, new Register(null, name), app.SystemTypes.SystemInt32Type);
        var left = Local("left"); var right = Local("right"); var merged = Local("merged");
        var leftMove = new Instruction(1, OpCode.Move, left, new Immediate(50)) { Address = 0x1004 };
        var rightMove = new Instruction(3, OpCode.Move, right, new Immediate(90)) { Address = 0x100C };
        var ret = new Instruction(5, OpCode.Return, merged);
        List<Instruction> instructions = [new(0, OpCode.ConditionalJump, rightMove, condition < 0 ? Local("unknown") : new Immediate(condition)),
            leftMove, new(2, OpCode.Jump, ret), rightMove, new(4, OpCode.Jump, ret), ret];
        method.ControlFlowGraph = new(instructions); method.ParameterLocals = []; method.Locals = [left, right, merged]; method.AnalysisWarnings = [];
        var cfg = method.ControlFlowGraph; var join = cfg.FindBlockByInstruction(ret)!;
        if (reversePredecessors) join.Predecessors.Reverse();
        var operands = new List<IOperand> { merged };
        operands.AddRange(join.Predecessors.Select(b => b.Instructions.Contains(leftMove) ? left : right));
        var phi = new Instruction(-1, OpCode.Phi, operands); join.Instructions.Insert(0, phi);
        var archive = new InstructionEvidenceArchive(instructions);
        archive.BeginStage(cfg, "constant-edges"); ConstantBranchFolder.RunSsa(method); archive.EndStage();
        Assert.That(archive.Original.Any(i => i.Address == 0x1004), Is.True);
        Assert.That(archive.Original.Any(i => i.Address == 0x100C), Is.True);
        if (condition < 0)
        {
            Assert.That(phi.OpCode, Is.EqualTo(OpCode.Phi));
            Assert.That(join.Predecessors.Count, Is.EqualTo(2));
            return;
        }
        Assert.That(phi.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(phi.Operands[1], Is.SameAs(condition == 0 ? left : right));
        Assert.That(cfg.Instructions.Contains(condition == 0 ? rightMove : leftMove), Is.False);
        SsaSimplifier.Run(method);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Select")!;
        Assert.That(run.Invoke(null, null), Is.EqualTo(condition == 0 ? 50 : 90));
    }
}
