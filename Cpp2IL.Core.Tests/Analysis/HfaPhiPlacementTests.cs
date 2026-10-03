using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Idioms;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class HfaPhiPlacementTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load()
    {
        _app = TestGameLoader.LoadSimple2019Game();
        ScalarAbsoluteDifferenceTests.BindAbsoluteMetadata(_app);
    }

    [TestCase(false)] [TestCase(true)]
    public void PhiPackingRequiresEveryOtherLaneToExistOnIncomingEdges(bool producedBeforeBranch)
    {
        var type = _app.AllTypes.First(t => t.FullName == "UnityEngine.Vector3");
        var single = _app.SystemTypes.SystemSingleType;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "PhiPack" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static, single, _app.SystemTypes.SystemBooleanType);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "INPUT"), single);
        var choice = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "CHOICE"), _app.SystemTypes.SystemBooleanType);
        LocalVariable L(string name) => new(name, new Register(null, name), single);
        var a = L("a"); var b = L("b"); var merged = L("merged"); var late = L("late");
        var result = new LocalVariable("result", new Register(null, "RESULT"), type);
        var absolute = Cpp2IL.Core.InstructionSets.NewArmV8InstructionSet.FindMathMethod(method, "Abs", 1, true)!;
        var produce = new Instruction(1, OpCode.Call, absolute, late, input);
        var second = new Instruction(5, OpCode.Move, b, new FloatLiteral(2));
        var phi = new Instruction(6, OpCode.Phi, merged, a, b);
        var branch = new Instruction(2, OpCode.ConditionalJump, second, choice);
        var pack = new Instruction(8, OpCode.PackFloatAggregate, result, type, late, new FloatLiteral(0), merged);
        var code = new System.Collections.Generic.List<Instruction>();
        if (producedBeforeBranch) code.Add(produce);
        code.AddRange([branch, new(3, OpCode.Move, a, new FloatLiteral(1)), new(4, OpCode.Jump, phi), second, phi]);
        if (!producedBeforeBranch) code.Add(produce);
        code.AddRange([pack, new(9, OpCode.Return, result)]);
        method.ControlFlowGraph = new(code); method.ParameterLocals = [input, choice];
        var join = method.ControlFlowGraph.Blocks.Single(block => block.Instructions.Contains(phi));
        phi.SetOperands(new IOperand[] { merged }.Concat(join.Predecessors.Select(block =>
            block.Instructions.Contains(second) ? (IOperand)b : a)).ToList());
        method.Locals = [input, choice, a, b, merged, late, result]; method.AnalysisWarnings = [];
        var before = string.Join("\n", method.ControlFlowGraph.Instructions);
        var context = new MatchContext(method) { Current = pack };
        Assert.That(new HfaArgument().Rewrite(pack, context), Is.EqualTo(producedBeforeBranch));
        if (producedBeforeBranch) return;
        Assert.That(string.Join("\n", method.ControlFlowGraph.Instructions), Is.EqualTo(before), "failed speculation must leave no constructions in predecessor blocks");
        Assert.That(HfaValueRecovery.Run(method), Is.True);
        SsaForm.Remove(method); LocalVariables.RemoveUnused(method);
        var harness = new AggregateExecutionHarness(_app);
        ScalarAbsoluteDifferenceTests.BindAbsoluteMetadata(_app, harness);
        var run = harness.Emit(method).GetMethod("Run")!;
        foreach (var takeSecond in new[] { false, true })
        {
            var returned = run.Invoke(null, [-5f, takeSecond])!;
            Assert.That(returned.GetType().GetField("x")!.GetValue(returned), Is.EqualTo(5f));
            Assert.That(returned.GetType().GetField("z")!.GetValue(returned), Is.EqualTo(takeSecond ? 2f : 1f));
        }
    }
}
