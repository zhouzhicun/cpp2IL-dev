using System.Collections.Generic;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class CallResultControlFlowTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase("bare", 0)] [TestCase("bindings", 0)] [TestCase("effect", 1)]
    [TestCase("different_producer", 1)] [TestCase("value_return", 1)]
    public void ReturnBindingsDoNotHideTheCallThatTerminatesAnUnrestoredFrame(string shape, int warnings)
    {
        var method = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Flow", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, []);
        var call = new Instruction(1, OpCode.Call, new Immediate(4096), new Register(null, "X0"));
        List<Instruction> instructions = [new(0, OpCode.ShiftStack, new Immediate(-32)), call];
        if (shape != "bare")
            for (var lane = 0; lane < 4; lane++)
                instructions.Add(new(lane + 2, OpCode.ReadCallResult, new Register(null, "V" + lane),
                    shape == "different_producer" ? new Instruction(20, OpCode.Call, new Immediate(8192), new Register(null, "X0")) : call, new Immediate(lane)));
        if (shape == "effect") instructions.Add(new(6, OpCode.Move, new Register(null, "X9"), new Immediate(1)));
        instructions.Add(shape == "value_return" ? new(7, OpCode.Return, new Register(null, "X0")) : new(7, OpCode.Return));
        method.ControlFlowGraph = new ISILControlFlowGraph(instructions); method.AnalysisWarnings = []; method.ParameterOperands = [];
        StackAnalyzer.Analyze(method);
        Assert.That(method.AnalysisWarnings.Count, Is.EqualTo(warnings));
    }

    [TestCase(4, 0, "none", true)] [TestCase(4, 8, "none", true)]
    [TestCase(5, 8, "none", false)] [TestCase(4, 8, "move", false)]
    [TestCase(4, 8, "jump", false)] [TestCase(4, 8, "nop", false)]
    public void SyntheticBindingsPreserveTheExceptionLookaheadBudget(int nativeBlocks, int bindingBlocks, string actualWork, bool expected)
    {
        var guard = new Block(); var start = new Block(); var current = start;
        for (var i = 0; i < nativeBlocks; i++)
        {
            current.Instructions.Add(new(i, OpCode.Move, new Register(null, "X0"), new Immediate(i)));
            var next = new Block(); current.Successors.Add(next); next.Predecessors.Add(current); current = next;
        }
        var call = new Instruction(30, OpCode.Call, new Immediate(4096), new Register(null, "X0"));
        for (var i = 0; i < bindingBlocks; i++)
        {
            current.Instructions.Add(new(40 + i, OpCode.ReadCallResult, new Register(null, "V0"), call, new Immediate(0)));
            if (actualWork == "move") current.Instructions.Add(new(60 + i, OpCode.Move, new Register(null, "X0"), new Immediate(i)));
            if (actualWork == "nop") current.Instructions.Add(new(60 + i, OpCode.Nop));
            if (actualWork == "jump") current.Instructions.Add(new(60 + i, OpCode.Jump, new Immediate(i)));
            var next = new Block(); current.Successors.Add(next); next.Predecessors.Add(current); current = next;
        }
        Assert.That(ExceptionLandingPadRemover.LeadsToExceptionCode(start, [current], guard), Is.EqualTo(expected));
    }
}
