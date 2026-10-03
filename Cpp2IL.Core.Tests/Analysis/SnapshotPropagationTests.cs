using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class SnapshotPropagationTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [Test]
    public void ExecutedSnapshotSurvivesInputChanges(
        [Values("local", "array_index", "array_owner", "array_length")] string kind,
        [Values("straight", "branch", "loop")] string flow)
    {
        var integer = _app.SystemTypes.SystemInt32Type;
        var arrayType = new SzArrayTypeAnalysisContext(integer);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Snapshot" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Snapshot", integer, MethodAttributes.Static,
            arrayType, arrayType, integer, _app.SystemTypes.SystemBooleanType);
        LocalVariable P(int index) => new(method.Parameters[index].ParameterName, new Register(null, "ARG" + index), method.Parameters[index].ParameterType);
        var array = P(0); var other = P(1); var index = P(2); var skip = P(3);
        var saved = new LocalVariable("saved", new Register(null, "SAVED"), integer);
        var counter = new LocalVariable("counter", new Register(null, "COUNT"), integer);
        var done = new LocalVariable("done", new Register(null, "DONE"), _app.SystemTypes.SystemBooleanType);
        IOperand expression = kind switch { "local" => index, "array_length" => new ArrayLength(array), _ => new ArrayAccess(array, index) };
        var ret = new Instruction(9, OpCode.Return, saved);
        var update = kind is "array_owner" or "array_length"
            ? new Instruction(4, OpCode.Move, array, other) : new Instruction(4, OpCode.Move, index, Imm(0));
        var test = new Instruction(2, OpCode.CheckEqual, done, counter, Imm(0));
        List<Instruction> code = [new(0, OpCode.Move, saved, expression)];
        if (flow == "branch") code.Add(new(1, OpCode.ConditionalJump, ret, skip));
        if (flow == "loop") code.AddRange([new(1, OpCode.Move, counter, index), test, new(3, OpCode.ConditionalJump, ret, done)]);
        code.Add(update);
        if (flow == "loop") code.AddRange([new(5, OpCode.Subtract, counter, counter, Imm(1)), new(6, OpCode.Jump, test)]);
        code.Add(ret);
        method.ControlFlowGraph = new ISILControlFlowGraph(code);
        method.Locals = [array, other, index, skip, saved, counter, done]; method.ParameterLocals = [array, other, index, skip]; method.AnalysisWarnings = [];
        Simplifier.Simplify(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Snapshot")!;
        var random = new Random(247);
        for (var i = 0; i < 3000; i++)
        {
            var input = Enumerable.Range(0, 1 + i % 11).Select(_ => random.Next(int.MinValue, int.MaxValue)).ToArray();
            var replacement = Enumerable.Range(0, 12 + i % 5).Select(_ => random.Next(int.MinValue, int.MaxValue)).ToArray();
            var at = i % input.Length;
            var expected = kind == "local" ? at : kind == "array_length" ? input.Length : input[at];
            Assert.That(run.Invoke(null, [input, replacement, at, i % 2 == 0]), Is.EqualTo(expected), $"case {i}");
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void RawMemorySnapshotKeepsOriginalBaseAndIndex(bool changeIndex)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "RawSnapshot", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var integer = _app.SystemTypes.SystemInt32Type;
        var method = owner.InjectMethodContext("Test", integer, MethodAttributes.Static);
        LocalVariable L(string name) => new(name, new Register(null, name), integer);
        var pointer = L("pointer"); var index = L("index"); var saved = L("saved");
        var load = new Instruction(0, OpCode.Move, saved, new MemoryOperand(pointer, index, 0, 4)) { MemoryAccessSize = 4 };
        var changed = changeIndex ? index : pointer;
        var ret = new Instruction(2, OpCode.Return, saved);
        method.ControlFlowGraph = new ISILControlFlowGraph([load, new(1, OpCode.Subtract, changed, changed, Imm(4)), ret]);
        method.Locals = [pointer, index, saved]; method.ParameterLocals = [];
        Simplifier.Simplify(method);
        Assert.That(ret.Operands[0], Is.SameAs(saved));
        Assert.That(method.ControlFlowGraph.Instructions.Contains(load), Is.True);
    }
}
