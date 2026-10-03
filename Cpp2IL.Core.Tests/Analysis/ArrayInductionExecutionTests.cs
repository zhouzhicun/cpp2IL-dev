using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ArrayInductionExecutionTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [Test]
    public void ExecutedRecurrencePreservesLoadsStoresAndBothDirections([Values] bool descending,
        [Values("word", "wide", "native")] string indexKind, [Values] bool subtract)
    {
        var (method, load) = Build(descending, indexKind, subtract);
        Assert.That(ArrayPointerInductionRecovery.Run(method), Is.True);
        Assert.That(load.Operands[1], Is.TypeOf<ArrayAccess>());
        Assert.That(ArrayPointerInductionRecovery.Run(method), Is.False);
        SsaForm.Remove(method); CopyCoalescer.Run(method); Simplifier.Simplify(method); DeadCodeEliminator.Run(method);
        LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Walk")!;
        var random = new Random(248);
        for (var i = 0; i < 3000; i++)
        {
            var values = Enumerable.Range(0, 1 + i % 17).Select(_ => random.Next(int.MinValue, int.MaxValue)).ToArray();
            var expected = values.ToArray(); var count = i % (values.Length + 1); var start = descending ? values.Length - 1 : 0;
            var sum = 0;
            for (var n = 0; n < count; n++) { var at = start + (descending ? -n : n); sum = unchecked(sum + expected[at]); expected[at] = unchecked(expected[at] + 1); }
            Assert.That(run.Invoke(null, [values, start, count]), Is.EqualTo(sum));
            Assert.That(values, Is.EqualTo(expected));
        }
    }

    [TestCase("unknown_width")] [TestCase("partial_width")] [TestCase("cross_element")]
    [TestCase("ordered")] [TestCase("escape")] [TestCase("wrong_step")]
    [TestCase("wrong_header")] [TestCase("unknown_index")] [TestCase("wide_arithmetic")]
    public void RejectsUnprovedRecurrencesWithoutPartialRewrite(string boundary)
    {
        var (method, load) = Build(true, boundary == "wide_arithmetic" ? "wide" : "native", false);
        var instructions = method.ControlFlowGraph!.Instructions.ToArray();
        if (boundary == "unknown_width") load.MemoryAccessSize = 0;
        if (boundary == "partial_width") load.MemoryAccessSize = 2;
        if (boundary == "cross_element") load.MemoryAccessSize = 8;
        if (boundary == "ordered") load.NativeMemoryAccess = new(4, 32, false, false, true);
        if (boundary == "escape") instructions.Single(i => i.OpCode == OpCode.Return).SetOperand(0, ((MemoryOperand)load.Operands[1]).Base!);
        if (boundary == "wrong_step") instructions.Single(i => i.Destination is LocalVariable { Name: "next" }).SetOperand(2, Imm(-3));
        if (boundary == "wrong_header") instructions.Single(i => i.Destination is LocalVariable { Name: "initial" }).SetOperand(2, Imm(4 * _app.Binary.PointerSizeBytes + 1));
        if (boundary == "unknown_index") instructions.Single(i => i.Destination is LocalVariable { Name: "index" }).IntegerArithmeticWidth = 0;
        if (boundary == "wide_arithmetic")
        {
            var widening = instructions.Single(i => i.OpCode == OpCode.Convert);
            widening.OpCode = OpCode.Add; widening.SetOperands(widening.Operands[0], method.ParameterLocals[1], Imm(0));
            widening.IntegerArithmeticWidth = 64;
        }
        var before = string.Join("\n", instructions);
        Assert.That(ArrayPointerInductionRecovery.Run(method), Is.False);
        Assert.That(string.Join("\n", method.ControlFlowGraph.Instructions), Is.EqualTo(before));
    }

    private (MethodAnalysisContext, Instruction) Build(bool descending, string indexKind, bool subtract)
    {
        var integer = _app.SystemTypes.SystemInt32Type; var arrayType = new SzArrayTypeAnalysisContext(integer);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Recurrence" + Guid.NewGuid().ToString("N"), _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Walk", integer, MethodAttributes.Static, arrayType, integer, integer);
        LocalVariable P(int n) => new(method.Parameters[n].ParameterName, new Register(null, "ARG" + n), method.Parameters[n].ParameterType);
        LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
        var array = P(0); var start = P(1); var count = P(2); var index = L("index", indexKind == "native" ? null : integer);
        var wide = L("wide", _app.SystemTypes.SystemInt64Type); var shifted = L("shifted"); var address = L("address"); var initial = L("initial");
        var pointer = L("pointer"); var next = L("next"); var value = L("value", integer); var update = L("update", integer);
        var sum = L("sum", integer); var sumNext = L("sumNext", integer); var n = L("n", integer); var nNext = L("nNext", integer);
        var done = L("done", _app.SystemTypes.SystemBooleanType);
        var cfg = new ISILControlFlowGraph([]);
        var pre = new Block { ID = 2 }; var header = new Block { ID = 3 }; var body = new Block { ID = 4 }; var exit = new Block { ID = 5 };
        pre.Instructions.Add(new(-1, OpCode.Add, index, start, Imm(0)) { IntegerArithmeticWidth = 32 });
        if (indexKind == "wide") pre.Instructions.Add(new(-1, OpCode.Convert, wide, _app.SystemTypes.SystemInt64Type, index));
        pre.Instructions.AddRange([new(-1, OpCode.ShiftLeft, shifted, indexKind == "wide" ? wide : index, Imm(2)),
            new(-1, OpCode.Add, address, array, shifted), new(-1, OpCode.Add, initial, address, Imm(4 * _app.Binary.PointerSizeBytes)), new(-1, OpCode.Jump, header)]);
        header.Instructions.AddRange([new(-1, OpCode.Phi, pointer, initial, next), new(-1, OpCode.Phi, sum, Imm(0), sumNext),
            new(-1, OpCode.Phi, n, Imm(0), nNext), new(-1, OpCode.CheckGreaterOrEqual, done, n, count), new(-1, OpCode.ConditionalJump, exit, done)]);
        var load = new Instruction(-1, OpCode.Move, value, new MemoryOperand(pointer)) { MemoryAccessSize = 4 };
        body.Instructions.AddRange([load, new(-1, OpCode.Add, sumNext, sum, value), new(-1, OpCode.Add, update, value, Imm(1)),
            new(-1, OpCode.Move, new MemoryOperand(pointer), update) { MemoryAccessSize = 4 },
            new(-1, subtract ? OpCode.Subtract : OpCode.Add, next, pointer, Imm((descending ? -4 : 4) * (subtract ? -1 : 1))),
            new(-1, OpCode.Add, nNext, n, Imm(1)), new(-1, OpCode.Jump, header)]);
        exit.Instructions.Add(new(-1, OpCode.Return, sum));
        void Edge(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }
        Edge(cfg.EntryBlock, pre); Edge(pre, header); Edge(header, body); Edge(header, exit); Edge(body, header); Edge(exit, cfg.ExitBlock);
        cfg.Blocks.AddRange([pre, header, body, exit]); method.ControlFlowGraph = cfg;
        method.ParameterLocals = [array, start, count]; method.Locals = [array, start, count, index, wide, shifted, address, initial, pointer, next, value, update, sum, sumNext, n, nNext, done];
        method.AnalysisWarnings = []; return (method, load);
    }
}
