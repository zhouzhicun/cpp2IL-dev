using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FramePhiDependencyTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, string register, TypeAnalysisContext? type = null, int version = 0)
        => new(name, new Register(null, register, version), type);
    private sealed record Flow(MethodAnalysisContext Method, Instruction RootPhi, Instruction CellPhi, Instruction Read, Instruction[] Writes);
    private Flow Build(bool addressed, bool rootFirst)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "FrameJoin" + Guid.NewGuid().ToString("N"), t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("Prefix", t.SystemInt64Type, FieldAttributes.Public);
        owner.InjectFieldContext("Current", t.SystemObjectType, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var method = owner.InjectMethodContext("Run", t.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static, type, type, t.SystemBooleanType);
        var args = method.Parameters.Select((p, i) => L(p.ParameterName, "ARG" + i, p.ParameterType)).ToArray();
        var cfg = new ISILControlFlowGraph([]); method.ControlFlowGraph = cfg;
        var choose = new Block { ID = 2 }; var left = new Block { ID = 3 }; var right = new Block { ID = 4 }; var join = new Block { ID = 5 };
        cfg.Blocks.AddRange([choose, left, right, join]);
        void Edge(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        Edge(cfg.EntryBlock, choose); Edge(choose, left); Edge(choose, right); Edge(left, join); Edge(right, join); Edge(join, cfg.ExitBlock);
        choose.Instructions = [new(-1, OpCode.ConditionalJump, left, args[2])];
        var roots = Enumerable.Range(1, 3).Select(i => L("frame" + i, "stack_-40", type, i)).ToArray();
        var cells = Enumerable.Range(1, 3).Select(i => L("cell" + i, "stack_-38", t.SystemObjectType, i)).ToArray();
        var writes = new[] { new Instruction(10, OpCode.Move, roots[0], args[0]) { AggregateStoreSize = 16 }, new Instruction(20, OpCode.Move, roots[1], args[1]) { AggregateStoreSize = 16 } };
        left.Instructions = [writes[0], new(-1, OpCode.Jump, join)]; right.Instructions = [writes[1], new(-1, OpCode.Jump, join)];
        var rootPhi = new Instruction(30, OpCode.Phi, roots[2], roots[0], roots[1]);
        var cellPhi = new Instruction(31, OpCode.Phi, cells[2], cells[0], cells[1]);
        join.Instructions = rootFirst ? [rootPhi, cellPhi] : [cellPhi, rootPhi];
        var result = L("result", "RESULT", t.SystemObjectType);
        var read = new Instruction(32, OpCode.Move, result, cells[2]) { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
        if (addressed)
        {
            var pointer = L("pointer", "POINTER", new ByRefTypeAnalysisContext(t.SystemObjectType));
            read.SetOperands(pointer, new AddressOf(cells[2]));
            join.Instructions.Add(read);
            join.Instructions.Add(new(33, OpCode.Move, result, new MemoryOperand(pointer)) { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) });
        }
        else join.Instructions.Add(read);
        join.Instructions.Add(new(34, OpCode.Return, result));
        method.ParameterLocals = args.ToList(); method.AnalysisWarnings = [];
        method.Locals = cfg.Instructions.SelectMany(MatchContext.ReadLocals).Concat(cfg.Instructions.Select(i => i.Destination).OfType<LocalVariable>()).Concat(args).Distinct().ToList();
        foreach (var block in cfg.Blocks) block.CalculateBlockType();
        return new(method, rootPhi, cellPhi, read, writes);
    }

    [Test]
    public void InteriorReadKeepsTheWholeSelectedAggregate([Values(false, true)] bool addressed, [Values(false, true)] bool rootFirst)
    {
        var f = Build(addressed, rootFirst);
        DeadCodeEliminator.Run(f.Method);
        Assert.That(f.RootPhi.OpCode, Is.EqualTo(OpCode.Phi), "interior reads depend on the selected whole value");
        StructSlotFieldTyping.Run(f.Method);
        Assert.That(f.Read.Operands[1] is FieldReference or AddressOf { Target: FieldReference }, Is.True);
        for (var round = 0; round < 3; round++)
        {
            PointerStoreFolding.Run(f.Method); LocalVariables.ResolveTypesAndFields(f.Method);
            SsaSimplifier.Run(f.Method); DeadCodeEliminator.Run(f.Method);
        }
        SsaForm.Remove(f.Method); CopyCoalescer.Run(f.Method); Simplifier.Simplify(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        var random = new Random(366);
        for (var trial = 0; trial < 3000; trial++)
        {
            var a = Activator.CreateInstance(run.GetParameters()[0].ParameterType)!;
            var b = Activator.CreateInstance(a.GetType())!;
            var left = trial % 7 == 0 ? null : new object(); var right = trial % 11 == 0 ? null : new object();
            a.GetType().GetField("Current")!.SetValue(a, left); b.GetType().GetField("Current")!.SetValue(b, right);
            a.GetType().GetField("Prefix")!.SetValue(a, random.NextInt64()); b.GetType().GetField("Prefix")!.SetValue(b, random.NextInt64());
            var choice = trial % 2 == 0;
            Assert.That(run.Invoke(null, [a, b, choice]), Is.SameAs(choice ? left : right));
            Assert.That(a.GetType().GetField("Current")!.GetValue(a), Is.SameAs(left));
            Assert.That(b.GetType().GetField("Current")!.GetValue(b), Is.SameAs(right));
        }
    }

    [TestCase("unknown-extent")] [TestCase("past-end")] [TestCase("before-start")]
    [TestCase("bad-root-phi")] [TestCase("bad-cell-phi")] [TestCase("dead-cell")]
    public void UnrelatedOrUnusedCellsDoNotRetainWholeValues(string shape)
    {
        var f = Build(false, true);
        switch (shape)
        {
            case "unknown-extent": foreach (var write in f.Writes) write.AggregateStoreSize = 0; break;
            case "past-end": case "before-start":
                var cell = (LocalVariable)f.CellPhi.Operands[0];
                var replacement = L("outside", shape == "past-end" ? "stack_-30" : "stack_-48", cell.Type, 3);
                f.CellPhi.SetOperand(0, replacement); f.Read.SetOperand(1, replacement); break;
            case "bad-root-phi": f.RootPhi.SetOperands(f.RootPhi.Operands.Take(2).ToList()); break;
            case "bad-cell-phi": f.CellPhi.SetOperands(f.CellPhi.Operands.Take(2).ToList()); break;
            case "dead-cell": f.Read.SetOperand(1, new Immediate(0)); break;
        }
        DeadCodeEliminator.Run(f.Method);
        Assert.That(f.RootPhi.OpCode, Is.EqualTo(OpCode.Nop));
    }
}
