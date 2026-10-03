using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class NestedPhiMemoryLoadRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private static void Edge(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
    private sealed record Flow(InjectedMethodAnalysisContext Method, List<Block> Joins, Block Array, Instruction Load, LocalVariable[] Cells);
    private Flow Build(string shape, int depth, int corridor, int index)
    {
        var t = _app.SystemTypes; var type = shape == "reference" ? t.SystemStringType : shape == "double" ? t.SystemDoubleType : t.SystemInt64Type;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "NestedRead" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static,
            new SzArrayTypeAnalysisContext(type), type, type, type, t.SystemInt32Type);
        var args = method.Parameters.Select(p => L(p.ParameterName, p.ParameterType)).ToArray();
        var cfg = new ISILControlFlowGraph([]); var nextId = 2;
        Block Block() { var block = new Block { ID = nextId++ }; cfg.Blocks.Add(block); return block; }
        void Link(Block a, Block b) { Edge(a, b); a.Instructions.Add(new(-1, OpCode.Jump, b)); }
        var start = Block(); Edge(cfg.EntryBlock, start);
        var cells = Enumerable.Range(0, 3).Select(i => L("cell" + i, type)).ToArray();
        var addresses = Enumerable.Range(0, 3).Select(i => L("address" + i)).ToArray();
        for (var i = 0; i < depth; i++) start.Instructions.AddRange([new(-1, OpCode.Move, cells[i], args[i + 1]), new(-1, OpCode.Move, addresses[i], new AddressOf(cells[i]))]);
        var joins = new List<Block>(); Block arrayBlock = null!;
        (Block Entry, Block Join, LocalVariable Pointer) Node(int level)
        {
            var choose = Block(); var fallback = Block(); var join = Block(); joins.Add(join);
            var pointer = L("pointer" + level); var bits = L("bits" + level, t.SystemInt32Type); var condition = L("condition" + level, t.SystemBooleanType);
            Block entry, previous; LocalVariable selected;
            if (level == 1)
            {
                entry = previous = arrayBlock = Block(); selected = L("arrayAddress");
                entry.Instructions.Add(new(-1, OpCode.Add, selected, args[0], new Immediate(32 + index * 8)) { IntegerArithmeticWidth = 64 });
            }
            else
            {
                var child = Node(level - 1); entry = child.Entry; previous = child.Join; selected = child.Pointer;
                for (var i = 0; i < corridor; i++) { var transit = Block(); transit.Instructions.Add(new(-1, OpCode.Nop)); Link(previous, transit); previous = transit; }
            }
            choose.Instructions = [new(-1, OpCode.And, bits, args[4], new Immediate(1 << (level - 1))) { IntegerArithmeticWidth = 32 },
                new(-1, OpCode.CheckNotEqual, condition, bits, new Immediate(0)) { IntegerComparisonWidth = 32 }, new(-1, OpCode.ConditionalJump, entry, condition)];
            Edge(choose, entry); Edge(choose, fallback); Link(previous, join); Link(fallback, join);
            join.Instructions.Add(new(-1, OpCode.Phi, pointer, selected, addresses[level - 1]));
            return (choose, join, pointer);
        }
        var root = Node(depth); Link(start, root.Entry); var loadBlock = root.Join;
        for (var i = 0; i < corridor; i++) { var transit = Block(); transit.Instructions.Add(new(-1, OpCode.Nop)); Link(loadBlock, transit); loadBlock = transit; }
        var result = L("result", type);
        var load = new Instruction(70, OpCode.Move, result, new MemoryOperand(root.Pointer))
            { Address = 0x6000, MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, shape == "double", false) };
        loadBlock.Instructions.AddRange([load, new(-1, OpCode.Return, result)]); Edge(loadBlock, cfg.ExitBlock);
        method.ControlFlowGraph = cfg; method.ParameterLocals = args.ToList(); method.AnalysisWarnings = [];
        method.Locals = cfg.Instructions.SelectMany(MatchContext.ReadLocals).Concat(cfg.Instructions.Select(i => i.Destination).OfType<LocalVariable>()).Concat(args).Distinct().ToList();
        return new(method, joins, arrayBlock, load, cells);
    }
    private static void Cleanup(MethodAnalysisContext method)
    {
        for (var round = 0; round < 3; round++)
        {
            PointerStoreFolding.Run(method); ArrayRecovery.Run(method); LocalVariables.ResolveTypesAndFields(method);
            SsaSimplifier.Run(method); ConstantFolder.Run(method); DeadCodeEliminator.Run(method);
        }
        SsaForm.Remove(method); CopyCoalescer.Run(method); Simplifier.Simplify(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
    }
    [Test]
    public void NestedAddressChoicesReadExactlyOneSelectedValue([Values("reference", "long", "double")] string shape,
        [Values(2, 3)] int depth, [Values(0, 2)] int corridor, [Values(0, 1)] int index)
    {
        var f = Build(shape, depth, corridor, index); var access = f.Load.NativeMemoryAccess;
        Assert.That(PhiMemoryLoadRecovery.Run(f.Method), Is.True);
        Assert.That(PhiMemoryLoadRecovery.Run(f.Method), Is.False);
        var reads = f.Method.ControlFlowGraph!.Instructions.Where(i => i.OpCode == OpCode.Move && i.Operands[1] is MemoryOperand).ToArray();
        Assert.That(reads.Length, Is.EqualTo(depth + 1));
        Assert.That(reads.All(i => i.NativeMemoryAccess == access && i.MemoryAccessSize == 8 && i.Address == 0x6000), Is.True);
        Cleanup(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!; var random = new Random(357 + depth + corridor + index);
        for (var trial = 0; trial < 3000; trial++)
        {
            object? Value(int salt) => shape switch
            {
                "reference" => trial % (salt + 5) == 0 ? null : new string((char)(salt + 65), trial % 19 + 1),
                "double" => BitConverter.Int64BitsToDouble(random.NextInt64(long.MinValue, long.MaxValue)),
                _ => random.NextInt64(long.MinValue, long.MaxValue),
            };
            var selected = Value(0); var a = Value(1); var b = Value(2); var c = Value(3); object?[] fallback = [a, b, c];
            var array = Array.CreateInstance(run.GetParameters()[0].ParameterType.GetElementType()!, trial % 13 == 0 ? 0 : index + 1);
            if (array.Length > index) array.SetValue(selected, index);
            if (trial % 11 == 0) array = null;
            var choice = trial % (1 << depth); var readsArray = choice == (1 << depth) - 1;
            object? actual = null; Exception? error = null;
            try { actual = run.Invoke(null, [array, a, b, c, choice]); } catch (TargetInvocationException e) { error = e.InnerException; }
            if (readsArray && (array == null || array.Length <= index))
            { Assert.That(error, array == null ? Is.TypeOf<NullReferenceException>() : Is.TypeOf<IndexOutOfRangeException>()); continue; }
            Assert.That(error, Is.Null);
            var expected = selected;
            for (var level = 0; level < depth; level++) if ((choice & (1 << level)) == 0) expected = fallback[level];
            if (shape == "reference") Assert.That(actual, Is.SameAs(expected));
            else if (shape == "double") Assert.That(BitConverter.DoubleToInt64Bits((double)actual!), Is.EqualTo(BitConverter.DoubleToInt64Bits((double)expected!)));
            else Assert.That(actual, Is.EqualTo(expected));
        }
    }
    [TestCase("write")] [TestCase("read")] [TestCase("call")] [TestCase("arithmetic")] [TestCase("copy")]
    [TestCase("branch")] [TestCase("extra-entry")] [TestCase("bad-phi-count")] [TestCase("duplicate-edge")]
    [TestCase("missing-edge")] [TestCase("non-dominating-input")] [TestCase("nested-induction")]
    public void UnprovedNestedPathsKeepTheOriginalRead(string shape)
    {
        var f = Build("long", 2, 2, 0); var inner = f.Joins[1]; var cfg = f.Method.ControlFlowGraph!;
        var path = inner.Successors.Single();
        switch (shape)
        {
            case "write": path.Instructions.Insert(0, new(-1, OpCode.WriteLocal, f.Cells[0], new Immediate(42))); break;
            case "read": path.Instructions.Insert(0, new(-1, OpCode.Move, L("other"), new MemoryOperand(f.Method.ParameterLocals[0]))); break;
            case "call": path.Instructions.Insert(0, new(-1, OpCode.CallVoid, f.Method)); break;
            case "arithmetic": path.Instructions.Insert(0, new(-1, OpCode.Add, L("other"), f.Method.ParameterLocals[4], new Immediate(1)) { IntegerArithmeticWidth = 64 }); break;
            case "copy": path.Instructions.Insert(0, new(-1, OpCode.Move, f.Cells[0], f.Method.ParameterLocals[2]) { IntegerMoveWidth = 64 }); break;
            case "branch":
                path.Instructions[^1] = new(-1, OpCode.ConditionalJump, cfg.ExitBlock, f.Method.ParameterLocals[4]); Edge(path, cfg.ExitBlock); break;
            case "extra-entry": Edge(cfg.EntryBlock, path); break;
            case "bad-phi-count": inner.Instructions[0].SetOperands(inner.Instructions[0].Operands.Take(2).ToList()); break;
            case "duplicate-edge": inner.Predecessors[0].Successors.Add(inner); break;
            case "missing-edge": inner.Predecessors[0].Successors.Remove(inner); break;
            case "non-dominating-input": inner.Instructions[0].SetOperand(2, inner.Instructions[0].Operands[1]); break;
            case "nested-induction": f.Array.Instructions[0].SetOperand(1, inner.Instructions[0].Operands[0]); break;
        }
        var before = string.Join("\n", cfg.Instructions); var blocks = cfg.Blocks.ToArray();
        Assert.That(PhiMemoryLoadRecovery.Run(f.Method), Is.False);
        Assert.That(string.Join("\n", cfg.Instructions), Is.EqualTo(before)); Assert.That(cfg.Blocks, Is.EqualTo(blocks));
    }
}
