using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class EdgeReturnConstantTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private sealed record Flow(MethodAnalysisContext Method, Instruction Compare, Instruction Return, Block Guard, Block Equal, Block Other);
    private Flow Build(string kind, bool inverted, int corridor, long constant = 0, int copyWidth = -1)
    {
        var t = _app.SystemTypes;
        var resultType = kind switch { "bool" => t.SystemBooleanType, "int" => t.SystemInt32Type, "ulong" => t.SystemUInt64Type, "reference" => t.SystemObjectType, _ => t.SystemInt64Type };
        var inputType = kind == "ulong" ? t.SystemUInt64Type : t.SystemObjectType;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "EdgeReturn" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", resultType, MethodAttributes.Public | MethodAttributes.Static, inputType, resultType);
        var args = method.Parameters.Select(p => L(p.ParameterName, p.ParameterType)).ToArray(); var condition = L("condition", t.SystemBooleanType);
        var cfg = new ISILControlFlowGraph([]); var guard = new Block { ID = 2 }; var equal = new Block { ID = 3 }; var other = new Block { ID = 4 };
        cfg.Blocks.AddRange([guard, equal, other]);
        void Edge(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        Edge(cfg.EntryBlock, guard); Edge(guard, equal); Edge(guard, other); Edge(other, cfg.ExitBlock);
        var compare = new Instruction(0, inverted ? OpCode.CheckNotEqual : OpCode.CheckEqual, condition, args[0], new Immediate(constant)) { IntegerComparisonWidth = 64 };
        guard.Instructions = [compare, new(1, OpCode.ConditionalJump, inverted ? other : equal, condition)];
        other.Instructions = [new(2, OpCode.Return, args[1])]; var last = equal;
        for (var i = 0; i < corridor; i++)
        {
            var bridge = new Block { ID = 5 + i }; cfg.Blocks.Add(bridge); Edge(last, bridge); last.Instructions.Add(new(-1, OpCode.Jump, bridge)); last = bridge;
        }
        IOperand value = args[0];
        if (copyWidth >= 0)
        {
            var copy = L("copy", inputType); last.Instructions.Add(new(3, OpCode.Move, copy, value) { IntegerMoveWidth = copyWidth }); value = copy;
        }
        var ret = new Instruction(4, OpCode.Return, value); last.Instructions.Add(ret); Edge(last, cfg.ExitBlock);
        method.ControlFlowGraph = cfg; method.ParameterLocals = args.ToList(); method.AnalysisWarnings = [];
        method.Locals = cfg.Instructions.SelectMany(MatchContext.ReadLocals).Concat(cfg.Instructions.Select(i => i.Destination).OfType<LocalVariable>()).Concat(args).Distinct().ToList();
        foreach (var block in cfg.Blocks) block.CalculateBlockType();
        return new(method, compare, ret, guard, equal, other);
    }
    private static MethodInfo Emit(Flow f, ApplicationAnalysisContext app)
    {
        SsaSimplifier.Run(f.Method); DeadCodeEliminator.Run(f.Method); SsaForm.Remove(f.Method);
        Simplifier.Simplify(f.Method); LocalVariables.RemoveUnused(f.Method);
        return new AggregateExecutionHarness(app).Emit(f.Method).GetMethod("Run")!;
    }

    [Test]
    public void ProvenNullReturnsHaveTheDeclaredManagedValue([Values("bool", "int", "long", "reference")] string kind,
        [Values(false, true)] bool inverted, [Values(0, 2)] int corridor)
    {
        var f = Build(kind, inverted, corridor);
        Assert.That(PhiEdgeConstantRecovery.Run(f.Method), Is.True);
        Assert.That(f.Return.Operands[0], Is.EqualTo(new Immediate(0)));
        Assert.That(PhiEdgeConstantRecovery.Run(f.Method), Is.False);
        var run = Emit(f, _app); var random = new Random(369);
        for (var trial = 0; trial < 3000; trial++)
        {
            object? input = trial % 3 == 0 ? null : new object();
            object? payload = kind switch { "bool" => trial % 2 == 0, "int" => random.Next(int.MinValue, int.MaxValue), "long" => random.NextInt64(long.MinValue, long.MaxValue), _ => trial % 7 == 0 ? null : new object() };
            object? zero = kind switch { "bool" => false, "int" => 0, "long" => 0L, _ => null };
            var actual = run.Invoke(null, [input, payload]); var expected = input == null ? zero : payload;
            if (kind == "reference") Assert.That(actual, Is.SameAs(expected)); else Assert.That(actual, Is.EqualTo(expected));
        }
    }

    [Test]
    public void CopiedEdgeConstantsRespectTheRegisterWidth([Values(0, 32, 64)] int width, [Values(false, true)] bool inverted)
    {
        const long bits = unchecked((long)0xEDCB9876F1234567UL);
        var f = Build("ulong", inverted, 1, bits, width);
        var expected = width == 32 ? (ulong)unchecked((uint)bits) : unchecked((ulong)bits);
        Assert.That(PhiEdgeConstantRecovery.Run(f.Method), Is.True);
        Assert.That(((Immediate)f.Return.Operands[0]).Value, Is.EqualTo(unchecked((long)expected)));
        var run = Emit(f, _app); var random = new Random(369 + width);
        for (var trial = 0; trial < 3000; trial++)
        {
            var input = trial % 3 == 0 ? unchecked((ulong)bits) : unchecked((ulong)random.NextInt64(long.MinValue, long.MaxValue));
            var fallback = unchecked((ulong)random.NextInt64(long.MinValue, long.MaxValue));
            Assert.That(run.Invoke(null, [input, fallback]), Is.EqualTo(input == unchecked((ulong)bits) ? expected : fallback));
        }
    }

    [TestCase("narrow")] [TestCase("unknown-width")] [TestCase("mutable-address")]
    [TestCase("write-local")] [TestCase("read-local-storage")] [TestCase("multiple-definitions")]
    [TestCase("bypass")] [TestCase("missing-target")] [TestCase("duplicate-successor")]
    [TestCase("non-dominating-condition")] [TestCase("memory-copy")] [TestCase("unsupported-copy-width")]
    [TestCase("float-return")] [TestCase("nonzero-reference")]
    public void ReturnsNeedStableWholeValueFacts(string shape)
    {
        var f = Build(shape is "memory-copy" or "unsupported-copy-width" ? "ulong" : "reference", false, 0, shape == "nonzero-reference" ? 1 : 0,
            shape is "memory-copy" or "unsupported-copy-width" ? 64 : -1);
        var cfg = f.Method.ControlFlowGraph!; var input = f.Method.ParameterLocals[0]; var original = f.Return.Operands[0];
        switch (shape)
        {
            case "narrow": f.Compare.IntegerComparisonWidth = 32; break;
            case "unknown-width": f.Compare.IntegerComparisonWidth = 0; break;
            case "mutable-address": f.Guard.Instructions.Insert(0, new(-1, OpCode.Move, L("address"), new AddressOf(input))); break;
            case "write-local": f.Equal.Instructions.Insert(0, new(-1, OpCode.WriteLocal, input, f.Method.ParameterLocals[1])); break;
            case "read-local-storage": f.Equal.Instructions.Insert(0, new(-1, OpCode.ReadLocal, L("read"), input)); break;
            case "multiple-definitions": f.Guard.Instructions.InsertRange(0, [new(-1, OpCode.Move, input, new Immediate(0)), new(-1, OpCode.Move, input, new Immediate(1))]); break;
            case "bypass": cfg.EntryBlock.Successors.Add(f.Equal); f.Equal.Predecessors.Add(cfg.EntryBlock); break;
            case "missing-target": f.Guard.Instructions[^1].SetOperand(0, cfg.ExitBlock); break;
            case "duplicate-successor": f.Guard.Successors[1] = f.Guard.Successors[0]; break;
            case "non-dominating-condition": f.Guard.Instructions.Remove(f.Compare); f.Other.Instructions.Insert(0, f.Compare); break;
            case "memory-copy": f.Equal.Instructions[0].MemoryAccessSize = 8; f.Equal.Instructions[0].NativeMemoryAccess = new(8, 64, false, false, false); break;
            case "unsupported-copy-width": f.Equal.Instructions[0].IntegerMoveWidth = 16; break;
            case "float-return": f.Method.ReturnType = _app.SystemTypes.SystemDoubleType; break;
        }
        Assert.That(PhiEdgeConstantRecovery.Run(f.Method), Is.False);
        Assert.That(f.Return.Operands[0], Is.SameAs(original));
    }

    [Test]
    public void LoopReturnsUseTheSettledPhiRatherThanTheFirstIterationFact()
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "LoopReturn" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemUInt64Type, MethodAttributes.Public | MethodAttributes.Static, t.SystemUInt64Type, t.SystemInt32Type);
        var args = method.Parameters.Select(p => L(p.ParameterName, p.ParameterType)).ToArray();
        var cfg = new ISILControlFlowGraph([]); var guard = new Block { ID = 2 }; var header = new Block { ID = 3 }; var body = new Block { ID = 4 }; var exit = new Block { ID = 5 }; var other = new Block { ID = 6 };
        cfg.Blocks.AddRange([guard, header, body, exit, other]);
        void Edge(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        Edge(cfg.EntryBlock, guard); Edge(guard, header); Edge(guard, other); Edge(header, exit); Edge(header, body); Edge(body, header); Edge(exit, cfg.ExitBlock); Edge(other, cfg.ExitBlock);
        var zero = L("zero", t.SystemBooleanType); var value = L("value", t.SystemUInt64Type); var next = L("next", t.SystemUInt64Type);
        var index = L("index", t.SystemInt32Type); var nextIndex = L("nextIndex", t.SystemInt32Type); var done = L("done", t.SystemBooleanType);
        guard.Instructions = [new(0, OpCode.CheckEqual, zero, args[0], new Immediate(0)) { IntegerComparisonWidth = 64 }, new(1, OpCode.ConditionalJump, header, zero)];
        header.Instructions = [new(2, OpCode.Phi, value, args[0], next), new(3, OpCode.Phi, index, new Immediate(0), nextIndex),
            new(4, OpCode.CheckGreaterOrEqual, done, index, args[1]) { IntegerComparisonWidth = 32 }, new(5, OpCode.ConditionalJump, exit, done)];
        body.Instructions = [new(6, OpCode.Move, next, new Immediate(1)) { IntegerMoveWidth = 64 }, new(7, OpCode.Add, nextIndex, index, new Immediate(1)) { IntegerArithmeticWidth = 32 }, new(8, OpCode.Jump, header)];
        var ret = new Instruction(9, OpCode.Return, value); exit.Instructions = [ret]; other.Instructions = [new(10, OpCode.Return, args[0])];
        method.ControlFlowGraph = cfg; method.ParameterLocals = args.ToList(); method.AnalysisWarnings = [];
        method.Locals = [..args, zero, value, next, index, nextIndex, done]; foreach (var block in cfg.Blocks) block.CalculateBlockType();
        Assert.That(PhiEdgeConstantRecovery.Run(method), Is.True); Assert.That(ret.Operands[0], Is.SameAs(value));
        var run = Emit(new(method, guard.Instructions[0], ret, guard, header, other), _app); var random = new Random(369);
        for (var trial = 0; trial < 3000; trial++)
        {
            var input = trial % 2 == 0 ? 0UL : unchecked((ulong)random.NextInt64(1, long.MaxValue)); var limit = trial % 9 - 1;
            var expected = input != 0 ? input : limit <= 0 ? 0UL : 1UL;
            Assert.That(run.Invoke(null, [input, limit]), Is.EqualTo(expected));
        }
    }
}
