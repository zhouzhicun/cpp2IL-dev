using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Idioms;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class PackedLanePhiStoreTests
{
    private ApplicationAnalysisContext _app = null!;

    [OneTimeSetUp]
    public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private (MethodAnalysisContext Method, Instruction Store, Instruction Phi, Instruction[] Inputs) Example(int secondOffset = 20)
    {
        var assembly = _app.Assemblies.First();
        var owner = new InjectedTypeAnalysisContext(assembly, "Tests", "Pair", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var first = new InjectedFieldAnalysisContext("result", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public, owner, 16);
        var second = new InjectedFieldAnalysisContext("error", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public, owner, secondOffset);
        owner.Fields.AddRange([first, second]);
        var helpers = new InjectedTypeAnalysisContext(assembly, "Cpp2ILInjected", "Cpp2ILHelpers", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var movi = helpers.InjectMethodContext("SimdMOVI1", _app.SystemTypes.SystemObjectType, MethodAttributes.Static);
        var method = owner.InjectMethodContext("Store", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var obj = new LocalVariable("obj", new Register(null, "X8"), owner);
        LocalVariable Vector(string name) => new(name, new Register(null, "V0"), _app.SystemTypes.SystemDoubleType);
        var a = Vector("a");
        var b = Vector("b");
        var c = Vector("c");
        var merged = Vector("merged");
        Instruction[] inputs =
        [
            new(0, OpCode.Move, a, new DoubleLiteral(BitConverter.Int64BitsToDouble(0x200000001L))),
            new(1, OpCode.Move, b, new DoubleLiteral(BitConverter.Int64BitsToDouble(0x300000001L))),
            new(2, OpCode.Call, movi, c, Imm(1)),
        ];
        var phi = new Instruction(3, OpCode.Phi, merged, a, b, c);
        var store = new Instruction(4, OpCode.Move, new FieldReference(first, obj, 16), merged);
        var cfg = new ISILControlFlowGraph([]);
        var join = new Block { ID = 5, Instructions = [phi, store, new(5, OpCode.Return)] };
        foreach (var input in inputs)
        {
            var predecessor = new Block { ID = 2 + join.Predecessors.Count, Instructions = [input, new(-1, OpCode.Jump, join)] };
            predecessor.Predecessors.Add(cfg.EntryBlock);
            cfg.EntryBlock.Successors.Add(predecessor);
            predecessor.Successors.Add(join);
            join.Predecessors.Add(predecessor);
            cfg.Blocks.Add(predecessor);
        }
        cfg.Blocks.Add(join);
        join.Successors.Add(cfg.ExitBlock);
        cfg.ExitBlock.Predecessors.Add(join);
        method.ControlFlowGraph = cfg;
        return (method, store, phi, inputs);
    }

    private static bool Rewrite(MethodAnalysisContext method, Instruction store)
    {
        var idiom = VectorIdioms.All.SingleOrDefault(i => i.Name == "packed-lane-phi-store");
        Assert.That(idiom, Is.Not.Null, "the packed field-pair idiom must be registered");
        var context = new MatchContext(method) { Current = store };
        return idiom!.Anchors(store) && idiom.Pattern.Match(store, context) && idiom.Rewrite(store, context);
    }

    [Test]
    public void PreservesBothFieldsAndPredecessorOrder()
    {
        var (method, store, _, _) = Example();
        Assert.That(Rewrite(method, store), Is.True);
        var stores = method.ControlFlowGraph!.Instructions.Where(i => i.OpCode == OpCode.Move && i.Operands[0] is FieldReference).ToArray();
        Assert.That(stores.Select(i => ((FieldReference)i.Operands[0]).Field.Name), Is.EqualTo(new[] { "result", "error" }));
        var laneLocals = stores.Select(i => i.Operands[1]).ToArray();
        var join = method.ControlFlowGraph.Blocks.Single(b => b.Instructions.Contains(store));
        var predecessors = join.Predecessors.ToArray();
        SsaForm.Remove(method);
        for (var i = 0; i < predecessors.Length; i++)
        {
            var writes = predecessors[i].Instructions.Where(ins => ins.OpCode == OpCode.Move && laneLocals.Contains(ins.Operands[0])).ToArray();
            Assert.That(writes.Select(ins => ins.Operands[1]), Is.EqualTo(new IOperand[] { Imm(1), Imm(new[] { 2, 3, 1 }[i]) }));
        }
    }

    [Test]
    public void PreservesSignedLaneBits()
    {
        var (method, store, _, inputs) = Example();
        inputs[0].SetOperand(1, new DoubleLiteral(BitConverter.Int64BitsToDouble(unchecked((long)0x80000000FFFFFFFFUL))));
        Assert.That(Rewrite(method, store), Is.True);
        var lanes = method.ControlFlowGraph!.Instructions.Where(i => i.OpCode == OpCode.Phi).ToArray();
        Assert.That(lanes, Has.Length.EqualTo(2));
        Assert.That(lanes.Any(i => Equals(i.Operands[1], Imm(-1))), Is.True);
        Assert.That(lanes.Any(i => Equals(i.Operands[1], Imm(int.MinValue))), Is.True);
    }

    [TestCase("unknown")]
    [TestCase("scalar-float")]
    [TestCase("no-simd")]
    [TestCase("non-adjacent")]
    [TestCase("shared-value")]
    [TestCase("multiple-definitions")]
    public void RejectsUnprovenPairsWithoutMutatingGraph(string reason)
    {
        var (method, store, phi, inputs) = Example(reason == "non-adjacent" ? 24 : 20);
        var cfg = method.ControlFlowGraph!;
        if (reason == "unknown") inputs[0].SetOperand(1, new Register(null, "UNKNOWN"));
        if (reason == "scalar-float") inputs[0].SetOperand(1, new FloatLiteral(1));
        if (reason == "no-simd")
        {
            var dest = inputs[2].Operands[1];
            inputs[2].OpCode = OpCode.Move;
            inputs[2].SetOperands(dest, new DoubleLiteral(1));
        }
        if (reason == "shared-value") cfg.Blocks.Single(b => b.Instructions.Contains(store)).Instructions.Insert(1, new(-1, OpCode.Return, phi.Operands[0]));
        if (reason == "multiple-definitions") cfg.Blocks.Single(b => b.Instructions.Contains(inputs[0])).Instructions.Insert(0, new(-1, OpCode.Move, inputs[0].Operands[0], Imm(9)));
        var before = string.Join("\n", cfg.Instructions);
        Assert.That(Rewrite(method, store), Is.False);
        Assert.That(string.Join("\n", cfg.Instructions), Is.EqualTo(before));
    }
}
