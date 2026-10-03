using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class LiteralSlotPhiRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp]
    public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase(false, false, true)]
    [TestCase(true, false, false)]
    [TestCase(false, true, false)]
    public void MixedPointerLoadMovesOnlyAcrossPureSingleSuccessorEdges(bool sideEffect, bool criticalEdge, bool expected)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "MixedSlots", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", _app.SystemTypes.SystemStringType, MethodAttributes.Static);
        LocalVariable Local(string name) => new(name, new Register(null, name));
        var literal = Local("literal"); var address = Local("address"); var pointer = Local("pointer"); var result = Local("result");
        var phi = new Instruction(-1, OpCode.Phi, pointer, address, literal);
        var load = new Instruction(-1, OpCode.Move, result, new MemoryOperand(pointer));
        var cfg = new ISILControlFlowGraph([]);
        var join = new Block { ID = 4, Instructions = [phi, load, new(-1, OpCode.Return, result)] };
        var first = new Block { ID = 2, Instructions = [new(-1, OpCode.Add, address, Local("base"), Imm(32)), new(-1, OpCode.Jump, join)] };
        var second = new Block { ID = 3, Instructions = [new(-1, OpCode.Move, literal, Imm(0x1000)), new(-1, OpCode.Jump, join)] };
        foreach (var pred in new[] { first, second }) { cfg.EntryBlock.Successors.Add(pred); pred.Predecessors.Add(cfg.EntryBlock); pred.Successors.Add(join); join.Predecessors.Add(pred); cfg.Blocks.Add(pred); }
        cfg.Blocks.Add(join); join.Successors.Add(cfg.ExitBlock); cfg.ExitBlock.Predecessors.Add(join);
        if (criticalEdge) first.Successors.Add(cfg.ExitBlock);
        if (sideEffect) join.Instructions.Insert(1, new(-1, OpCode.CallVoid, method));
        method.ControlFlowGraph = cfg;
        Assert.That(LiteralSlotPhiRecovery.Run(method, new Dictionary<LocalVariable, string> { [literal] = "" }), Is.EqualTo(expected));
        if (!expected) return;
        Assert.That(first.Instructions[^2].Operands[1], Is.TypeOf<MemoryOperand>());
        Assert.That(first.Instructions[^1].OpCode, Is.EqualTo(OpCode.Jump));
        Assert.That(load.Operands[1], Is.TypeOf<LocalVariable>());
        Assert.That(LiteralSlotPhiRecovery.Run(method, new Dictionary<LocalVariable, string> { [literal] = "" }), Is.False);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void RecoversOnlyFullyKnownLiteralSlotChoices(bool unknownEdge)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "LiteralSlots", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", _app.SystemTypes.SystemStringType, MethodAttributes.Static);
        LocalVariable Local(string name) => new(name, new Register(null, name));
        var a = Local("slotA"); var b = Local("slotB"); var pointer = Local("pointer"); var result = Local("result");
        var phi = new Instruction(-1, OpCode.Phi, pointer, a, b);
        var load = new Instruction(-1, OpCode.Move, result, new MemoryOperand(pointer));
        var cfg = new ISILControlFlowGraph([]);
        var join = new Block { ID = 4, Instructions = [phi, load, new(-1, OpCode.Return, result)] };
        foreach (var input in new[] { a, b })
        {
            var pred = new Block { ID = 2 + join.Predecessors.Count, Instructions = [new(-1, OpCode.Move, input, Imm(0x1000 + join.Predecessors.Count * 8)), new(-1, OpCode.Jump, join)] };
            cfg.EntryBlock.Successors.Add(pred); pred.Predecessors.Add(cfg.EntryBlock);
            pred.Successors.Add(join); join.Predecessors.Add(pred); cfg.Blocks.Add(pred);
        }
        cfg.Blocks.Add(join); join.Successors.Add(cfg.ExitBlock); cfg.ExitBlock.Predecessors.Add(join);
        method.ControlFlowGraph = cfg;
        var facts = new Dictionary<LocalVariable, string> { [a] = "chosen" };
        if (!unknownEdge) facts[b] = "";
        var before = string.Join("\n", cfg.Instructions);
        var changed = LiteralSlotPhiRecovery.Run(method, facts);
        Assert.That(changed, Is.EqualTo(!unknownEdge));
        if (unknownEdge)
        {
            Assert.That(string.Join("\n", cfg.Instructions), Is.EqualTo(before));
            return;
        }
        Assert.That(result.Type?.FullName, Is.EqualTo("System.String"));
        Assert.That(load.Operands[1], Is.TypeOf<LocalVariable>());
        var selected = load.Operands[1];
        var predecessors = join.Predecessors.ToArray();
        SsaForm.Remove(method);
        Assert.That(predecessors.Select(p => p.Instructions.Single(i => i.OpCode == OpCode.Move && ReferenceEquals(i.Operands[0], selected)).Operands[1]),
            Is.EqualTo(new IOperand[] { Str("chosen"), Str("") }));
    }
}
