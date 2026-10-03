using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class PhiEdgeConstantRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private static void Link(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }
    private static ISILControlFlowGraph Graph(params Block[] blocks)
    {
        var cfg = new ISILControlFlowGraph([]);
        cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, .. blocks, cfg.ExitBlock];
        for (var i = 0; i < cfg.Blocks.Count; i++) cfg.Blocks[i].ID = i;
        Link(cfg.EntryBlock, blocks[0]); Link(blocks[^1], cfg.ExitBlock);
        return cfg;
    }

    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    [TestCase(true, true)]
    public void AZeroOnOneEdgeDoesNotMakeTheOtherEdgesIntegerLoadAnObject(bool invert, bool swapped)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Record", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var field = owner.InjectFieldContext("Value", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        var method = owner.InjectMethodContext("Read", _app.SystemTypes.SystemInt32Type, MethodAttributes.Static);
        var obj = L("original", owner); var loaded = L("field"); var merged = L("merged"); var condition = L("condition");
        var compare = new Instruction(0, OpCode.CheckEqual, condition, swapped ? new Immediate(0) : obj, swapped ? obj : new Immediate(0)) { IntegerComparisonWidth = 64 };
        var guard = new Block { Instructions = [compare] };
        IOperand predicate = condition;
        if (invert)
        {
            var not = L("not"); guard.Instructions.Add(new(1, OpCode.Not, not, condition)); predicate = not;
        }
        var zero = new Block(); var nonzero = new Block { Instructions = [new(3, OpCode.Move, loaded, new FieldReference(field, obj, 24))] };
        var bridge = new Block();
        var phi = new Instruction(5, OpCode.Phi, merged, obj, loaded);
        var join = new Block { Instructions = [phi, new(6, OpCode.Return, merged)] };
        guard.Instructions.Add(new(2, OpCode.ConditionalJump, invert ? nonzero : zero, predicate));
        zero.Instructions.Add(new(4, OpCode.Jump, bridge)); bridge.Instructions.Add(new(4, OpCode.Jump, join));
        nonzero.Instructions.Add(new(4, OpCode.Jump, join));
        var cfg = method.ControlFlowGraph = Graph(guard, zero, nonzero, bridge, join);
        Link(guard, zero); Link(guard, nonzero); Link(zero, bridge); Link(bridge, join); Link(nonzero, join);
        Assert.That(PhiEdgeConstantRecovery.Run(method), Is.True);
        Assert.That(phi.Operands[1], Is.EqualTo(new Immediate(0)));
        Assert.That(phi.Operands[2], Is.SameAs(loaded));
        Assert.That(((FieldReference)nonzero.Instructions[0].Operands[1]).Local, Is.SameAs(obj));
        Assert.That(PhiEdgeConstantRecovery.Run(method), Is.False);
        TypeInference.Run(method);
        Assert.That(obj.Type, Is.SameAs(owner));
        Assert.That(loaded.Type, Is.SameAs(_app.SystemTypes.SystemInt32Type));
        Assert.That(merged.Type, Is.SameAs(_app.SystemTypes.SystemInt32Type));
        var random = new Random(22101);
        for (var n = 0; n < 3000; n++)
        {
            var address = n % 3 == 0 ? 0L : random.NextInt64(1, long.MaxValue);
            var payload = n < 2 ? new[] { int.MinValue, int.MaxValue }[n] : random.Next(int.MinValue, int.MaxValue);
            Assert.That(Execute(cfg, obj, address, payload), Is.EqualTo(address == 0 ? 0 : payload));
        }
    }

    [TestCase("exact", true)]
    [TestCase("not_equal", true)]
    [TestCase("narrow", false)]
    [TestCase("unspecified", false)]
    [TestCase("escaped", false)]
    [TestCase("redefined", false)]
    [TestCase("bypass", false)]
    [TestCase("incomplete_phi", false)]
    public void RequiresWholeValueEvidenceOnEveryPathToThatPredecessor(string shape, bool expected)
    {
        var value = L("word"); var condition = L("condition"); var copy = L("copy");
        const long bits = unchecked((long)0xFEDCBA9876543210);
        var guard = new Block { Instructions = [new(0, shape == "not_equal" ? OpCode.CheckNotEqual : OpCode.CheckEqual, condition, value, new Immediate(bits)) { IntegerComparisonWidth = shape == "narrow" ? 32 : shape == "unspecified" ? 0 : 64 }] };
        var equal = new Block { Instructions = [new(2, OpCode.Move, copy, value)] }; var other = new Block();
        var phi = new Instruction(5, OpCode.Phi, L("result"), copy, new Immediate(19));
        if (shape == "incomplete_phi") phi.AddOperands([new Immediate(42)]);
        var join = new Block { Instructions = [phi, new(6, OpCode.Return, phi.Operands[0])] };
        guard.Instructions.Add(new(1, OpCode.ConditionalJump, shape == "not_equal" ? other : equal, condition));
        equal.Instructions.Add(new(4, OpCode.Jump, join)); other.Instructions.Add(new(4, OpCode.Jump, join));
        var cfg = Graph(guard, equal, other, join);
        Link(guard, equal); Link(guard, other); Link(equal, join); Link(other, join);
        if (shape == "escaped") guard.Instructions.Insert(0, new(-1, OpCode.Move, L("address"), new AddressOf(value)));
        if (shape == "redefined") guard.Instructions.InsertRange(0, [new(-1, OpCode.Move, value, new Immediate(7)), new(-1, OpCode.Move, value, new Immediate(9))]);
        if (shape == "bypass") Link(cfg.EntryBlock, equal);
        Assert.That(PhiEdgeConstantRecovery.Run(cfg), Is.EqualTo(expected));
        Assert.That(phi.Operands[1], expected ? Is.EqualTo(new Immediate(bits)) : Is.SameAs(copy));
    }

    [Test]
    public void LoopBackEdgeMustSettleBeforePhiResultsAreSpecialized()
    {
        var value = L("input"); var condition = L("condition"); var merged = L("loopValue"); var next = L("next"); var done = L("done");
        var guard = new Block { Instructions = [new(0, OpCode.CheckEqual, condition, value, new Immediate(0)) { IntegerComparisonWidth = 64 }] };
        var headerPhi = new Instruction(2, OpCode.Phi, merged, value, next);
        var header = new Block { Instructions = [headerPhi] };
        var body = new Block { Instructions = [new(4, OpCode.Move, next, new Immediate(1)), new(5, OpCode.Jump, header)] };
        var exitPhi = new Instruction(6, OpCode.Phi, L("output"), merged);
        var exit = new Block { Instructions = [exitPhi, new(7, OpCode.Return, exitPhi.Operands[0])] };
        var other = new Block { Instructions = [new(8, OpCode.Return, value)] };
        guard.Instructions.Add(new(1, OpCode.ConditionalJump, header, condition));
        header.Instructions.Add(new(3, OpCode.ConditionalJump, exit, done));
        var cfg = Graph(guard, header, body, other, exit);
        Link(guard, header); Link(guard, other); Link(header, body); Link(header, exit); Link(body, header); Link(other, cfg.ExitBlock);
        Assert.That(PhiEdgeConstantRecovery.Run(cfg), Is.True);
        Assert.That(headerPhi.Operands.Skip(1), Is.EqualTo(new IOperand[] { new Immediate(0), new Immediate(1) }));
        Assert.That(exitPhi.Operands[1], Is.SameAs(merged), "first-iteration zero must not replace later loop values");
    }

    [TestCase(0xB4000041U, 64)] // CBZ X1,+8
    [TestCase(0xB5000041U, 64)] // CBNZ X1,+8
    [TestCase(0x34000041U, 32)] // CBZ W1,+8
    [TestCase(0x35000041U, 32)] // CBNZ W1,+8
    public void DecodedZeroBranchRetainsComparisonWidth(uint encoding, int width)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Branch", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var arm = Disassembler.Disassemble(BitConverter.GetBytes(encoding), 0).ToList();
        var instructions = new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(arm[0], arm, 0, instructions, [], method);
        Assert.That(instructions.Single(i => i.OpCode == OpCode.CheckEqual).IntegerComparisonWidth, Is.EqualTo(width));
    }

    private static long Execute(ISILControlFlowGraph cfg, LocalVariable input, long value, int payload)
    {
        var values = new Dictionary<LocalVariable, long> { [input] = value };
        long Read(IOperand operand) => operand switch
        {
            Immediate immediate => immediate.Value,
            LocalVariable local => values[local],
            FieldReference field when values[field.Local] != 0 => payload,
            _ => throw new InvalidOperationException("invalid read or null field access"),
        };
        Block? previous = null; var block = cfg.EntryBlock;
        for (var steps = 0; steps < 20; steps++)
        {
            Block? next = null;
            foreach (var instruction in block.Instructions)
            {
                var args = instruction.Operands;
                switch (instruction.OpCode)
                {
                    case OpCode.Move: values[(LocalVariable)args[0]] = Read(args[1]); break;
                    case OpCode.CheckEqual: values[(LocalVariable)args[0]] = Read(args[1]) == Read(args[2]) ? 1 : 0; break;
                    case OpCode.Not: values[(LocalVariable)args[0]] = Read(args[1]) == 0 ? 1 : 0; break;
                    case OpCode.Phi: values[(LocalVariable)args[0]] = Read(args[1 + block.Predecessors.IndexOf(previous!)]); break;
                    case OpCode.Jump: next = (Block)args[0]; break;
                    case OpCode.ConditionalJump: next = Read(args[1]) != 0 ? (Block)args[0] : block.Successors.Single(b => b != (Block)args[0]); break;
                    case OpCode.Return: return Read(args[0]);
                    default: throw new InvalidOperationException(instruction.ToString());
                }
            }
            previous = block; block = next ?? block.Successors.Single();
        }
        throw new InvalidOperationException("did not return");
    }
}
