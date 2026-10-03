using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class InstructionDependencyTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);

    [TestCase(OpCode.Convert)] [TestCase(OpCode.NewArr)]
    public void ValueAndTypeOperandsHaveDifferentDependencyRoles(OpCode opcode)
    {
        var source = L("source"); var destination = L("destination");
        var type = _app.SystemTypes.SystemInt32Type;
        var instruction = new Instruction(0, opcode, destination, type, source);
        Assert.That(instruction.Destination, Is.SameAs(destination));
        Assert.That(instruction.Sources.ToArray(), Is.EqualTo(new[] { source }));
        Assert.That(instruction.SourcesAndConstants.ToArray(), Is.EqualTo(new[] { source }));
        instruction.SetOperand(2, new Immediate(4));
        Assert.That(instruction.Sources.Count, Is.Zero);
        Assert.That(instruction.SourcesAndConstants.ToArray(), Is.EqualTo(new IOperand[] { new Immediate(4) }));
        var newDestination = L("renamed"); instruction.Destination = newDestination;
        Assert.That(instruction.Operands[0], Is.SameAs(newDestination));
        Assert.That(instruction.Operands[1], Is.SameAs(type));
    }

    [TestCase(OpCode.Throw)] [TestCase(OpCode.IndirectJump)]
    public void ControlTransferReadsItsValueWithoutDefiningIt(OpCode opcode)
    {
        var value = L("value"); var instruction = new Instruction(0, opcode, value);
        Assert.That(instruction.Sources.ToArray(), Is.EqualTo(new[] { value }));
        Assert.That(instruction.Destination, Is.Null);
    }

    [TestCase(false, false)] [TestCase(false, true)]
    [TestCase(true, false)] [TestCase(true, true)]
    public void PostSsaCopiesRemainLiveWhenJoinReadsThemThroughConversionOrArrayLength(bool array, bool reverse)
    {
        var types = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Other", "Dependencies", types.SystemObjectType, TypeAttributes.Public);
        var valueType = array ? types.SystemInt32Type : new ByRefTypeAnalysisContext(types.SystemByteType);
        var sourceA = owner.InjectMethodContext("ReadA", valueType, MethodAttributes.Static);
        var sourceB = owner.InjectMethodContext("ReadB", valueType, MethodAttributes.Static);
        var method = owner.InjectMethodContext("Select", types.SystemInt64Type, MethodAttributes.Static);
        var condition = L("condition", types.SystemBooleanType);
        var slowValue = L("slow", valueType); var selected = L("selected", valueType);
        var result = L("result", array ? new SzArrayTypeAnalysisContext(types.SystemByteType) : types.SystemIntPtrType);
        var graph = method.ControlFlowGraph = new ISILControlFlowGraph([]);
        var branch = new Block { ID = 2 }; var slow = new Block { ID = 3 };
        var fast = new Block { ID = 4 }; var join = new Block { ID = 5 };
        void Edge(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }
        Edge(graph.EntryBlock, branch); Edge(branch, slow); Edge(branch, fast); Edge(slow, join); Edge(fast, join); Edge(join, graph.ExitBlock);
        graph.Blocks.AddRange(reverse ? [join, fast, slow, branch] : [branch, slow, fast, join]);
        graph.EntryBlock.Instructions.Add(new(0, OpCode.Jump, branch));
        branch.Instructions.Add(new(1, OpCode.ConditionalJump, fast, condition));
        var slowCopy = new Instruction(3, OpCode.Move, selected, slowValue);
        slow.Instructions.AddRange([new(2, OpCode.Call, sourceA, slowValue), slowCopy, new(4, OpCode.Jump, join)]);
        fast.Instructions.AddRange([new(5, OpCode.Call, sourceB, selected), new(6, OpCode.Jump, join)]);
        join.Instructions.AddRange([
            new(7, array ? OpCode.NewArr : OpCode.Convert, result, result.Type!, selected),
            new(8, OpCode.Return, array ? new ArrayLength(result) : result)]);
        method.Locals = [condition, slowValue, selected, result]; method.ParameterLocals = [condition];
        Simplifier.Simplify(method);
        Assert.That(slow.Instructions.Contains(slowCopy) && slowCopy.OpCode == OpCode.Move, Is.True,
            "the other predecessor writes selected directly; the slow predecessor still needs its copy");
        var random = new Random(22801);
        for (var n = 0; n < 3000; n++)
        {
            long a = array ? random.Next(0, 8192) : random.NextInt64(1, long.MaxValue);
            long b = array ? random.Next(0, 8192) : random.NextInt64(1, long.MaxValue);
            bool takeFast = n % 2 == 0;
            var values = new Dictionary<LocalVariable, long> { [condition] = takeFast ? 1 : 0 };
            long Read(IOperand operand) => operand switch
            {
                LocalVariable local => values[local], Immediate immediate => immediate.Value,
                ArrayLength length => values[length.Array], _ => throw new InvalidOperationException(operand.ToString()),
            };
            var current = graph.EntryBlock; long? observed = null;
            for (var steps = 0; steps < 20 && observed == null; steps++)
            {
                Block? next = null;
                foreach (var instruction in current.Instructions)
                {
                    switch (instruction.OpCode)
                    {
                        case OpCode.Call: values[(LocalVariable)instruction.Operands[1]] = ReferenceEquals(instruction.Operands[0], sourceA) ? a : b; break;
                        case OpCode.Move: values[(LocalVariable)instruction.Operands[0]] = Read(instruction.Operands[1]); break;
                        case OpCode.Convert or OpCode.NewArr: values[(LocalVariable)instruction.Operands[0]] = Read(instruction.Operands[2]); break;
                        case OpCode.ConditionalJump: next = Read(instruction.Operands[1]) != 0 ? (Block)instruction.Operands[0] : slow; break;
                        case OpCode.Jump: next = (Block)instruction.Operands[0]; break;
                        case OpCode.Return: observed = Read(instruction.Operands[0]); break;
                        case OpCode.Nop: break;
                        default: throw new InvalidOperationException(instruction.ToString());
                    }
                }
                if (observed == null) current = next ?? current.Successors.Single();
            }
            Assert.That(observed, Is.EqualTo(takeFast ? b : a));
        }
    }
}
