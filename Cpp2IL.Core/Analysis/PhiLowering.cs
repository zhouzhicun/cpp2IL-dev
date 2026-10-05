using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Plan all edge transfers before mutating the graph. A phi is a path-selected
/// value; its lowering must not turn it into an unconditional predecessor write.
/// </summary>
internal static class PhiLowering
{
    private sealed record EdgePlan(Block From, Block To, int PredecessorIndex,
        List<ParallelCopySchedule.Transfer> Transfers, bool Split, bool Taken);

    internal static void Run(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;
        var plans = new List<EdgePlan>();
        var phis = new List<Instruction>();
        Inference.ZeroValueFacts? zeros = null;
        IOperand EdgeSource(LocalVariable destination, IOperand source)
        {
            // Native zero may have been a null argument on an earlier call and
            // an integer/char on this edge. Preserve both type contracts; prove
            // the producer bits instead of casting a managed reference to I4.
            if (source is LocalVariable value && Inference.ReferenceTypeConstraints.IsReference(value.Type)
                && destination.Type is { } scalar && ScalarMemoryRecovery.IsScalar(scalar)
                && (zeros ??= new(graph, method.ParameterLocals)).IsZero(value)) return new Immediate(0);
            return source;
        }
        foreach (var block in graph.Blocks)
        {
            var blockPhis = block.Instructions.Where(i => i.OpCode == OpCode.Phi).ToArray();
            if (blockPhis.Length == 0) continue;
            var destinations = new HashSet<LocalVariable>();
            foreach (var phi in blockPhis)
            {
                if (phi.Destination is not LocalVariable destination || !destinations.Add(destination))
                    throw new InvalidOperationException($"Invalid or duplicate phi destination at block {block.ID}, method 0x{method.UnderlyingPointer:X}.");
                if (phi.Operands.Count != block.Predecessors.Count + 1)
                    throw new InvalidOperationException($"Phi inputs ({phi.Operands.Count - 1}) do not match predecessors ({block.Predecessors.Count}) at block {block.ID}, method 0x{method.UnderlyingPointer:X}.");
                phis.Add(phi);
            }
            for (var index = 0; index < block.Predecessors.Count; index++)
            {
                var predecessor = block.Predecessors[index];
                if (!predecessor.Successors.Contains(block)) throw new InvalidOperationException("Phi edge is not reciprocal.");
                var transfers = blockPhis.Select(p => new ParallelCopySchedule.Transfer((LocalVariable)p.Operands[0],
                        EdgeSource((LocalVariable)p.Operands[0], p.Operands[index + 1])))
                    .Where(p => !ReferenceEquals(p.Destination, p.Source)).ToList();
                if (transfers.Count == 0) continue;
                var split = ReferenceEquals(predecessor, graph.EntryBlock) || predecessor.Successors.Count > 1;
                var terminator = predecessor.Instructions.LastOrDefault();
                var taken = false;
                if (predecessor.Successors.Count > 1)
                {
                    if (terminator is not { OpCode: OpCode.ConditionalJump } || predecessor.Successors.Count != 2)
                        throw new InvalidOperationException("Phi lowering requires a resolved conditional edge.");
                    var target = terminator.Operands[0] as Block
                        ?? graph.FindBlockByInstruction(terminator.Operands[0] as Instruction);
                    if (target == null || !predecessor.Successors.Contains(target))
                        throw new InvalidOperationException("Phi branch target is not a successor.");
                    taken = ReferenceEquals(target, block);
                }
                plans.Add(new(predecessor, block, index, transfers, split, taken));
            }
        }

        HashSet<int>? registerNumbers = null;
        var nextRegister = int.MinValue;
        var temporaryIndex = 0;
        LocalVariable Snapshot(LocalVariable value)
        {
            registerNumbers ??= graph.Instructions.SelectMany(i => i.Operands.SelectMany(OperandLocals.Read))
                .Concat(method.ParameterLocals).Concat(method.Locals).Select(l => l.Register.Number).ToHashSet();
            while (!registerNumbers.Add(nextRegister)) nextRegister++;
            var name = "PHI_SNAPSHOT_" + temporaryIndex++;
            var temporary = new LocalVariable(name, new Register(nextRegister++, name), value.Type);
            method.Locals.Add(temporary);
            return temporary;
        }

        var nextBlock = graph.Blocks.Max(b => b.ID) + 1;
        // Preserve existing block order, inserting edge blocks beside their source.
        // The CIL emitter follows explicit CFG edges, not physical fallthrough.
        var bridges = new Dictionary<Block, List<Block>>();
        foreach (var plan in plans)
        {
            var moves = ParallelCopySchedule.Build(plan.Transfers, Snapshot)
                .Select(t => new Instruction(-1, OpCode.Move, t.Destination, t.Source)).ToList();
            if (!plan.Split)
            {
                var insertAt = plan.From.Instructions.Count;
                if (insertAt > 0 && !plan.From.Instructions[^1].IsFallThrough) insertAt--;
                plan.From.Instructions.InsertRange(insertAt, moves);
                plan.From.CalculateBlockType();
                continue;
            }
            var edge = new Block { ID = nextBlock++, BlockType = BlockType.OneWay, Instructions = moves,
                Predecessors = [plan.From], Successors = [plan.To] };
            edge.Instructions.Add(new(-1, OpCode.Jump, plan.To));
            plan.From.Successors[plan.From.Successors.IndexOf(plan.To)] = edge;
            plan.To.Predecessors[plan.PredecessorIndex] = edge;
            if (plan.Taken) plan.From.Instructions[^1].SetOperand(0, edge);
            if (!bridges.TryGetValue(plan.From, out var siblings)) bridges[plan.From] = siblings = [];
            siblings.Add(edge);
        }
        if (bridges.Count != 0)
        {
            var ordered = new List<Block>(graph.Blocks.Count + bridges.Sum(p => p.Value.Count));
            foreach (var block in graph.Blocks)
            {
                ordered.Add(block);
                if (bridges.TryGetValue(block, out var edges)) ordered.AddRange(edges);
            }
            graph.Blocks = ordered;
        }
        // Retire working phis only after their edge semantics have been installed.
        // The evidence archive retains their earlier versions and original native input.
        foreach (var phi in phis) { phi.OpCode = OpCode.Nop; phi.SetOperands(); }
        graph.RemoveNops();
        graph.RemoveEmptyBlocks();
        method.DominatorInfo = null; // Topology changed; no later rule may reuse the SSA-era tree.
    }
}
