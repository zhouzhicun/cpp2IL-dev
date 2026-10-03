using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Specialize SSA phi inputs using constants proved on their own incoming control-flow edge.</summary>
internal static class PhiEdgeConstantRecovery
{
    private sealed record Equality(LocalVariable Value, Immediate Constant, Block Edge);

    public static bool Run(MethodAnalysisContext method)
    {
        // Return facts are proved before phi specialization consumes the original SSA inputs.
        var returnsChanged = ReturnEdgeConstantRecovery.Run(method);
        return Run(method.ControlFlowGraph!) || returnsChanged;
    }

    internal static bool Run(ISILControlFlowGraph cfg)
    {
        var instructions = cfg.Instructions;
        var phis = instructions.Where(i => i.OpCode == OpCode.Phi).ToList();
        if (phis.Count == 0) return false;
        var definitions = new Dictionary<LocalVariable, Instruction>();
        var unstable = new HashSet<LocalVariable>();
        foreach (var instruction in instructions)
        {
            if (instruction.Destination is LocalVariable local)
            {
                if (definitions.ContainsKey(local)) unstable.Add(local);
                definitions[local] = instruction;
            }
            foreach (var operand in instruction.Operands)
            {
                if (operand is AddressOf { Target: LocalVariable addressed }) unstable.Add(addressed);
                if (operand is AddressOf { Target: FieldReference field }) unstable.Add(field.Local);
            }
            if (instruction is { OpCode: OpCode.Move, Operands: [FieldReference stored, _] }) unstable.Add(stored.Local);
        }
        // Only carry facts capable of reaching a phi, including its copy/phi dependencies.
        var tracked = new HashSet<LocalVariable>(phis.SelectMany(i => i.Operands.Skip(1)).OfType<LocalVariable>());
        var dependencies = new Queue<LocalVariable>(tracked);
        while (dependencies.Count != 0)
        {
            var local = dependencies.Dequeue();
            if (!definitions.TryGetValue(local, out var definition) || definition.OpCode is not (OpCode.Move or OpCode.Phi)) continue;
            foreach (var source in definition.Operands.Skip(1).OfType<LocalVariable>())
                if (tracked.Add(source)) dependencies.Enqueue(source);
        }
        tracked.ExceptWith(unstable);
        var equalities = new Dictionary<Block, Equality>();
        foreach (var block in cfg.Blocks)
            if (EqualityOnEdge(block) is { } equality && tracked.Contains(equality.Value)) equalities[block] = equality;
        if (equalities.Count == 0) return false;

        var edges = new Dictionary<(Block From, Block To), Dictionary<LocalVariable, Immediate>>();
        var work = new Queue<Block>(); var queued = new HashSet<Block>();
        Enqueue(cfg.EntryBlock);
        while (work.Count != 0)
        {
            var block = work.Dequeue(); queued.Remove(block);
            Dictionary<LocalVariable, Immediate>? state = block == cfg.EntryBlock ? [] : null;
            foreach (var predecessor in block.Predecessors)
            {
                if (!edges.TryGetValue((predecessor, block), out var incoming)) continue;
                if (state == null) state = new(incoming);
                else foreach (var local in state.Keys.ToList())
                    if (!incoming.TryGetValue(local, out var other) || other != state[local]) state.Remove(local);
            }
            if (state == null) continue;
            // Unvisited edges are lattice top, not evidence. Rewriting waits until every reachable edge settles.
            foreach (var instruction in block.Instructions)
            {
                if (instruction.Destination is not LocalVariable destination) continue;
                Immediate? value = null;
                if (tracked.Contains(destination))
                {
                    if (instruction is { OpCode: OpCode.Move, Operands: [_, var source] }) value = Constant(source, state);
                    else if (instruction.OpCode == OpCode.Phi && instruction.Operands.Count == block.Predecessors.Count + 1)
                    {
                        for (var p = 0; p < block.Predecessors.Count; p++)
                        {
                            if (!edges.TryGetValue((block.Predecessors[p], block), out var incoming)) continue;
                            var input = Constant(instruction.Operands[p + 1], incoming);
                            if (input == null || value != null && input != value) { value = null; break; }
                            value = input;
                        }
                    }
                }
                // A loop can execute the same SSA definition again; old edge facts cannot survive that definition.
                state.Remove(destination);
                if (value is { } constant) state[destination] = constant;
            }
            foreach (var successor in block.Successors)
            {
                var outgoing = new Dictionary<LocalVariable, Immediate>(state);
                if (equalities.TryGetValue(block, out var equality) && equality.Edge == successor)
                    outgoing[equality.Value] = equality.Constant;
                if (edges.TryGetValue((block, successor), out var previous) && Same(previous, outgoing)) continue;
                edges[(block, successor)] = outgoing;
                Enqueue(successor);
            }
        }

        var changed = false;
        foreach (var block in cfg.Blocks)
        foreach (var phi in block.Instructions.Where(i => i.OpCode == OpCode.Phi && i.Operands.Count == block.Predecessors.Count + 1))
        for (var p = 0; p < block.Predecessors.Count; p++)
            if (phi.Operands[p + 1] is LocalVariable local && tracked.Contains(local)
                && edges.TryGetValue((block.Predecessors[p], block), out var incoming) && incoming.TryGetValue(local, out var constant))
            {
                phi.SetOperand(p + 1, constant);
                changed = true;
            }
        return changed;

        void Enqueue(Block block) { if (queued.Add(block)) work.Enqueue(block); }

        Equality? EqualityOnEdge(Block block)
        {
            if (block.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [var target, var condition] }
                || block.Successors.Count != 2 || block.Successors[0] == block.Successors[1]) return null;
            var taken = target as Block ?? (target is Instruction instruction ? cfg.FindBlockByInstruction(instruction) : null);
            if (taken == null || !block.Successors.Contains(taken)) return null;
            var equalityTaken = true;
            var seen = new HashSet<LocalVariable>();
            while (condition is LocalVariable local && seen.Add(local) && !unstable.Contains(local) && definitions.TryGetValue(local, out var definition))
            {
                if (definition is { OpCode: OpCode.Move, Operands: [_, var copied] }) { condition = copied; continue; }
                if (definition is { OpCode: OpCode.Not, Operands: [_, var inner] }) { equalityTaken = !equalityTaken; condition = inner; continue; }
                if (definition is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, IntegerComparisonWidth: 64, Operands: [_, var a, var b] }) return null;
                if (definition.OpCode == OpCode.CheckNotEqual) equalityTaken = !equalityTaken;
                if (a is Immediate) (a, b) = (b, a);
                if (a is not LocalVariable value || b is not Immediate constant || unstable.Contains(value)) return null;
                return new Equality(value, constant, equalityTaken ? taken : block.Successors.First(s => s != taken));
            }
            return null;
        }
    }

    private static Immediate? Constant(IOperand operand, Dictionary<LocalVariable, Immediate> state) => operand switch
    {
        Immediate immediate => immediate,
        LocalVariable local when state.TryGetValue(local, out var value) => value,
        _ => null,
    };

    private static bool Same(Dictionary<LocalVariable, Immediate> a, Dictionary<LocalVariable, Immediate> b)
        => a.Count == b.Count && a.All(pair => b.TryGetValue(pair.Key, out var other) && pair.Value == other);
}
