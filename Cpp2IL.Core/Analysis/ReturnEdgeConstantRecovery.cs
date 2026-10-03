using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Specialize direct SSA returns using whole-value constants proved on every incoming edge.
/// This proof reads phi inputs without rewriting them; mutable storage is never a value fact.</summary>
internal static class ReturnEdgeConstantRecovery
{
    private sealed record Equality(LocalVariable Value, Immediate Constant, Block Edge);

    public static bool Run(MethodAnalysisContext method) => Run(method.ControlFlowGraph!, method.ReturnType);

    private static bool Run(ISILControlFlowGraph cfg, TypeAnalysisContext returnType)
    {
        var instructions = cfg.Instructions;
        var returns = IsIntegerOrReference(returnType)
            ? instructions.Where(i => i.OpCode == OpCode.Return && i.Operands.Count == 1).ToList() : [];
        if (returns.Count == 0) return false;
        var definitions = new Dictionary<LocalVariable, Instruction>();
        var unstable = LocalStorageAccess.Collect(cfg);
        var positions = new Dictionary<Instruction, (Block Block, int Index)>();
        foreach (var block in cfg.Blocks)
            for (var i = 0; i < block.Instructions.Count; i++) positions[block.Instructions[i]] = (block, i);
        DominatorInfo? dominators = null;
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
        // Only carry facts capable of reaching a return, including its copy/phi dependencies.
        var tracked = new HashSet<LocalVariable>(returns.SelectMany(i => i.Operands).OfType<LocalVariable>());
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
            var state = Incoming(block);
            if (state == null) continue;
            // Unvisited edges are lattice top, not evidence. Rewriting waits until every reachable edge settles.
            foreach (var instruction in block.Instructions)
                Transfer(block, instruction, state);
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
        if (returns.Count != 0)
            foreach (var block in cfg.Blocks)
            {
                var state = Incoming(block);
                if (state == null) continue;
                foreach (var instruction in block.Instructions)
                {
                    if (returns.Contains(instruction) && instruction.Operands[0] is LocalVariable local
                        && tracked.Contains(local) && state.TryGetValue(local, out var value)
                        && (returnType.IsValueType || value.Value == 0))
                    {
                        instruction.SetOperand(0, value);
                        changed = true;
                    }
                    Transfer(block, instruction, state);
                }
            }
        return changed;

        void Enqueue(Block block) { if (queued.Add(block)) work.Enqueue(block); }

        Dictionary<LocalVariable, Immediate>? Incoming(Block block)
        {
            Dictionary<LocalVariable, Immediate>? state = block == cfg.EntryBlock ? [] : null;
            foreach (var predecessor in block.Predecessors)
            {
                if (!edges.TryGetValue((predecessor, block), out var incoming)) continue;
                if (state == null) state = new(incoming);
                else foreach (var local in state.Keys.ToList())
                    if (!incoming.TryGetValue(local, out var other) || other != state[local]) state.Remove(local);
            }
            return state;
        }

        void Transfer(Block block, Instruction instruction, Dictionary<LocalVariable, Immediate> state)
        {
            if (instruction.Destination is not LocalVariable destination) return;
            Immediate? value = null;
            if (tracked.Contains(destination))
            {
                if (instruction is { OpCode: OpCode.Move, Operands: [_, var source], MemoryAccessSize: 0, NativeMemoryAccess: null }
                    && Constant(source, state) is { } copied)
                {
                    // W-register copies zero-extend their low 32 bits. Memory copies are not SSA identities.
                    if (instruction.IntegerMoveWidth == 32) value = new Immediate(unchecked((uint)copied.Value));
                    else if (instruction.IntegerMoveWidth is 0 or 64) value = copied;
                }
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
            // A loop may execute the same SSA definition again. Kill facts before publishing its new value.
            state.Remove(destination);
            if (value is { } constant) state[destination] = constant;
        }

        bool DefinitionDominates(LocalVariable local, Instruction use)
        {
            if (!definitions.TryGetValue(local, out var definition)) return true; // SSA entry value
            if (!positions.TryGetValue(definition, out var from) || !positions.TryGetValue(use, out var to)) return false;
            dominators ??= new DominatorInfo(cfg);
            return from.Block == to.Block ? from.Index < to.Index : dominators.Dominates(from.Block, to.Block);
        }

        Equality? EqualityOnEdge(Block block)
        {
            if (block.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [var target, var condition] }
                || block.Successors.Count != 2 || block.Successors[0] == block.Successors[1]) return null;
            var taken = target as Block ?? (target is Instruction instruction ? cfg.FindBlockByInstruction(instruction) : null);
            if (taken == null || !block.Successors.Contains(taken)) return null;
            var equalityTaken = true;
            var seen = new HashSet<LocalVariable>();
            var use = block.Instructions[^1];
            while (condition is LocalVariable local && seen.Add(local) && !unstable.Contains(local) && definitions.TryGetValue(local, out var definition))
            {
                if (!DefinitionDominates(local, use)) return null;
                use = definition;
                if (definition is { OpCode: OpCode.Move, Operands: [_, var copied] }) { condition = copied; continue; }
                if (definition is { OpCode: OpCode.Not, Operands: [_, var inner] }) { equalityTaken = !equalityTaken; condition = inner; continue; }
                if (definition is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, IntegerComparisonWidth: 64, Operands: [_, var a, var b] }) return null;
                if (definition.OpCode == OpCode.CheckNotEqual) equalityTaken = !equalityTaken;
                if (a is Immediate) (a, b) = (b, a);
                if (a is not LocalVariable value || b is not Immediate constant || unstable.Contains(value) || !DefinitionDominates(value, definition)) return null;
                return new Equality(value, constant, equalityTaken ? taken : block.Successors.First(s => s != taken));
            }
            return null;
        }
    }

    private static bool IsIntegerOrReference(TypeAnalysisContext type) => type is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
        && (!type.IsValueType || type.IsEnumType || type.FullName is "System.Boolean" or "System.Char" or "System.SByte" or "System.Byte"
            or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr");

    private static Immediate? Constant(IOperand operand, Dictionary<LocalVariable, Immediate> state) => operand switch
    {
        Immediate immediate => immediate,
        LocalVariable local when state.TryGetValue(local, out var value) => value,
        _ => null,
    };

    private static bool Same(Dictionary<LocalVariable, Immediate> a, Dictionary<LocalVariable, Immediate> b)
        => a.Count == b.Count && a.All(pair => b.TryGetValue(pair.Key, out var other) && pair.Value == other);
}
