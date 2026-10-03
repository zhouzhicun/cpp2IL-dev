using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Access a selected native address on its incoming edge, then join loaded values when needed. Run before
/// metadata resolution can confuse a global slot's address with the value stored in that slot.
/// An explicit edge block keeps the read after the branch, including on critical edges.
/// </summary>
internal static class PhiMemoryLoadRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var joined = cfg.Instructions.Where(i => i.OpCode == OpCode.Phi).Select(i => i.Destination).OfType<LocalVariable>().ToHashSet();
        if (joined.Count == 0) return false;
        var candidates = new Queue<Instruction>(cfg.Instructions.Where(i =>
            AccessMemory(i) is { Base: LocalVariable pointer, Index: null, Scale: 0 }
            && i.NativeMemoryAccess is { Ordered: false, ByteCount: 1 or 2 or 4 or 8, RegisterWidth: 32 or 64 }
            && joined.Contains(pointer)));
        if (candidates.Count == 0) return false;
        var names = new HashSet<string>(method.Locals.Select(l => l.Name));
        names.UnionWith(method.Parameters.Select(p => p.ParameterName));
        var serial = 0;
        var nextBlock = cfg.Blocks.Max(b => b.ID) + 1;
        var changed = false;
        MatchContext? cachedContext = null;
        while (candidates.TryDequeue(out var load))
        {
            var context = cachedContext ??= new MatchContext(method);
            if (AccessMemory(load) is not { } memory) continue;
            var store = load.Operands[0] is MemoryOperand;
            var pointer = (LocalVariable)memory.Base!;
            if (load.MemoryAccessSize != load.NativeMemoryAccess!.ByteCount
                || load.NativeMemoryAccess.ByteCount * 8 > load.NativeMemoryAccess.RegisterWidth
                || store && load.NativeMemoryAccess.Signed
                || load.NativeMemoryAccess.Floating && (load.NativeMemoryAccess.Signed || load.NativeMemoryAccess.ByteCount * 8 != load.NativeMemoryAccess.RegisterWidth)
                || context.MultiplyDefined.Contains(pointer)
                || !context.Definitions.TryGetValue(pointer, out var phi) || phi.OpCode != OpCode.Phi
                || !context.HomeBlock.TryGetValue(phi, out var join)
                || !CanMoveReadToPhi(join, context.HomeBlock[load], load)
                || !context.Dominates(phi, load)
                || join.Predecessors.Count < 2 || phi.Operands.Count != join.Predecessors.Count + 1
                || context.HomeBlock[load].Instructions.TakeWhile(i => !ReferenceEquals(i, load)).Any(i => i.OpCode is not (OpCode.Phi or OpCode.Nop))) continue;
            var predecessors = join.Predecessors.ToArray();
            if (predecessors.Distinct().Count() != predecessors.Length
                || predecessors.Any(p => !ValidEdge(p, join))
                || phi.Operands.Skip(1).Any(o => o is not LocalVariable)) continue;
            var dominators = context.BlockDominators;
            // A store's value must already be available on every incoming edge.
            // Never move a join-local computation (or a field read) before its definition.
            if (store && load.Operands[1] is LocalVariable stored
                && (context.MultiplyDefined.Contains(stored)
                    || (context.Definitions.TryGetValue(stored, out var valueDefinition)
                        ? predecessors.Any(p => !dominators.Dominates(context.HomeBlock[valueDefinition], p))
                        : !method.ParameterLocals.Contains(stored)))) continue;
            var valid = true;
            for (var edge = 0; edge < predecessors.Length; edge++)
            {
                var input = (LocalVariable)phi.Operands[edge + 1];
                if (context.MultiplyDefined.Contains(input)
                    || !HasAddressExpression(input, join, method, context, dominators, new HashSet<LocalVariable>(), [pointer])
                    || !method.ParameterLocals.Contains(input) && (!context.Definitions.TryGetValue(input, out var definition)
                        || !dominators.Dominates(context.HomeBlock[definition], predecessors[edge]))) { valid = false; break; }
            }
            if (!valid) continue;

            var result = store ? null : (LocalVariable)load.Operands[0];
            var values = new List<IOperand>();
            if (result != null) values.Add(result);
            for (var edge = 0; edge < predecessors.Length; edge++)
            {
                var edgeMemory = new MemoryOperand(phi.Operands[edge + 1], null, memory.Addend);
                IOperand destination; IOperand source;
                if (store) { destination = edgeMemory; source = load.Operands[1]; }
                else
                {
                    string name;
                    do { name = "phiLoad" + serial++; } while (!names.Add(name));
                    var value = new LocalVariable(name, new Register(null, "PHI_LOAD_" + name), result!.Type);
                    method.Locals.Add(value); values.Add(value);
                    destination = value; source = edgeMemory;
                }
                var read = new Instruction(-1, OpCode.Move, destination, source)
                {
                    Address = load.Address, MemoryAccessSize = load.MemoryAccessSize,
                    NativeMemoryAccess = load.NativeMemoryAccess, IntegerMoveWidth = load.IntegerMoveWidth,
                };
                var predecessor = predecessors[edge];
                var split = new Block { ID = nextBlock++, Predecessors = [predecessor], Successors = [join],
                    Instructions = [read, new(-1, OpCode.Jump, join)] };
                split.CalculateBlockType();
                predecessor.Successors[predecessor.Successors.IndexOf(join)] = split;
                join.Predecessors[edge] = split;
                if (predecessor.Instructions.LastOrDefault() is { OpCode: OpCode.Jump or OpCode.ConditionalJump } terminator
                    && ReferenceEquals(terminator.Operands[0], join)) terminator.SetOperand(0, split);
                cfg.Blocks.Add(split);
                if (phi.Operands[edge + 1] is LocalVariable input && joined.Contains(input)) candidates.Enqueue(read);
            }
            var loadBlock = context.HomeBlock[load];
            if (!ReferenceEquals(loadBlock, join))
            {
                loadBlock.Instructions.Remove(load);
                var insertion = join.Instructions.TakeWhile(i => i.OpCode is OpCode.Phi or OpCode.Nop).Count();
                join.Instructions.Insert(insertion, load);
                loadBlock.CalculateBlockType();
            }
            load.OpCode = store ? OpCode.Nop : OpCode.Phi;
            load.SetOperands(values);
            // Edge splitting invalidates both topology and def/use snapshots.
            cachedContext = null;
            changed = true;
        }
        if (changed) method.DominatorInfo = new DominatorInfo(cfg);
        return changed;
    }

    private static MemoryOperand? AccessMemory(Instruction instruction) => instruction switch
    {
        { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand memory] } => memory,
        { OpCode: OpCode.Move, Operands: [MemoryOperand memory, LocalVariable or Immediate or FloatLiteral or DoubleLiteral] } => memory,
        _ => null
    };

    // Splitting an ordinary object/receiver phi separates its runtime-class/vtable loads from the
    // receiver chain that call recovery still needs. Only distribute explicit address expressions;
    // an arbitrary loaded pointer or a managed reference is not evidence of a storage address.
    private static bool HasAddressExpression(LocalVariable local, Block consumerJoin, MethodAnalysisContext method,
        MatchContext context, DominatorInfo dominators, HashSet<LocalVariable> seen, HashSet<LocalVariable> selected)
    {
        if (!seen.Add(local) || seen.Count > 64 || context.MultiplyDefined.Contains(local)) return false;
        if (!context.Definitions.TryGetValue(local, out var definition))
            return method.ParameterLocals.Contains(local)
                && (local.IsThis && !method.IsStatic && method.DeclaringType is { IsValueType: true }
                    || !local.IsThis && !local.IsMethodInfo && local.ParameterIndex >= 0 && local.ParameterIndex < method.Parameters.Count
                        && method.Parameters[local.ParameterIndex].ParameterType is ByRefTypeAnalysisContext);
        switch (definition)
        {
            case { OpCode: OpCode.Move, Operands: [_, AddressOf] }: return true;
            case { OpCode: OpCode.Add or OpCode.Subtract, IntegerArithmeticWidth: 64,
                Operands: [_, LocalVariable source, Immediate] }:
                return !DependsOnAddressPhi(source, selected, context);
            case { OpCode: OpCode.Move, IntegerMoveWidth: 64, Operands: [_, LocalVariable source] }:
                return (context.Definitions.TryGetValue(source, out var origin) ? context.Dominates(origin, definition) : method.ParameterLocals.Contains(source))
                    && HasAddressExpression(source, consumerJoin, method, context, dominators, seen, selected);
            case { OpCode: OpCode.Move, MemoryAccessSize: 8,
                NativeMemoryAccess: { ByteCount: 8, RegisterWidth: 64, Floating: false, Ordered: false },
                Operands: [_, MemoryOperand { Base: null, Index: null, Scale: 0 } memory] }:
                return MetadataResolver.ResolveGotIndirection(method.AppContext.LibCpp2IlContext, unchecked((ulong)memory.Addend)) != null;
            case { OpCode: OpCode.Phi }:
                var join = context.HomeBlock[definition];
                if (selected.Contains(local) || !TransparentPath(join, consumerJoin, false)
                    || join.Predecessors.Count < 2 || definition.Operands.Count != join.Predecessors.Count + 1
                    || join.Predecessors.Distinct().Count() != join.Predecessors.Count
                    || join.Predecessors.Any(p => !ValidEdge(p, join))) return false;
                var nestedSelected = new HashSet<LocalVariable>(selected) { local };
                for (var edge = 0; edge < join.Predecessors.Count; edge++)
                {
                    if (definition.Operands[edge + 1] is not LocalVariable input
                        || context.MultiplyDefined.Contains(input)
                        || !method.ParameterLocals.Contains(input) && (!context.Definitions.TryGetValue(input, out var inputDefinition)
                            || !dominators.Dominates(context.HomeBlock[inputDefinition], join.Predecessors[edge]))
                        || !HasAddressExpression(input, join, method, context, dominators, new HashSet<LocalVariable>(seen), nestedSelected)) return false;
                }
                return true;
            default: return false;
        }
    }

    // A nested phi's incoming read can move only through an unconditional corridor with no work.
    // In particular, a later branch, call, read or write must remain before the memory access.
    private static bool TransparentPath(Block start, Block end, bool uniqueEndPredecessor)
    {
        var visited = new HashSet<Block>();
        for (var current = start; !ReferenceEquals(current, end);)
        {
            if (!visited.Add(current) || current.Successors.Count != 1
                || current.Instructions.Any(i => i.OpCode is not (OpCode.Phi or OpCode.Nop or OpCode.Jump))) return false;
            var next = current.Successors[0];
            if (!ValidEdge(current, next) || (uniqueEndPredecessor || !ReferenceEquals(next, end)) && next.Predecessors.Count != 1) return false;
            current = next;
        }
        return !ReferenceEquals(start, end);
    }

    private static bool CanMoveReadToPhi(Block join, Block loadBlock, Instruction load)
        => ReferenceEquals(join, loadBlock) || TransparentPath(join, loadBlock, true);

    // An induction address feeds the selected pointer back into its next iteration. Keep that
    // recurrence intact for array-stride and runtime-table recognition; distributing its reads
    // before those passes destroys the common affine base and component-access grouping.
    private static bool DependsOnAddressPhi(LocalVariable source, HashSet<LocalVariable> selected, MatchContext context)
    {
        var pending = new Stack<LocalVariable>(); var seen = new HashSet<LocalVariable>(); pending.Push(source);
        while (pending.TryPop(out var local))
        {
            if (selected.Contains(local)) return true;
            if (!seen.Add(local)) continue;
            if (seen.Count > 128 || context.MultiplyDefined.Contains(local)) return true;
            if (context.Definitions.TryGetValue(local, out var definition)
                && definition.OpCode is OpCode.Move or OpCode.Add or OpCode.Subtract or OpCode.Phi)
                foreach (var input in definition.Sources.OfType<LocalVariable>()) pending.Push(input);
        }
        return false;
    }

    private static bool ValidEdge(Block predecessor, Block join)
    {
        if (predecessor.Successors.Count(s => ReferenceEquals(s, join)) != 1) return false;
        var end = predecessor.Instructions.LastOrDefault();
        return predecessor.Successors.Count switch
        {
            1 => end == null || end.IsFallThrough
                || end is { OpCode: OpCode.Jump, Operands: [Block target] } && ReferenceEquals(target, join),
            2 => end is { OpCode: OpCode.ConditionalJump, Operands: [Block target, _] }
                && predecessor.Successors.Contains(target) && predecessor.Successors[0] != predecessor.Successors[1],
            _ => false,
        };
    }
}
