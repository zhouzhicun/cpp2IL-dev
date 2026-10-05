using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.DataFlow;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Type surviving native address values from their complete producer graph, after managed recovery.
/// A memory-base use is not evidence of a pointer, and taking an address never types its storage.</summary>
internal static class LateNativeAddressTyping
{
    private sealed class Proof
    {
        internal readonly HashSet<LocalVariable> Dependencies = [];
        internal bool Root;
    }

    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        if (pointerSize is not (4 or 8)) return false;
        var instructions = cfg.Instructions;
        var excluded = new HashSet<LocalVariable>(method.ParameterLocals);
        var hiddenWrites = new HashSet<int>();
        void ExcludeStorage(IOperand operand)
        {
            switch (operand)
            {
                case AddressOf { Target: LocalVariable storage }: excluded.Add(storage); break;
                case AddressOf address: ExcludeStorage(address.Target); break;
                case FieldReference field: excluded.Add(field.Local); break;
                case ArrayAccess array: excluded.Add(array.Array); ExcludeStorage(array.Index); break;
                case ArrayLength length: excluded.Add(length.Array); break;
                case MemoryOperand memory:
                    if (memory.Base != null) ExcludeStorage(memory.Base);
                    if (memory.Index != null) ExcludeStorage(memory.Index);
                    break;
            }
        }
        foreach (var instruction in instructions)
        {
            if (instruction.ImplicitDefinition is { } hidden) hiddenWrites.Add(hidden.Number);
            if (instruction.AggregateFrameDefinitions != null)
                foreach (var aggregate in instruction.AggregateFrameDefinitions) hiddenWrites.Add(aggregate.Number);
            foreach (var operand in instruction.Operands) ExcludeStorage(operand);
            if (instruction.OpCode is OpCode.ReadLocal or OpCode.WriteLocal
                && instruction.Operands[instruction.OpCode == OpCode.ReadLocal ? 1 : 0] is LocalVariable cell) excluded.Add(cell);
        }
        var definitions = instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToArray());
        var candidates = definitions.Keys.Where(l => l.Type == null && l.ParameterIndex < 0 && !l.IsThis && !l.IsMethodInfo
            && l.ReferenceTypeResolution is not { HasConflict: true } and not { PendingSource: true }
            && ReferenceTypeConstraints.Allows(l, method.AppContext.SystemTypes.SystemIntPtrType)
            && FrameSlots.OffsetOf(l) == null && !excluded.Contains(l) && !hiddenWrites.Contains(l.Register.Number)
            && definitions[l].All(d => PlainMove(d, pointerSize)
                || PointerArithmeticInferrer.TryGetPointerOperand(d, pointerSize, out _)
                || d.OpCode == OpCode.Phi && Clean(d) && d.IntegerMoveWidth == 0 && d.Operands.Count > 1)).ToHashSet();
        if (candidates.Count == 0) return false;

        // A grounded address graph needs at least one explicit native/stack root.
        // Avoid block-wide definite-assignment sets for methods that contain only
        // opaque loads, calls, numeric copies or self-supporting pointer cycles.
        if (!candidates.Any(l => definitions[l].Any(d => PlainMove(d, pointerSize)
                ? PointerArithmeticInferrer.StableNativeRoot(d.Operands[1])
                : PointerArithmeticInferrer.TryGetPointerOperand(d, pointerSize, out var root)
                    ? PointerArithmeticInferrer.StableNativeRoot(root)
                    : d.OpCode == OpCode.Phi && d.Operands.Skip(1).Any(PointerArithmeticInferrer.StableNativeRoot)))) return false;

        // A producer somewhere in the method is insufficient: every use must have a
        // definition on all paths. Phi operands are checked at their predecessor exits.
        var defined = new BlockDataFlow<HashSet<LocalVariable>>(cfg, [],
            predecessors =>
            {
                if (predecessors.Count == 0) return [];
                var common = new HashSet<LocalVariable>(predecessors[0]);
                foreach (var predecessor in predecessors.Skip(1)) common.IntersectWith(predecessor);
                return common;
            },
            (block, input) =>
            {
                var output = new HashSet<LocalVariable>(input);
                foreach (var instruction in block.Instructions)
                    if (instruction.Destination is LocalVariable destination && candidates.Contains(destination)) output.Add(destination);
                return output;
            }, (a, b) => a.SetEquals(b));
        var proofs = candidates.ToDictionary(l => l, _ => new Proof());
        var rejected = new HashSet<LocalVariable>();
        foreach (var block in cfg.Blocks)
        {
            if (!defined.Inputs.TryGetValue(block, out var input)) continue;
            var available = new HashSet<LocalVariable>(input);
            foreach (var instruction in block.Instructions)
            {
                var destinationIndex = instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
                for (var index = 0; index < instruction.Operands.Count; index++)
                {
                    if (index == destinationIndex && instruction.Destination is LocalVariable) continue;
                    var at = available;
                    if (instruction.OpCode == OpCode.Phi)
                    {
                        if (index == 0) continue;
                        if (index > block.Predecessors.Count || !defined.Outputs.TryGetValue(block.Predecessors[index - 1], out at)) at = [];
                    }
                    foreach (var read in OperandLocals.Read(instruction.Operands[index]))
                        if (candidates.Contains(read) && !at.Contains(read)) rejected.Add(read);
                }
                if (instruction.Destination is not LocalVariable destination || !proofs.TryGetValue(destination, out var proof)) continue;
                bool Operand(IOperand operand, HashSet<LocalVariable> at)
                {
                    if (PointerArithmeticInferrer.StableNativeRoot(operand))
                    { proof.Root = true; return true; }
                    if (operand is not LocalVariable local || !candidates.Contains(local) || !at.Contains(local)) return false;
                    proof.Dependencies.Add(local);
                    return true;
                }
                var valid = false;
                if (PlainMove(instruction, pointerSize)) valid = Operand(instruction.Operands[1], available);
                else if (PointerArithmeticInferrer.TryGetPointerOperand(instruction, pointerSize, out var pointer))
                    valid = Operand(pointer, available);
                else if (instruction.OpCode == OpCode.Phi && Clean(instruction) && instruction.IntegerMoveWidth == 0
                    && instruction.Operands.Count == block.Predecessors.Count + 1 && block.Predecessors.Count > 0)
                {
                    valid = true;
                    for (var index = 0; index < block.Predecessors.Count; index++)
                        if (!defined.Outputs.TryGetValue(block.Predecessors[index], out var predecessor)
                            || !Operand(instruction.Operands[index + 1], predecessor)) valid = false;
                }
                if (!valid) rejected.Add(destination);
                available.Add(destination);
            }
        }

        var readers = candidates.ToDictionary(l => l, _ => new HashSet<LocalVariable>());
        foreach (var (local, proof) in proofs)
            foreach (var dependency in proof.Dependencies) readers[dependency].Add(local);
        var pending = new Queue<LocalVariable>(rejected);
        void RejectDependents()
        {
            while (pending.TryDequeue(out var invalid))
                foreach (var reader in readers[invalid])
                    if (rejected.Add(reader)) pending.Enqueue(reader);
        }
        RejectDependents();

        // Accept grounded loop-carried pointers, but not self-supporting cycles.
        // Afterwards invalidate users of any ungrounded incoming edge, even when
        // another edge of their phi does have a real address root.
        var grounded = proofs.Where(p => p.Value.Root && !rejected.Contains(p.Key)).Select(p => p.Key).ToHashSet();
        pending = new Queue<LocalVariable>(grounded);
        while (pending.TryDequeue(out var known))
            foreach (var reader in readers[known])
                if (!rejected.Contains(reader) && grounded.Add(reader)) pending.Enqueue(reader);
        foreach (var local in candidates)
            if (!grounded.Contains(local) && rejected.Add(local)) pending.Enqueue(local);
        RejectDependents();

        var changed = false;
        foreach (var local in candidates)
            if (!rejected.Contains(local))
            { local.Type = method.AppContext.SystemTypes.SystemIntPtrType; changed = true; }
        return changed;
    }

    private static bool PlainMove(Instruction instruction, int pointerSize)
        => instruction.OpCode == OpCode.Move && instruction.Operands.Count == 2 && Clean(instruction)
            && (instruction.IntegerMoveWidth == pointerSize * 8
                || instruction.IntegerMoveWidth == 0 && (instruction.Address == 0 || instruction.Operands[1] is AddressOf));

    private static bool Clean(Instruction instruction)
        => instruction.MemoryAccessSize == 0 && instruction.NativeMemoryAccess == null && instruction.NativeMemoryLane == null
            && instruction.IntegerArithmeticWidth == 0 && instruction.IntegerShiftWidth == 0 && instruction.IntegerComparisonWidth == 0
            && instruction.FloatingArithmeticWidth == 0
            && instruction.FloatingMoveWidth == 0 && instruction.SimdMoveWidth == 0 && instruction.IntegerToFloatBitMoveWidth == 0
            && instruction.NativeSimdOperation == null && instruction.AggregateStoreSize == 0 && instruction.ImplicitDefinition == null
            && !instruction.PreserveAggregateLanes && instruction.IntegerAggregateLowLaneType == null && instruction.IntegerAggregateReturnCall == null
            && instruction.AggregateFrameDefinitions is not { Count: > 0 };
}
