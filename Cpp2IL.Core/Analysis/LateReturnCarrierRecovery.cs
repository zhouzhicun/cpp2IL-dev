using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Recheck a return-only copy after final edge pruning removes a conflicting SSA input.</summary>
internal static class LateReturnCarrierRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (!ReferenceTypeConstraints.IsReference(method.ReturnType) || method.ControlFlowGraph is not { } cfg)
            return false;
        // Correctly typed methods pay only for this scan; no new type fixed point or dominator table.
        var candidates = cfg.Instructions.Where(i => i is { OpCode: OpCode.Return, Operands: [LocalVariable] })
            .Select(i => (LocalVariable)i.Operands[0]).Distinct()
            .Where(l => !ReferenceTypeConstraints.IsReference(l.Type) || !ReferenceTypeConstraints.Assignable(l.Type, method.ReturnType))
            .ToArray();
        if (candidates.Length == 0) return false;

        var reachable = new HashSet<Block>();
        var pending = new Stack<Block>(); pending.Push(cfg.EntryBlock);
        while (pending.TryPop(out var block))
            if (reachable.Add(block)) foreach (var next in block.Successors) pending.Push(next);
        var definitions = new Dictionary<LocalVariable, List<Instruction>>();
        var readers = new Dictionary<LocalVariable, List<Instruction>>();
        var sites = new Dictionary<Instruction, (Block Block, int Index)>();
        var exposed = new HashSet<LocalVariable>();
        foreach (var block in cfg.Blocks.Where(reachable.Contains))
        for (var index = 0; index < block.Instructions.Count; index++)
        {
            var instruction = block.Instructions[index];
            if (instruction.OpCode == OpCode.Nop) continue;
            sites[instruction] = (block, index);
            if (instruction.Destination is LocalVariable destination)
            {
                if (!definitions.TryGetValue(destination, out var writes)) definitions[destination] = writes = [];
                writes.Add(instruction);
            }
            var destinationIndex = instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
            for (var operandIndex = 0; operandIndex < instruction.Operands.Count; operandIndex++)
            {
                var operand = instruction.Operands[operandIndex];
                CollectAddresses(operand);
                if (operandIndex == destinationIndex && ReferenceEquals(operand, instruction.Destination)) continue;
                foreach (var read in Locals(operand))
                {
                    if (!readers.TryGetValue(read, out var uses)) readers[read] = uses = [];
                    uses.Add(instruction);
                }
            }
            if (instruction.OpCode is OpCode.ReadLocal or OpCode.WriteLocal
                && instruction.Operands[instruction.OpCode == OpCode.ReadLocal ? 1 : 0] is LocalVariable storage)
                exposed.Add(storage);
        }

        var changed = false;
        foreach (var carrier in candidates)
        {
            if (carrier.IsThis || carrier.IsMethodInfo || carrier.ParameterIndex >= 0 || method.ParameterLocals.Contains(carrier)
                || Unsettled(carrier) || exposed.Contains(carrier)
                || !definitions.TryGetValue(carrier, out var assignments) || assignments.Count != 1
                || assignments[0] is not { OpCode: OpCode.Move, Operands: [_, LocalVariable source],
                    MemoryAccessSize: 0, NativeMemoryAccess: null, NativeMemoryLane: null, NativeSimdOperation: null,
                    FloatingMoveWidth: 0, SimdMoveWidth: 0, IntegerToFloatBitMoveWidth: 0, AggregateStoreSize: 0 } copy
                || !(copy.IntegerMoveWidth == 64 || copy.IntegerMoveWidth == 0 && copy.Address == 0)
                || !readers.TryGetValue(carrier, out var returns) || returns.Count == 0
                || returns.Any(i => i is not { OpCode: OpCode.Return, Operands: [LocalVariable returned] }
                    || !ReferenceEquals(returned, carrier) || !Dominates(copy, i))
                || source.IsThis || source.IsMethodInfo || source.ParameterIndex >= 0 || method.ParameterLocals.Contains(source)
                || Unsettled(source) || exposed.Contains(source)
                || !definitions.TryGetValue(source, out var producers) || producers.Count != 1
                || producers[0] is not { OpCode: OpCode.Call, Operands: [MethodAnalysisContext callee, _, ..] } producer
                || !ReferenceTypeConstraints.IsReference(callee.ReturnType)
                || !MethodIdentity.SameType(source.Type, callee.ReturnType)
                || !ReferenceTypeConstraints.Assignable(callee.ReturnType, method.ReturnType)
                || !Dominates(producer, copy)) continue;
            // A resolved managed reference return occupies the full pointer register.
            // Only its return carrier changes; preserve instruction identities and type evidence.
            carrier.Type = callee.ReturnType;
            changed = true;
        }
        return changed;

        bool Dominates(Instruction definition, Instruction use)
        {
            var from = sites[definition]; var to = sites[use];
            if (from.Block == to.Block) return from.Index < to.Index;
            // A path reaching the use without passing the defining block disproves dominance.
            // This bounded graph walk avoids building all-pairs dominance sets for a late check.
            var visited = new HashSet<Block>(); var search = new Stack<Block>(); search.Push(cfg.EntryBlock);
            while (search.TryPop(out var current))
            {
                if (current == from.Block || !visited.Add(current)) continue;
                if (current == to.Block) return false;
                foreach (var next in current.Successors) search.Push(next);
            }
            return true;
        }
        void CollectAddresses(IOperand operand)
        {
            if (operand is AddressOf address)
                foreach (var local in Locals(address.Target)) exposed.Add(local);
            else if (operand is MemoryOperand memory)
            {
                if (memory.Base != null) CollectAddresses(memory.Base);
                if (memory.Index != null) CollectAddresses(memory.Index);
            }
            else if (operand is ArrayAccess array) CollectAddresses(array.Index);
            else if (operand is RuntimeMethodInfoAnalysisContext { VirtualDispatchReceiver: { } receiver }) CollectAddresses(receiver);
        }
    }

    private static bool Unsettled(LocalVariable value) => value.ReferenceTypeResolution is { HasConflict: true } or { PendingSource: true };

    private static IEnumerable<LocalVariable> Locals(IOperand operand)
    {
        foreach (var local in OperandLocals.Read(operand)) yield return local;
        if (operand is RuntimeMethodInfoAnalysisContext { VirtualDispatchReceiver: { } receiver })
            foreach (var local in OperandLocals.Read(receiver)) yield return local;
    }
}
