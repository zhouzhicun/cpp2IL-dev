using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Post-SSA copy/constant cleanup. The bulk of copy and constant propagation is done earlier, in SSA,
/// by <see cref="SsaSimplifier"/>; this pass mops up the copies that <em>destroying</em> SSA leaves
/// behind - each phi is lowered to a <c>Move</c> on every incoming edge, so the phi's result becomes a
/// single local with one definition per predecessor.
///
/// Those multiple definitions mean a value is no longer single-assignment: at the join the definitions
/// merge, and which one reaches a use is path-dependent. So unlike <see cref="SsaSimplifier"/>, this
/// pass cannot blindly forward a definition - it walks the CFG and refuses to carry a multiply-defined
/// local's value across the join its other definitions merge at (where the phi used to be).
/// </summary>
public static class Simplifier
{
    public static void Simplify(MethodAnalysisContext method)
    {
        new SimplifierContext(method).Process();
    }

    private readonly ref struct SimplifierContext(MethodAnalysisContext method)
    {
        private readonly Dictionary<Block, Dictionary<Instruction, OperandList>> _sourceCache = [];
        private readonly MethodAnalysisContext _method = method;
        private readonly ISILControlFlowGraph _graph = method.ControlFlowGraph!;
        private readonly HashSet<long> _addressedSlots = StackSlotAliasing.AddressedSlotOffsets(method.ControlFlowGraph!, method.AppContext);
        private readonly HashSet<LocalVariable> _mutableValues = MutableValueStorage.Collect(method.ControlFlowGraph!);
        private readonly HashSet<Instruction> _copyBarriers = CopyProvenanceBarriers.Collect(method.ControlFlowGraph!, method.ParameterLocals);

        public void Process()
        {
            PopulateSourceCache();

            InlineLocals();

            // Repeat until no change
            while (InlineConstantsSinglePass()) ;

            // More locals can now be inlined
            InlineLocals();

            _graph.RemoveNops();
            _graph.RemoveEmptyBlocks();
        }

        private void PopulateSourceCache()
        {
            #if NET5_0_OR_GREATER
            _sourceCache.EnsureCapacity(_graph.Blocks.Count);
            #endif

            foreach (var block in _graph.Blocks)
            {
                var sourceCache = new Dictionary<Instruction, OperandList>(block.Instructions.Count);
                foreach (var instruction in block.Instructions)
                {
                    sourceCache[instruction] = instruction.Sources;
                }

                _sourceCache[block] = sourceCache;
            }
        }

        private void UpdateSourceCache(Block block, Instruction instruction)
        {
            _sourceCache[block][instruction] = instruction.Operands;
        }

        private bool InlineConstantsSinglePass()
        {
            var changed = false;
            var definitionCounts = CountDefinitions();

            var visited = new HashSet<Block>();
            var queue = new Queue<Block>(_graph.Blocks.Count);

#if NET5_0_OR_GREATER
            visited.EnsureCapacity(_graph.Blocks.Count);
#endif

            queue.Enqueue(_graph.EntryBlock);
            visited.Add(_graph.EntryBlock);

            while (queue.Count > 0)
            {
                var block = queue.Dequeue();

                for (var i = 0; i < block.Instructions.Count; i++)
                {
                    var instruction = block.Instructions[i];

                    // If it's move and it moves something to local, replace and remove it
                    if (instruction.OpCode == OpCode.Move && !_copyBarriers.Contains(instruction) && instruction.Operands[0] is LocalVariable local)
                    {
                        if (_mutableValues.Contains(local) || StackSlotAliasing.IsAddressedSlot(local, _addressedSlots)
                            || instruction.Operands[1] is LocalVariable valueLocal && (_mutableValues.Contains(valueLocal) || StackSlotAliasing.IsAddressedSlot(valueLocal, _addressedSlots)))
                            continue; // written behind our back through its address

                        if (IsLocalUsedAfterInstruction(block, i + 1, local, out var usedByMemory))
                        {
                            // This can't be inlined into memory operand
                            if (usedByMemory) continue;

                            // A local with several definitions is not in SSA form, so its value at a join
                            // depends on the path taken; don't carry this definition across that join.
                            var stopAtJoins = definitionCounts.TryGetValue(local, out var defs) && defs > 1;

                            // Replace local
                            ReplaceLocalsUntilReassignment(block, i + 1, local, instruction.Operands[1], stopAtJoins, instruction);

                            // Only drop the defining move once the local has no remaining uses; if the
                            // replacement stopped at a join, the local is still live past it so the move stays.
                            if (IsLocalUsedAfterInstruction(block, i + 1, local, out _))
                                continue;

                            // Change that move to nop
                            instruction.OpCode = OpCode.Nop;
                            instruction.SetOperands();
                            UpdateSourceCache(block, instruction);

                            changed = true;
                        }
                    }
                }

                foreach (var successor in block.Successors)
                {
                    if (visited.Add(successor))
                        queue.Enqueue(successor);
                }
            }

            return changed;
        }

        private void InlineLocals()
        {
            var definitionCounts = CountDefinitions();

            var visited = new HashSet<Block>();
            var queue = new Queue<Block>(_method.ControlFlowGraph!.Blocks.Count);

#if NET5_0_OR_GREATER
            visited.EnsureCapacity(_graph.Blocks.Count);
#endif

            queue.Enqueue(_graph.EntryBlock);
            visited.Add(_graph.EntryBlock);

            while (queue.Count > 0)
            {
                var block = queue.Dequeue();

                for (var i = 0; i < block.Instructions.Count; i++)
                {
                    var instruction = block.Instructions[i];

                    // If it's move and it moves local to local, replace and remove it
                    if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable local, LocalVariable source] } && !_copyBarriers.Contains(instruction))
                    {
                        if (_mutableValues.Contains(local) || _mutableValues.Contains(source)
                            || StackSlotAliasing.IsAddressedSlot(local, _addressedSlots) || StackSlotAliasing.IsAddressedSlot(source, _addressedSlots))
                            continue; // written behind our back through its address

                        // A local with several definitions is not in SSA form, so its value at a join
                        // depends on the path taken; don't carry this definition across that join.
                        var stopAtJoins = definitionCounts.TryGetValue(local, out var defs) && defs > 1;

                        // Replace local with source
                        ReplaceLocalsUntilReassignment(block, i + 1, local, source, stopAtJoins);

                        // If the replacement stopped at a join merging another definition, the local is
                        // still live there - keep its defining move rather than dropping the value on this path.
                        if (IsLocalUsedAfterInstruction(block, i + 1, local, out _))
                            continue;

                        if (!_method.ParameterLocals.Contains(local))
                            _method.Locals.Remove(local);

                        // Change that move to nop
                        instruction.OpCode = OpCode.Nop;
                        instruction.SetOperands();
                        UpdateSourceCache(block, instruction);
                    }
                }

                foreach (var successor in block.Successors)
                {
                    if (visited.Add(successor))
                        queue.Enqueue(successor);
                }
            }
        }

        // Counts how many instructions define each local. A local with more than one definition is not in
        // SSA form: at a control-flow join its value depends on which predecessor was taken, so none of its
        // definitions may be propagated across that join - a phi would be needed there instead.
        private Dictionary<LocalVariable, int> CountDefinitions()
        {
            var counts = new Dictionary<LocalVariable, int>();

            foreach (var instruction in _graph.Blocks.SelectMany(block => block.Instructions))
            {
                if (instruction.Destination is LocalVariable local)
                    counts[local] = counts.TryGetValue(local, out var count) ? count + 1 : 1;
            }

            return counts;
        }

        private void ReplaceLocalsUntilReassignment(Block startBlock, int startIndex, LocalVariable local,
            IOperand replacement, bool stopAtJoins, Instruction? definition = null)
        {
            // First establish availability on every path, before changing operands. A saved value
            // ceases to equal its expression when memory or any expression input changes. A join
            // reached through even one invalidated path must retain the snapshot.
            var inputs = MatchContext.ReadLocals(new Instruction(-1, OpCode.Return, replacement)).ToHashSet();
            var readsMemory = replacement is MemoryOperand or FieldReference or ArrayAccess or ArrayLength;
            var visited = new HashSet<(Block, int, bool)>();
            var remaining = new Stack<(Block Block, int Index, bool Invalid)>();
            var candidates = new Dictionary<Instruction, Block>();
            var invalidated = new HashSet<Instruction>();
            remaining.Push((startBlock, startIndex, false));
            while (remaining.Count > 0)
            {
                var state = remaining.Pop();
                if (!visited.Add(state)) continue;
                var invalid = state.Invalid;
                var reassigned = false;
                for (var i = state.Index; i < state.Block.Instructions.Count; i++)
                {
                    var instruction = state.Block.Instructions[i];
                    if (instruction.Destination is LocalVariable destination && destination == local)
                    {
                        reassigned = true;
                        break;
                    }
                    if (invalid) invalidated.Add(instruction);
                    else candidates[instruction] = state.Block;
                    // Reads of this instruction precede its writes; only subsequent uses are killed.
                    if (instruction.Destination is LocalVariable input && inputs.Contains(input)
                        || readsMemory && MayWriteMemory(instruction)) invalid = true;
                }
                if (reassigned) continue;
                foreach (var successor in state.Block.Successors)
                    if (!stopAtJoins || successor.Predecessors.Count <= 1)
                        remaining.Push((successor, 0, invalid));
            }

            foreach (var (instruction, block) in candidates)
            {
                if (invalidated.Contains(instruction) || _copyBarriers.Contains(instruction)) continue;
                for (var j = 0; j < instruction.Operands.Count; j++)
                {
                    var operand = instruction.Operands[j];
                    if (operand is LocalVariable usedLocal && usedLocal == local)
                    {
                        // A forwarded native load still has the same transfer width/domain.
                        // Synthetic HFA field moves have no native evidence of their own; dropping
                        // this evidence makes the first struct-array field indistinguishable from
                        // a full-element read. Do not overwrite a different native transfer.
                        if (replacement is MemoryOperand && definition is { MemoryAccessSize: > 0 }
                            && instruction.OpCode == OpCode.Move && j == 1)
                        {
                            if (instruction.MemoryAccessSize != 0
                                && (instruction.MemoryAccessSize != definition.MemoryAccessSize
                                    || instruction.NativeMemoryAccess != definition.NativeMemoryAccess
                                    || instruction.NativeMemoryLane != definition.NativeMemoryLane)) continue;
                            instruction.MemoryAccessSize = definition.MemoryAccessSize;
                            instruction.NativeMemoryAccess = definition.NativeMemoryAccess;
                            instruction.NativeMemoryLane = definition.NativeMemoryLane;
                        }
                        instruction.SetOperand(j, replacement);
                        UpdateSourceCache(block, instruction);
                    }
                    // Address bases must remain locals. Keep the defining move when a value
                    // expression cannot be substituted into a memory or field owner.
                    else if (operand is MemoryOperand memory && replacement is LocalVariable)
                    {
                        if (memory.Base is LocalVariable baseLocal && baseLocal == local) memory.Base = replacement;
                        if (memory.Index is LocalVariable indexLocal && indexLocal == local) memory.Index = replacement;
                        instruction.SetOperand(j, memory);
                        UpdateSourceCache(block, instruction);
                    }
                    else if (operand is FieldReference field && replacement is LocalVariable fieldReplacement && field.Local == local)
                    {
                        field.Local = fieldReplacement;
                    }
                }
            }
        }

        // Whether executing the instruction can change memory: any store (a destination that is not a local) or any call.
        private static bool MayWriteMemory(Instruction instruction)
        {
            if (instruction.IsCall || instruction.OpCode is OpCode.IndirectCall or OpCode.Newobj or OpCode.NewArr or OpCode.WriteMemory or OpCode.WriteLocal)
                return true;

            return instruction.OpCode == OpCode.Move && instruction.Operands.Count > 0 && instruction.Operands[0] is not LocalVariable;
        }

        private bool IsLocalUsedAfterInstruction(Block startBlock, int startIndex, LocalVariable local, out bool usedByMemory)
        {
            var visited = new HashSet<Block>();
            var remaining = new Stack<(Block, int)>(_graph.Blocks.Count);

#if NET5_0_OR_GREATER
            visited.EnsureCapacity(_graph.Blocks.Count);
#endif

            // Starting at the tail of a block does not visit its prefix. A back edge can read the
            // value there on the next iteration (notably a lowered phi copy at the loop latch).
            if (startIndex == 0)
                visited.Add(startBlock);
            remaining.Push((startBlock, startIndex));

            usedByMemory = false;

            while (remaining.Count > 0)
            {
                var (currentBlock, index) = remaining.Pop();

                var blockSources = _sourceCache[currentBlock];

                // Process instructions
                for (var i = index; i < currentBlock.Instructions.Count; i++)
                {
                    var instruction = currentBlock.Instructions[i];
                    var sources = blockSources[instruction];

                    // Direct usage check
                    if (sources.Contains(local))
                        return true;

                    // A field access reads the object it is on, whether the field is being read or written,
                    // so the destination has to be considered too - a store is not in Sources.
                    foreach (var operand in instruction.Operands)
                    {
                        // Taking a field/element address reads its owner too. The address may outlive the
                        // owner's source slot, so keep that captured owner unless propagation can replace it.
                        var storage = operand is AddressOf address ? address.Target : operand;
                        // A store uses its base and index before writing. Its destination is absent from
                        // Sources, but those address inputs must still keep their defining snapshots alive.
                        if (storage is MemoryOperand memory && (memory.Base == local as IOperand || memory.Index == local as IOperand))
                        {
                            usedByMemory = true;
                            return true;
                        }
                        if (storage is FieldReference field && field.Local == local)
                        {
                            usedByMemory = true;
                            return true;
                        }

                        // Likewise, an array element or length reads the array, and taking a slot's address reads it
                        // however the callee uses it - none of which are in Sources when they sit in a destination position.
                        if (storage is ArrayAccess array && (array.Array == local || array.Index == local as IOperand))
                        {
                            usedByMemory = true;
                            return true;
                        }

                        if (operand is ArrayLength length && length.Array == local)
                        {
                            usedByMemory = true;
                            return true;
                        }

                        if (operand is AddressOf { Target: LocalVariable addressed } && addressed == local)
                        {
                            usedByMemory = true;
                            return true;
                        }
                    }

                    // Used in memory operand
                    foreach (var source in sources)
                    {
                        if (source is MemoryOperand memory)
                        {
                            if (memory.Base is LocalVariable memLocal && memLocal == local)
                            {
                                usedByMemory = true;
                                return true;
                            }

                            if (memory.Index is LocalVariable memLocal2 && memLocal2 == local)
                            {
                                usedByMemory = true;
                                return true;
                            }
                        }
                    }
                }

                // Process successors
                foreach (var successor in currentBlock.Successors)
                {
                    if (visited.Add(successor))
                        remaining.Push((successor, 0));
                }
            }

            return false;
        }
    }
}
