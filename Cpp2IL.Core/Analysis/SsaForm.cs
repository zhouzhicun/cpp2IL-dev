using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Converts the control flow graph into and out of minimal SSA form, following the standard
/// Cytron et al. algorithm: phi functions are inserted at the iterated dominance frontiers of
/// each variable's definition sites, and the registers are then renamed (versioned) via a
/// pre-order walk of the dominator tree.
///
/// Variables are <see cref="Register"/>s, identified by <see cref="Register.Number"/>. Version
/// -1 represents the value on entry to the method (parameters / live-in values); real
/// definitions are numbered from 1 upwards.
/// </summary>
public class SsaForm
{
    // Per-register version stack (top = current version in the current dominator-tree path).
    private readonly Dictionary<int, Stack<Register>> _stacks = new();
    // Per-register last-assigned version number.
    private readonly Dictionary<int, int> _counter = new();
    // An unversioned representative register per number, used to build phi nodes and the entry value.
    private readonly Dictionary<int, Register> _repr = new();
    // A whole frame value also defines the scalar slots occupying its bytes. These definitions have no
    // independent scalar expression: StructSlotFieldTyping later reads them through the aggregate owner.
    private readonly Dictionary<Instruction, List<Register>> _aggregateDefinitions = new();
    // Addressable memory cells retain identity across stores. Their value is not an SSA register.
    private HashSet<int> _addressableFrameCells = [];

    public static void Build(MethodAnalysisContext method)
        => Build(method.ControlFlowGraph!, method.DominatorInfo!, method.GetExtraData<HashSet<Instruction>>(FramePointerDereference.NonClobberingTakesKey),
            FrameAddressableStorage.Find(method));

    public static void Build(ISILControlFlowGraph graph, DominatorInfo dominatorInfo, HashSet<Instruction>? nonClobberingAddressTakes = null,
        HashSet<int>? addressableFrameCells = null)
    {
        var ssa = new SsaForm();
        ssa._addressableFrameCells = addressableFrameCells ?? [];
        ssa.FindClobberingAddressTakes(graph, nonClobberingAddressTakes);
        ssa.CollectRegisters(graph);
        ssa.FindAggregateDefinitions(graph);

        graph.BuildUseDefLists(ssa._clobbering);
        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions)
            if (ssa._aggregateDefinitions.TryGetValue(instruction, out var definitions))
                foreach (var register in definitions)
                    if (!block.Def.Contains(register)) block.Def.Add(register);
        ssa.InsertPhiFunctions(graph, dominatorInfo);
        ssa.Rename(graph.EntryBlock, dominatorInfo);
    }

    // The address-takes whose slot is read again afterwards, and so have to be treated as definitions.
    private readonly HashSet<Instruction> _clobbering = [];

    private void FindAggregateDefinitions(ISILControlFlowGraph graph)
    {
        var widths = new Dictionary<int, long>();
        foreach (var instruction in graph.Instructions)
        {
            if (FrameAggregateCopyRecovery.DestinationOf(instruction) is { } region)
                widths[region.Number] = System.Math.Max(widths.GetValueOrDefault(region.Number, 1), instruction.AggregateStoreSize);
            if (instruction.OpCode != OpCode.Move) continue;
            var width = System.Math.Max(instruction.MemoryAccessSize, instruction.AggregateStoreSize);
            if (width <= 0) continue;
            foreach (var register in instruction.Operands.OfType<Register>())
                if (FrameSlots.OffsetOf(register) != null)
                    widths[register.Number] = System.Math.Max(widths.GetValueOrDefault(register.Number, 1), width);
        }
        var slots = _repr.Values.Select(r => (Register: r, Offset: FrameSlots.OffsetOf(r)))
            .Where(s => s.Offset != null).ToList();
        foreach (var instruction in graph.Instructions)
        {
            if (FrameAggregateCopyRecovery.DestinationOf(instruction) is not { } destination
                || FrameSlots.OffsetOf(destination) is not { } start) continue;
            var covered = slots.Where(s => s.Register.Number != destination.Number
                    && (s.Offset!.Value >= start
                        ? unchecked((ulong)s.Offset.Value - (ulong)start) < (ulong)instruction.AggregateStoreSize
                        : unchecked((ulong)start - (ulong)s.Offset.Value) < (ulong)widths.GetValueOrDefault(s.Register.Number, 1)))
                .Select(s => s.Register).ToList();
            if (covered.Count != 0) _aggregateDefinitions[instruction] = covered;
        }
    }

    private void FindClobberingAddressTakes(ISILControlFlowGraph graph, HashSet<Instruction>? nonClobbering)
    {
        // A register whose own storage has escaped may be read through an older alias, without a
        // later explicit register operand. Such cells require the existing conservative handling.
        var addressTaken = graph.Instructions.SelectMany(i => i.Operands)
            .OfType<AddressOf>().Where(a => a.Target is Register)
            .Select(a => ((Register)a.Target).Number).ToHashSet();
        foreach (var block in graph.Blocks)
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var instruction = block.Instructions[i];
                if (nonClobbering != null && nonClobbering.Contains(instruction))
                    continue; // the address stays inside the frame (FramePointerDereference resolved its uses)

                // Whole-value copy recovery can leave the original address setup behind. Taking an
                // address cannot modify its value when that pointer is never consumed before being
                // overwritten on any path. Keep the instruction, but do not invent an undefined
                // version of the frame value just because another lifetime of this slot escaped.
                if (instruction.OpCode == OpCode.Move && instruction.Operands.Count == 2
                    && instruction.Operands[0] is Register pointer
                    && instruction.Operands[1] is AddressOf { Target: Register slot }
                    && pointer.Number != slot.Number && FrameSlots.OffsetOf(slot) != null
                    && FrameSlots.OffsetOf(pointer) == null && !addressTaken.Contains(pointer.Number)
                    && !IsReadAfter(block, i, pointer, includeAddressReads: true))
                    continue;

                foreach (var operand in instruction.Operands)
                {
                    if (operand is AddressOf { Target: Register addressed }
                        && (FrameAggregateCopyRecovery.DestinationOf(instruction) is { } region && region.Number == addressed.Number
                            || IsReadAfter(block, i, addressed)))
                        _clobbering.Add(instruction);
                }
            }
        }
    }

    private static bool IsReadAfter(Block block, int index, Register register, bool includeAddressReads = false)
    {
        if (ScanForRead(block, index + 1, register, out var continuePastBlock, includeAddressReads))
            return true;

        if (!continuePastBlock)
            return false;

        var visited = new HashSet<Block>();
        var queue = new Queue<Block>(block.Successors);

        while (queue.Count > 0)
        {
            var reachable = queue.Dequeue();

            if (!visited.Add(reachable))
                continue;

            if (ScanForRead(reachable, 0, register, out var keepGoing, includeAddressReads))
                return true;

            if (!keepGoing)
                continue;

            foreach (var successor in reachable.Successors)
                queue.Enqueue(successor);
        }

        return false;
    }

    // Scans a block from an index. Reports whether the register is read, and whether the paths beyond
    // this block are still worth following (they aren't once something has reassigned it).
    private static bool ScanForRead(Block block, int from, Register register, out bool continuePastBlock, bool includeAddressReads)
    {
        continuePastBlock = true;

        for (var i = from; i < block.Instructions.Count; i++)
        {
            var instruction = block.Instructions[i];

            // Unsupported native operations retain a textual operand, not a complete use set.
            // They (and unresolved control transfers) cannot prove a pointer dead.
            if (includeAddressReads && instruction.OpCode is OpCode.NotImplemented or OpCode.Invalid
                    or OpCode.Interrupt or OpCode.NativeTrap or OpCode.IndirectJump)
                return true;

            if (Reads(instruction, register, includeAddressReads))
                return true;

            if (instruction.Destination is Register defined && defined.Number == register.Number)
            {
                continuePastBlock = false;
                return false;
            }
        }

        return false;
    }

    // A plain read of the register's value. The address-takes themselves don't count.
    private static bool Reads(Instruction instruction, Register register, bool includeAddressReads)
    {
        var destinationIndex = instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            if (i == destinationIndex && instruction.Destination is Register)
                continue;

            if (ReadsOperand(instruction.Operands[i], register.Number, includeAddressReads))
                return true;
        }

        return false;
    }

    private static bool ReadsOperand(IOperand operand, int number, bool includeAddressReads) => operand switch
    {
        Register other => other.Number == number,
        MemoryOperand memory => memory.Base != null && ReadsOperand(memory.Base, number, includeAddressReads)
            || memory.Index != null && ReadsOperand(memory.Index, number, includeAddressReads),
        AddressOf address when includeAddressReads => ReadsOperand(address.Target, number, true),
        _ => false
    };

    private void CollectRegisters(ISILControlFlowGraph graph)
    {
        foreach (var instruction in graph.Instructions)
            foreach (var register in EnumerateRegisters(instruction))
                if (!_repr.ContainsKey(register.Number))
                    _repr[register.Number] = register.Copy();
    }

    private static IEnumerable<Register> EnumerateRegisters(Instruction instruction)
    {
        if (instruction.ImplicitDefinition is { } clobbered)
            yield return clobbered;

        foreach (var operand in instruction.Operands)
        {
            if (operand is Register register)
                yield return register;
            else if (operand is AddressOf { Target: Register addressed })
                yield return addressed;
            else if (operand is MemoryOperand memory)
            {
                if (memory.Base is Register baseRegister)
                    yield return baseRegister;
                if (memory.Index is Register indexRegister)
                    yield return indexRegister;
            }
        }
    }

    private void InsertPhiFunctions(ISILControlFlowGraph graph, DominatorInfo dominance)
    {
        var defSites = GetDefinitionSites(graph);
        var liveIn = ComputeRegisterLiveIn(graph);

        foreach (var entry in defSites)
        {
            var regNumber = entry.Key;
            if (_addressableFrameCells.Contains(regNumber)) continue;
            var sites = entry.Value;

            var workList = new Queue<Block>(sites);
            var onWorkList = new HashSet<Block>(sites);
            var hasPhi = new HashSet<Block>();

            while (workList.Count > 0)
            {
                var block = workList.Dequeue();

                if (!dominance.DominanceFrontier.TryGetValue(block, out var frontier))
                    continue;

                foreach (var frontierBlock in frontier)
                {
                    // A definition confined to one block must not become a type
                    // candidate at a merge where its incoming value is never read.
                    if (!liveIn[frontierBlock].Contains(regNumber)) continue;
                    // Only one phi per (block, register).
                    if (!hasPhi.Add(frontierBlock))
                        continue;

                    InsertPhiSkeleton(frontierBlock, regNumber);

                    // Inserting a phi is itself a definition, so propagate to its frontier too.
                    if (onWorkList.Add(frontierBlock))
                        workList.Enqueue(frontierBlock);
                }
            }
        }
    }

    private Dictionary<Block, HashSet<int>> ComputeRegisterLiveIn(ISILControlFlowGraph graph)
    {
        var liveIn = graph.Blocks.ToDictionary(b => b, _ => new HashSet<int>());
        var definitions = graph.Blocks.ToDictionary(b => b, _ => new HashSet<int>());
        var work = new Queue<(Block Block, int Register)>();
        foreach (var block in graph.Blocks)
        foreach (var instruction in block.Instructions)
        {
            // Read before kill is essential for x = x + 1 and addresses nested
            // in memory operands. Block.Use includes later reads after a local
            // definition, so it is not an upward-exposed liveness set.
            foreach (var register in EnumerateRegisters(instruction))
                if (!definitions[block].Contains(register.Number) && Reads(instruction, register, true)
                    && liveIn[block].Add(register.Number)) work.Enqueue((block, register.Number));
            if (instruction.Destination is Register destination) definitions[block].Add(destination.Number);
            if (instruction.ImplicitDefinition is Register implicitDefinition) definitions[block].Add(implicitDefinition.Number);
            if (_aggregateDefinitions.TryGetValue(instruction, out var aggregate))
                foreach (var register in aggregate) definitions[block].Add(register.Number);
            if (_clobbering.Contains(instruction))
                foreach (var operand in instruction.Operands)
                    if (operand is AddressOf { Target: Register addressed }) definitions[block].Add(addressed.Number);
        }
        // Every (block, register) enters once. This is a finite graph solve,
        // independent of the managed type/field inference iteration budget.
        while (work.TryDequeue(out var current))
            foreach (var predecessor in current.Block.Predecessors)
                if (!definitions[predecessor].Contains(current.Register) && liveIn[predecessor].Add(current.Register))
                    work.Enqueue((predecessor, current.Register));
        return liveIn;
    }

    private static Dictionary<int, HashSet<Block>> GetDefinitionSites(ISILControlFlowGraph graph)
    {
        var defSites = new Dictionary<int, HashSet<Block>>();

        foreach (var block in graph.Blocks)
        {
            foreach (var operand in block.Def)
            {
                if (operand is not Register register)
                    continue;

                if (!defSites.TryGetValue(register.Number, out var sites))
                    defSites[register.Number] = sites = [];

                sites.Add(block);
            }
        }

        return defSites;
    }

    /// <summary>
    /// Inserts an unresolved phi node at the top of <paramref name="block"/> with one source slot
    /// per predecessor (positionally aligned to <see cref="Block.Predecessors"/>). The destination
    /// and source placeholders are versioned later during renaming.
    /// </summary>
    private void InsertPhiSkeleton(Block block, int regNumber)
    {
        var register = _repr[regNumber];

        var operands = new List<IOperand>(1 + block.Predecessors.Count) { register }; // destination first
        for (var i = 0; i < block.Predecessors.Count; i++)
            operands.Add(register); // one source per predecessor, filled in during renaming

        block.Instructions.Insert(0, new Instruction(-1, OpCode.Phi, operands));
    }

    private void Rename(Block initialBlock, DominatorInfo dominance)
    {
        var remaining = new Stack<(Stack<Block>, List<int>)>();
        remaining.Push((new Stack<Block>([initialBlock]), []));

        while (remaining.Count > 0)
        {
            var (blocks, parentDefinedRegisters) = remaining.Pop();
            if (blocks.Count == 0)
            {
                // Leaving the block: pop the versions it defined.
                foreach (var regNumber in parentDefinedRegisters)
                    _stacks[regNumber].Pop();

                continue;
            }

            var block = blocks.Pop();
            remaining.Push((blocks, parentDefinedRegisters));

            // Register numbers newly defined in this block, so we can pop their versions on the way out.
            var definedHere = new List<int>();

            foreach (var instruction in block.Instructions)
            {
                // A phi's operands belong to the incoming edges, so they are filled by predecessors;
                // only its destination is renamed here.
                if (instruction.OpCode != OpCode.Phi)
                    RewriteUses(instruction);

                if (instruction.Destination is Register definition)
                    instruction.Destination = NewName(definition, definedHere);

                if (_aggregateDefinitions.TryGetValue(instruction, out var covered))
                {
                    instruction.AggregateFrameDefinitions = [];
                    foreach (var slot in covered)
                        instruction.AggregateFrameDefinitions.Add(NewName(slot, definedHere));
                }

                // Nothing to write the new version back into, but taking it off the stack is the point: reads
                // after this one can't reach back past the call
                if (instruction.ImplicitDefinition is { } clobbered)
                    instruction.ImplicitDefinition = NewName(clobbered, definedHere);

                for (var i = 0; i < instruction.Operands.Count; i++)
                {
                    // Taking a slot's address lets the callee assign it, so the slot stops holding anything that reached this point, UNLESS
                    // nothing reads it afterwards, in which case any write is unobservable and the callee is only reading the value it has now
                    if (instruction.Operands[i] is AddressOf { Target: Register addressed })
                        instruction.SetOperand(i, new AddressOf(_clobbering.Contains(instruction)
                            ? NewName(addressed, definedHere)
                            : CurrentVersion(addressed.Number)));
                }
            }

            // Resolve the phi operands of successors that correspond to this block's outgoing edge.
            foreach (var successor in block.Successors)
            {
                var predIndex = successor.Predecessors.IndexOf(block);
                if (predIndex < 0)
                    continue;

                foreach (var phi in successor.Instructions)
                {
                    if (phi.OpCode != OpCode.Phi)
                        continue;

                    var regNumber = ((Register)phi.Operands[0]).Number;
                    phi.SetOperand(1 + predIndex, CurrentVersion(regNumber));
                }
            }

            // Recurse over the dominator tree.
            dominance.DominanceTree.TryGetValue(block, out var children);
            remaining.Push((new Stack<Block>(children ?? []), definedHere));
        }
    }

    private void RewriteUses(Instruction instruction)
    {
        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            var operand = instruction.Operands[i];

            if (operand is Register register)
            {
                instruction.SetOperand(i, CurrentVersion(register.Number));
            }
            else if (operand is MemoryOperand memory)
            {
                if (memory.Base is Register baseRegister)
                    memory.Base = CurrentVersion(baseRegister.Number);
                if (memory.Index is Register indexRegister)
                    memory.Index = CurrentVersion(indexRegister.Number);

                instruction.SetOperand(i, memory); // MemoryOperand is a struct, write the copy back
            }
        }
    }

    /// <summary>
    /// The version of <paramref name="regNumber"/> currently in scope, or the entry value
    /// (version -1) if it has not been defined on the current path.
    /// </summary>
    private Register CurrentVersion(int regNumber)
    {
        if (_stacks.TryGetValue(regNumber, out var stack) && stack.Count > 0)
            return stack.Peek();

        return _repr.TryGetValue(regNumber, out var register) ? register : new Register(regNumber, null);
    }

    private Register NewName(Register register, List<int> definedHere)
    {
        var regNumber = register.Number;
        if (_addressableFrameCells.Contains(regNumber)) return _repr[regNumber];

        var version = _counter.TryGetValue(regNumber, out var current) ? current + 1 : 1;
        _counter[regNumber] = version;

        var versioned = register.Copy(version);

        if (!_stacks.TryGetValue(regNumber, out var stack))
            _stacks[regNumber] = stack = new Stack<Register>();

        stack.Push(versioned);
        definedHere.Add(regNumber);

        return versioned;
    }

    /// <summary>Lower path-selected values through a validated edge-copy plan.</summary>
    public static void Remove(MethodAnalysisContext method) => PhiLowering.Run(method);
}
