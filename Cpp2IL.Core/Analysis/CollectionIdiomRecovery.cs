using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// IL2CPP inlines the small <see cref="System.Collections.Generic.List{T}"/> members, so a call like
/// <c>list.Add(x)</c> arrives as a bump of <c>_version</c>, a capacity check against <c>_items.Length</c>, a store
/// into <c>_items[_size++]</c> and an <c>AddWithResize</c> fallback. Those internals are noise to a reader and hide
/// the collection operation, so this pass recognises the shapes and puts the call back, typed with the list's
/// real element type:
/// <list type="bullet">
/// <item><c>Add</c>: the capacity-check diamond;</item>
/// <item><c>Clear</c>: size/version reset plus the guarded <c>Array.Clear</c>;</item>
/// <item><c>get_Item</c>: the bounds check that throws ArgumentOutOfRange followed by the element load;</item>
/// <item><c>Count</c>: any remaining read of <c>_size</c>.</item>
/// </list>
/// </summary>
public static class CollectionIdiomRecovery
{
    private const string ListFullName = "System.Collections.Generic.List`1";

    public static void Run(MethodAnalysisContext method)
    {
        // This presentation pass replaces whole diamonds and invents calls for
        // inlined field reads. Until it can prove equivalent exception regions
        // for every consumed instruction, retain the native-backed operations
        // in methods with handlers. A late rewrite must not erase the evidence
        // needed to emit catch/finally or move a throwing operation across them.
        if (method.NativeUnwindIssue != null || method.NativeUnwindInfo is { } unwind
            && (unwind.ExceptionDataIssue != null || unwind.ActionDataIssue != null
                || unwind.CallSites.Any(s => s.LandingPad != 0))) return;
        var cfg = method.ControlFlowGraph!;
        var index = MetadataQueryIndex.GetOrCreate(method.AppContext);

        var changed = false;
        changed |= RecoverAdd(cfg, index);
        changed |= RecoverClear(cfg, index);
        changed |= RecoverIndexer(cfg, index);

        // the reads of _size that fed a recovered idiom are dead now; drop them before the survivors become Count calls
        if (changed)
        {
            cfg.RemoveUnreachableBlocks();
            DeadCodeEliminator.Run(cfg);
        }

        changed |= RecoverCount(cfg, index);

        if (changed)
        {
            cfg.RemoveUnreachableBlocks();
            DeadCodeEliminator.Run(cfg);
        }
    }

    #region Add

    private static bool RecoverAdd(ISILControlFlowGraph cfg, MetadataQueryIndex index)
    {
        var changed = false;
        var itemsOf = ItemsLocals(cfg);

        foreach (var guard in cfg.Blocks.ToList())
        {
            if (guard.BlockType != BlockType.TwoWay || guard.Successors.Count != 2 || guard.Instructions.Count == 0)
                continue;

            // the capacity check: _size < _items.Length (possibly negated)
            LocalVariable? list = null;
            foreach (var instruction in guard.Instructions)
            {
                if (instruction is { OpCode: OpCode.CheckLess or OpCode.CheckGreaterOrEqual or OpCode.CheckLessUnsigned or OpCode.CheckGreaterOrEqualUnsigned, Operands: [_, FieldReference { Field.Name: "_size", Local: { } sizeOwner }, ArrayLength { Array: { } lengthArray }] }
                    && IsList(sizeOwner.Type) && itemsOf.TryGetValue(lengthArray, out var lengthOwner) && SameLocal(lengthOwner, sizeOwner))
                {
                    list = sizeOwner;
                    break;
                }
            }

            if (list == null)
                continue;

            var first = guard.Successors[0];
            var second = guard.Successors[1];
            var fast = FindFastAddBlock(first, list, itemsOf) is { } item1 ? (first, item1) : FindFastAddBlock(second, list, itemsOf) is { } item2 ? (second, item2) : default;
            if (fast.Item1 == null)
            {
                Logging.Logger.VerboseNewline($"List.Add: no fast block after guard {guard.ID}: [{string.Join(" | ", first.Instructions)}] / [{string.Join(" | ", second.Instructions)}]", "ListIdiom");
                continue;
            }

            var slow = ReferenceEquals(fast.Item1, first) ? second : first;
            if (FindSlowAddCall(slow, list) is not { } slowItem)
            {
                Logging.Logger.VerboseNewline($"List.Add: no AddWithResize in slow block {slow.ID}: [{string.Join(" | ", slow.Instructions)}]", "ListIdiom");
                continue;
            }

            if (fast.Item1.Successors.Count != 1 || slow.Successors.Count != 1 || !ReferenceEquals(fast.Item1.Successors[0], slow.Successors[0]))
                continue;

            var merge = fast.Item1.Successors[0];
            if (fast.Item1.Predecessors.Count != 1 || slow.Predecessors.Count != 1)
                continue;

            if (ListMethod(index, list.Type!, "Add", 1) is not { } add)
                continue;

            // A branch-local value will disappear with its defining block. Different incoming values are
            // never interchangeable, even if AddWithResize happens to be the more easily named operand.
            if (!SameValue(fast.Item2, slowItem)
                || fast.Item2 is not (LocalVariable or Immediate)
                || fast.Item2 is LocalVariable itemLocal && new[] { fast.Item1, slow }.Any(b => b.Instructions.Any(i => i.Destination is LocalVariable d && SameLocal(d, itemLocal))))
                continue;
            var item = fast.Item2;

            // Add itself increments _version. Retaining an earlier increment would perform it twice;
            // moving one out of a predecessor with an exception edge would erase that edge's side effect.
            // Only consume the increment when it belongs to this straight-line entry to the diamond.
            var versionBlock = HasVersionIncrement(guard, list) ? guard
                : guard.Predecessors.Count == 1 && guard.Predecessors[0].Successors.Count == 1
                    && HasVersionIncrement(guard.Predecessors[0], list) ? guard.Predecessors[0] : null;
            if (versionBlock == null) continue;

            // _version++ belongs to the inlined Add; it lives in the guard or the straight-line block before it
            RemoveVersionBump(versionBlock, list);

            ReplaceDiamond(cfg, guard, [fast.Item1, slow], merge, new Instruction(-1, OpCode.CallVoid, add, list, item));
            changed = true;
        }

        return changed;
    }

    private static IOperand? FindFastAddBlock(Block block, LocalVariable list, Dictionary<LocalVariable, LocalVariable> itemsOf)
    {
        var sizeStored = false;
        IOperand? stored = null;

        foreach (var instruction in block.Instructions)
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [FieldReference { Field.Name: "_size", Local: { } owner }, _] } && SameLocal(owner, list))
                sizeStored = true;
            else if (instruction is { OpCode: OpCode.Move, Operands: [ArrayAccess { Array: { } array }, var value] } && itemsOf.TryGetValue(array, out var arrayOwner) && SameLocal(arrayOwner, list))
                stored = value;
            else if (instruction.IsCall || instruction.OpCode is OpCode.IndirectCall or OpCode.Throw)
                return null;
        }

        return sizeStored ? stored : null;
    }

    private static IOperand? FindSlowAddCall(Block block, LocalVariable list)
    {
        foreach (var instruction in block.Instructions)
        {
            if (instruction is { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [MethodAnalysisContext { Name: "AddWithResize" } callee, ..] })
            {
                var receiverIndex = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
                if (receiverIndex + 1 < instruction.Operands.Count && instruction.Operands[receiverIndex] is LocalVariable receiver && SameLocal(receiver, list))
                    return instruction.Operands[receiverIndex + 1];
            }
        }

        return null;
    }

    #endregion

    #region Clear

    private static bool RecoverClear(ISILControlFlowGraph cfg, MetadataQueryIndex index)
    {
        var changed = false;

        foreach (var guard in cfg.Blocks.ToList())
        {
            if (guard.BlockType != BlockType.TwoWay || guard.Successors.Count != 2)
                continue;

            // _size = 0 ; _version = v ; if (oldSize >= 1) Array.Clear(_items, 0, oldSize)
            LocalVariable? list = null;
            Instruction? sizeStore = null;
            Instruction? versionStore = null;
            foreach (var instruction in guard.Instructions)
            {
                if (instruction is { OpCode: OpCode.Move, Operands: [FieldReference { Field.Name: "_size", Local: { } owner }, Immediate { Value: 0 }] } && IsList(owner.Type))
                {
                    list = owner;
                    sizeStore = instruction;
                }
                else if (list != null && instruction is { OpCode: OpCode.Move, Operands: [FieldReference { Field.Name: "_version", Local: { } versionOwner }, _] } && SameLocal(versionOwner, list))
                    versionStore = instruction;
            }

            if (list == null || sizeStore == null)
                continue;

            var clearBlock = guard.Successors.FirstOrDefault(s => s.Instructions.Any(i => i is { OpCode: OpCode.CallVoid, Operands: [MethodAnalysisContext { Name: "Clear", DeclaringType.FullName: "System.Array" }, FieldReference { Field.Name: "_items", Local: { } itemsOwner }, ..] } && SameLocal(itemsOwner, list)));
            if (clearBlock == null)
                continue;

            var merge = guard.Successors.First(s => !ReferenceEquals(s, clearBlock));
            if (clearBlock.Successors.Count != 1 || !ReferenceEquals(clearBlock.Successors[0], merge) || clearBlock.Predecessors.Count != 1)
                continue;

            if (ListMethod(index, list.Type!, "Clear", 0) is not { } clear)
                continue;

            sizeStore.OpCode = OpCode.Nop;
            sizeStore.SetOperands();
            if (versionStore != null)
            {
                versionStore.OpCode = OpCode.Nop;
                versionStore.SetOperands();
            }

            ReplaceDiamond(cfg, guard, [clearBlock], merge, new Instruction(-1, OpCode.CallVoid, clear, list));
            changed = true;
        }

        return changed;
    }

    #endregion

    #region Indexer

    private static bool RecoverIndexer(ISILControlFlowGraph cfg, MetadataQueryIndex index)
    {
        var changed = false;
        var itemsOf = ItemsLocals(cfg);

        foreach (var guard in cfg.Blocks.ToList())
        {
            if (guard.BlockType != BlockType.TwoWay || guard.Successors.Count != 2 || guard.Instructions.Count == 0
                || guard.Instructions[^1] is not { OpCode: OpCode.ConditionalJump, Operands: [Block taken, _] })
                continue;

            // index compared against _size, one way out throws ArgumentOutOfRangeException
            LocalVariable? list = null;
            IOperand? indexOperand = null;
            foreach (var instruction in guard.Instructions)
            {
                if (instruction.OpCode is >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual && instruction.Operands.Count == 3)
                {
                    if (instruction.Operands[2] is FieldReference { Field.Name: "_size", Local: { } owner } && IsList(owner.Type) && instruction.Operands[1] is LocalVariable or Immediate)
                    {
                        list = owner;
                        indexOperand = instruction.Operands[1];
                    }
                    else if (instruction.Operands[1] is FieldReference { Field.Name: "_size", Local: { } owner2 } && IsList(owner2.Type) && instruction.Operands[2] is LocalVariable or Immediate)
                    {
                        list = owner2;
                        indexOperand = instruction.Operands[2];
                    }
                }
            }

            if (list == null || indexOperand == null)
                continue;

            var fallThrough = guard.Successors.FirstOrDefault(s => !ReferenceEquals(s, taken));
            if (fallThrough == null)
                continue;

            var (throwBlock, continueBlock) = ThrowsOutOfRange(taken) ? (taken, fallThrough) : ThrowsOutOfRange(fallThrough) ? (fallThrough, taken) : (null, null);
            if (throwBlock == null || continueBlock == null)
                continue;

            // the element access after the check
            var access = continueBlock.Instructions.FirstOrDefault(i => i is { OpCode: OpCode.Move, Operands: [LocalVariable, ArrayAccess { Array: { } array } element] }
                && itemsOf.TryGetValue(array, out var arrayOwner) && SameLocal(arrayOwner, list) && SameValue(element.Index, indexOperand));
            if (access == null || ListMethod(index, list.Type!, "get_Item", 1) is not { } getItem)
                continue;

            access.OpCode = OpCode.Call;
            access.SetOperands(getItem, access.Operands[0], list, indexOperand);

            // the check is implicit in the indexer
            var terminator = guard.Instructions[^1];
            terminator.OpCode = ReferenceEquals(continueBlock, taken) ? OpCode.Jump : OpCode.Nop;
            if (terminator.OpCode == OpCode.Jump)
                terminator.SetOperands(continueBlock);
            else
                terminator.SetOperands();

            guard.Successors.Remove(throwBlock);
            throwBlock.Predecessors.Remove(guard);
            guard.CalculateBlockType();
            changed = true;
        }

        return changed;
    }

    private static bool ThrowsOutOfRange(Block block)
    {
        foreach (var instruction in block.Instructions)
        {
            if (instruction is { OpCode: OpCode.Throw, Operands: [TypeAnalysisContext { Name: "ArgumentOutOfRangeException" }] })
                return true;
            if (instruction is { OpCode: OpCode.Newobj, Operands: [_, TypeAnalysisContext { Name: "ArgumentOutOfRangeException" }] })
                return true;
            if (instruction is { OpCode: OpCode.Call or OpCode.CallVoid, Operands: [MethodAnalysisContext { Name: var name }, ..] } && name.StartsWith("ThrowArgumentOutOfRange"))
                return true;
        }

        return false;
    }

    #endregion

    #region Count

    private static bool RecoverCount(ISILControlFlowGraph cfg, MetadataQueryIndex index)
    {
        var changed = false;

        foreach (var block in cfg.Blocks)
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var instruction = block.Instructions[i];
                var firstSource = instruction.OpCode == OpCode.Move ? 1 : 0;
                if (instruction.OpCode == OpCode.Phi)
                    continue;

                for (var j = firstSource; j < instruction.Operands.Count; j++)
                {
                    if (instruction.Operands[j] is not FieldReference { Field.Name: "_size", Local: { } list } || !IsList(list.Type))
                        continue;

                    if (instruction.IsCall && j == 0)
                        continue;

                    if (ListMethod(index, list.Type!, "get_Count", 0) is not { } getCount)
                        continue;

                    var count = new LocalVariable("count", new Register(null, "COUNT"));
                    count.Type = getCount.ReturnType;
                    block.Instructions.Insert(i, new Instruction(-1, OpCode.Call, getCount, count, list) { Address = instruction.Address });
                    i++;
                    instruction.SetOperand(j, count);
                    changed = true;
                }
            }
        }

        return changed;
    }

    #endregion

    #region Helpers

    private static void ReplaceDiamond(ISILControlFlowGraph cfg, Block guard, List<Block> removed, Block merge, Instruction replacement)
    {
        var terminator = guard.Instructions[^1];
        guard.Instructions.Insert(guard.Instructions.Count - 1, replacement);
        terminator.OpCode = OpCode.Jump;
        terminator.SetOperands(merge);

        foreach (var block in removed)
        {
            guard.Successors.Remove(block);
            foreach (var successor in block.Successors)
                successor.Predecessors.Remove(block);
            foreach (var predecessor in block.Predecessors)
                predecessor.Successors.Remove(block);
            block.Successors.Clear();
            block.Predecessors.Clear();
            cfg.Blocks.Remove(block);
        }

        if (!guard.Successors.Contains(merge))
            guard.Successors.Add(merge);
        if (!merge.Predecessors.Contains(guard))
            merge.Predecessors.Add(guard);

        guard.CalculateBlockType();
    }

    private static void RemoveVersionBump(Block block, LocalVariable list)
    {
        foreach (var instruction in block.Instructions)
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [FieldReference { Field.Name: "_version", Local: { } owner }, _] } && SameLocal(owner, list))
            {
                instruction.OpCode = OpCode.Nop;
                instruction.SetOperands();
            }
        }
    }

    private static bool HasVersionIncrement(Block block, LocalVariable list)
    {
        var stores = block.Instructions.Where(i => i is { OpCode: OpCode.Move, Operands: [FieldReference { Field.Name: "_version", Local: { } owner }, _] } && SameLocal(owner, list)).ToArray();
        if (stores.Length != 1) return false;
        var store = stores[0];var before = block.Instructions.IndexOf(store);
        IOperand value = store.Operands[1];
        var seen = new HashSet<LocalVariable>();
        while (value is LocalVariable local && seen.Add(local))
        {
            if (before <= 0) return false;
            var at = block.Instructions.FindLastIndex(before - 1, i => i.Destination is LocalVariable defined && SameLocal(defined, local));
            if (at < 0) return false;
            var definition = block.Instructions[at];before = at;
            if (definition is { OpCode: OpCode.Move, Operands: [_, var copied] }) { value = copied;continue; }
            if (definition is not { OpCode: OpCode.Add, Operands: [_, FieldReference { Field.Name: "_version", Local: { } owner }, Immediate { Value: 1 }] }
                || !SameLocal(owner, list)) return false;
            return !block.Instructions.Skip(at + 1).Take(block.Instructions.IndexOf(store) - at - 1)
                .Any(i => i.IsCall || i.OpCode == OpCode.IndirectCall || i.Operands.FirstOrDefault() is FieldReference or MemoryOperand or ArrayAccess);
        }
        return false;
    }

    /// <summary>Locals holding a list's <c>_items</c> array, mapped to the list.</summary>
    private static Dictionary<LocalVariable, LocalVariable> ItemsLocals(ISILControlFlowGraph cfg)
    {
        var result = new Dictionary<LocalVariable, LocalVariable>();
        foreach (var instruction in cfg.Instructions)
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable items, FieldReference { Field.Name: "_items", Local: { } list }] } && IsList(list.Type))
                result[items] = list;
        }

        return result;
    }

    private static bool IsList(TypeAnalysisContext? type) => type is GenericInstanceTypeAnalysisContext { GenericType.FullName: ListFullName };

    private static MethodAnalysisContext? ListMethod(MetadataQueryIndex index, TypeAnalysisContext listType, string name, int parameterCount)
    {
        if (listType is not GenericInstanceTypeAnalysisContext { GenericType: { } definition, GenericArguments: { } arguments })
            return null;

        var baseMethod = definition.Methods.FirstOrDefault(m => m.Name == name && m.Parameters.Count == parameterCount);
        return baseMethod == null ? null : index.GetInstantiation(baseMethod, arguments, []);
    }

    // After SSA removal the same variable can be several LocalVariable objects (one per coalesced version), so
    // identity is by register and name rather than by reference
    private static bool SameLocal(LocalVariable a, LocalVariable b) =>
        ReferenceEquals(a, b) || a.Name == b.Name && a.Register.Number == b.Register.Number && a.Register.Name == b.Register.Name;

    private static bool SameValue(IOperand a, IOperand b) =>
        ReferenceEquals(a, b) || a is Immediate x && b is Immediate y && x.Value == y.Value || a is LocalVariable la && b is LocalVariable lb && SameLocal(la, lb);

    #endregion
}
