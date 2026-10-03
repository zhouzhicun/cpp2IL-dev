using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// A tail-merged interface dispatch: several interface calls on the same object (different slots of one interface)
/// whose scans were merged by the compiler into one shared slow path and one indirect call, the slot travelling
/// through phis. The invoke data reaching the call is then a phi tree whose leaves are the per-scan vtable entries
/// (each with its own slot) and the slow-path helper (whose slot is a phi of constants). The call cannot be one
/// direct call, so it is duplicated: a slot selector is threaded through the same phi tree and the call block is
/// split into <c>if (slot == k0) I.M0(..) else if (slot == k1) I.M1(..) ...</c>, after which the shared lookup is
/// dead and the usual excision removes it.
/// </summary>
internal static class MultiSlotInterfaceDispatch
{
    private sealed class Leaf
    {
        public Instruction Definition = null!;
        public int Slot;
        public LocalVariable? Klass;
        public bool Slow;
    }

    public static List<InterfaceDispatchRecovery.Match>? TrySplit(MethodAnalysisContext method, Instruction dispatch, Block dispatchBlock,
        Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homeBlock)
    {
        if (dispatch.OpCode != OpCode.IndirectCall)
            return null;

        var targetLoad = dispatch.Operands[0] switch
        {
            MemoryOperand folded => folded,
            LocalVariable target when InterfaceDispatchRecovery.Definition(definitions, target) is { OpCode: OpCode.Move, Operands: [_, MemoryOperand loaded] } => loaded,
            _ => default(MemoryOperand?)
        };

        if (targetLoad is not { Index: null, Scale: 0, Addend: 0, Base: LocalVariable invokeData })
            return null;

        if (InterfaceDispatchRecovery.ChaseCopies(definitions, invokeData) is not { OpCode: OpCode.Phi } topPhi || !homeBlock.TryGetValue(topPhi, out var merge))
            return null;

        // the leaves of the phi tree: vtable entry sums (fast paths) and the slow-path helper call
        var leaves = new Dictionary<Instruction, Leaf>();
        var phis = new List<Instruction>();
        var passThrough = new Dictionary<Instruction, Instruction>();
        var parents = new Dictionary<Instruction, Instruction>();
        if (!Collect(topPhi, 0, definitions, leaves, phis, passThrough, parents, []))
            return null;

        var slowCalls = leaves.Values.Where(l => l.Slow).Select(l => l.Definition).Distinct().ToList();
        if (slowCalls.Count == 0 || leaves.Values.All(l => l.Slow))
            return null;

        // every lookup merged here must ask for the same interface
        TypeAnalysisContext? declaringInterface = null;
        var slots = new SortedSet<int>(leaves.Values.Where(l => !l.Slow).Select(l => l.Slot));
        foreach (var slow in slowCalls)
        {
            if (slow.Operands is not [Immediate, _, _, var interfaceOperand, var slowSlotOperand, ..]
                || InterfaceDispatchRecovery.TypeOperand(definitions, interfaceOperand) is not { } candidate
                || !InterfaceDispatchRecovery.IsInterfaceType(candidate))
                return null;
            candidate = InterfaceDispatchRecovery.Unwrap(candidate);
            if (declaringInterface != null && declaringInterface.FullName != candidate.FullName)
                return null;
            declaringInterface ??= candidate;

            if (SlowSlots(definitions, slowSlotOperand) is not { } slowSlots)
                return null;
            slots.UnionWith(slowSlots);
        }

        if (slots.Count == 1)
            return ResolveSameSlot(method, dispatch, dispatchBlock, topPhi, merge, leaves, phis, passThrough, parents, slowCalls, declaringInterface!, slots.Min, definitions, homeBlock);

        if (slowCalls.Count != 1)
            return null;
        var slowCall = slowCalls[0];
        var slotOperand = slowCall.Operands[4];

        var resolved = new Dictionary<int, MethodAnalysisContext>();
        foreach (var slot in slots)
        {
            if (InterfaceDispatchRecovery.ResolveInterfaceSlot(declaringInterface, slot) is not { } target)
            {
                Logging.Logger.VerboseNewline($"multi-slot dispatch in {method.FullName}: slot {slot} of {declaringInterface.FullName} not found", "IfaceDispatch");
                return null;
            }
            resolved[slot] = target;
        }

        var klass = leaves.Values.First(l => !l.Slow).Klass!;

        // the key each leaf carries: a fast scan's slot as a constant, the helper's own slot operand
        var leafKeys = new Dictionary<Instruction, IOperand>();
        foreach (var (definition, leaf) in leaves)
            leafKeys[definition] = leaf.Slow ? slotOperand : new Immediate(leaf.Slot);

        var targets = new SortedDictionary<int, MethodAnalysisContext>(resolved);
        if (!DispatchSplitter.Split(method, dispatch, dispatchBlock, topPhi, phis, passThrough, leafKeys, targets,
                target => new InterfaceDispatchRecovery.Match(target, topPhi, merge, slowCall, klass), definitions, homeBlock))
            return null;

        // the helper keeps only (obj, interface, slot): its stale argument registers must not keep other lookups alive
        var keep = (slowCall.OpCode == OpCode.CallVoid ? 1 : 2) + 3;
        while (slowCall.Operands.Count > keep)
            slowCall.RemoveOperandAt(slowCall.Operands.Count - 1);

        var ordered = targets.Keys.ToList();
        Logging.Logger.VerboseNewline($"multi-slot dispatch in {method.FullName}: {declaringInterface.FullName} slots [{string.Join(",", ordered)}] -> [{string.Join(", ", ordered.Select(k => resolved[k].Name))}]", "IfaceDispatch");
        return [new InterfaceDispatchRecovery.Match(resolved[ordered[0]], topPhi, merge, slowCall, klass)];
    }

    // One interface method, but several lookups (one per object, each with its own scan and slow path) merging into
    // one call: the call is that method on whichever object arrived, and each lookup is excised on its own
    private static List<InterfaceDispatchRecovery.Match>? ResolveSameSlot(MethodAnalysisContext method, Instruction dispatch, Block dispatchBlock, Instruction topPhi, Block merge,
        Dictionary<Instruction, Leaf> leaves, List<Instruction> phis, Dictionary<Instruction, Instruction> passThrough, Dictionary<Instruction, Instruction> parents,
        List<Instruction> slowCalls, TypeAnalysisContext declaringInterface, int slot, Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homeBlock)
    {
        if (InterfaceDispatchRecovery.ResolveInterfaceSlot(declaringInterface, slot) is not { } resolved)
            return null;

        var matches = new List<InterfaceDispatchRecovery.Match>();
        foreach (var slow in slowCalls)
        {
            // the lookup's own merge: the phi that joins this slow path with its scan's fast path
            if (!parents.TryGetValue(slow, out var lookupPhi) || !homeBlock.TryGetValue(lookupPhi, out var lookupMerge))
                return null;
            if (FastKlassUnder(lookupPhi, definitions, leaves, passThrough, []) is not { } lookupKlass)
                return null;
            matches.Add(new InterfaceDispatchRecovery.Match(resolved, lookupPhi, lookupMerge, slow, lookupKlass));
        }

        var anyKlass = leaves.Values.First(l => !l.Slow).Klass!;
        InterfaceDispatchRecovery.RewriteDispatch(method, dispatch, dispatchBlock, new InterfaceDispatchRecovery.Match(resolved, topPhi, merge, slowCalls[0], anyKlass), definitions);
        ReplaceInvokeDataArguments(method, dispatch, resolved, phis, definitions);

        foreach (var slow in slowCalls)
        {
            var keep = (slow.OpCode == OpCode.CallVoid ? 1 : 2) + 3;
            while (slow.Operands.Count > keep)
                slow.RemoveOperandAt(slow.Operands.Count - 1);
        }

        Logging.Logger.VerboseNewline($"merged lookups dispatch in {method.FullName}: {declaringInterface.FullName} slot {slot} -> {resolved.Name} over {slowCalls.Count} lookups", "IfaceDispatch");
        return matches;
    }

    // the klass local of a fast leaf below this phi
    private static LocalVariable? FastKlassUnder(Instruction phi, Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Leaf> leaves, Dictionary<Instruction, Instruction> passThrough, HashSet<Instruction> visited)
    {
        if (!visited.Add(phi))
            return null;
        foreach (var input in phi.Operands.Skip(1))
        {
            if (input is not LocalVariable local || InterfaceDispatchRecovery.ChaseCopies(definitions, local) is not { } definition)
                continue;
            while (passThrough.TryGetValue(definition, out var inner))
                definition = inner;
            if (leaves.TryGetValue(definition, out var leaf) && !leaf.Slow)
                return leaf.Klass;
            if (definition.OpCode == OpCode.Phi && FastKlassUnder(definition, definitions, leaves, passThrough, visited) is { } below)
                return below;
        }
        return null;
    }

    // Arguments loaded off the invoke data ([entry + 8] is the MethodInfo, [entry] the method pointer), possibly
    // merged through phis of such loads along the lookups: the resolved method's own handle, or a placeholder
    private static void ReplaceInvokeDataArguments(MethodAnalysisContext method, Instruction call, MethodAnalysisContext resolved, List<Instruction> phis, Dictionary<LocalVariable, Instruction> definitions)
    {
        var treePhis = new HashSet<Instruction>(phis);
        var assembly = resolved.DeclaringType?.DeclaringAssembly ?? method.DeclaringType?.DeclaringAssembly;
        if (assembly == null)
            return;

        for (var i = 1; i < call.Operands.Count; i++)
        {
            var kind = call.Operands[i] switch
            {
                MemoryOperand folded => LoadKind(folded, treePhis, definitions),
                LocalVariable local => LoadKindOfLocal(local, treePhis, definitions, []),
                _ => null
            };

            if (kind == 8)
                call.SetOperand(i, new RuntimeMethodInfoAnalysisContext(resolved, assembly));
            else if (kind == 0)
                call.SetOperand(i, new Immediate(0));
        }
    }

    private static long? LoadKind(MemoryOperand memory, HashSet<Instruction> treePhis, Dictionary<LocalVariable, Instruction> definitions)
    {
        if (memory is not { Index: null, Scale: 0, Base: LocalVariable entry } || memory.Addend is not (0 or 8))
            return null;
        return InterfaceDispatchRecovery.ChaseCopies(definitions, entry) is { } definition && treePhis.Contains(definition) ? memory.Addend : null;
    }

    private static long? LoadKindOfLocal(LocalVariable local, HashSet<Instruction> treePhis, Dictionary<LocalVariable, Instruction> definitions, HashSet<LocalVariable> visited)
    {
        if (!visited.Add(local) || InterfaceDispatchRecovery.ChaseCopies(definitions, local) is not { } definition)
            return null;

        switch (definition)
        {
            case { OpCode: OpCode.Move, Operands: [_, MemoryOperand loaded] }:
                return LoadKind(loaded, treePhis, definitions);
            case { OpCode: OpCode.Phi }:
            {
                long? kind = null;
                foreach (var input in definition.Operands.Skip(1))
                {
                    if (input is not LocalVariable inputLocal || LoadKindOfLocal(inputLocal, treePhis, definitions, visited) is not { } inputKind || kind != null && kind != inputKind)
                        return null;
                    kind = inputKind;
                }
                return kind;
            }
            default:
                return null;
        }
    }

    // Walks the phi tree from the invoke-data phi down to its leaves
    // Walks the phi tree from the invoke-data phi down to its leaves. <paramref name="carried"/> is a constant that
    // was added above this point (the vtable offset applied after a phi of per-scan entry sums).
    private static bool Collect(Instruction phi, long carried, Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Leaf> leaves, List<Instruction> phis,
        Dictionary<Instruction, Instruction> passThrough, Dictionary<Instruction, Instruction> parents, HashSet<Instruction> visited)
    {
        if (!visited.Add(phi))
            return false; // loop-carried: not a merge of lookups
        phis.Add(phi);

        foreach (var input in phi.Operands.Skip(1))
        {
            if (input is not LocalVariable local || InterfaceDispatchRecovery.ChaseCopies(definitions, local) is not { } definition)
                return false;

            if (leaves.ContainsKey(definition) || passThrough.ContainsKey(definition))
                continue;

            switch (definition)
            {
                case { OpCode: OpCode.Phi }:
                    if (!Collect(definition, carried, definitions, leaves, phis, passThrough, parents, visited))
                        return false;
                    break;
                case { OpCode: OpCode.Call, Operands: [Immediate, _, _, _, _, ..] }:
                    leaves[definition] = new Leaf { Definition = definition, Slow = true };
                    parents[definition] = phi;
                    break;
                case { OpCode: OpCode.Add } sum when InterfaceDispatchRecovery.ExtractVTableChain(definitions, sum, carried) is var (klass, slot):
                    leaves[definition] = new Leaf { Definition = definition, Slot = slot, Klass = klass };
                    parents[definition] = phi;
                    break;
                case { OpCode: OpCode.Add } sum when SumOverPhi(definitions, sum) is var (innerPhi, constant):
                    passThrough[definition] = innerPhi;
                    if (!Collect(innerPhi, carried + constant, definitions, leaves, phis, passThrough, parents, visited))
                        return false;
                    break;
                default:
                    return false;
            }
        }

        return true;
    }

    // phi + constant: the phi (of per-scan sums) and the constant
    private static (Instruction Phi, long Constant)? SumOverPhi(Dictionary<LocalVariable, Instruction> definitions, Instruction sum)
    {
        if (InterfaceDispatchRecovery.FlattenSum(definitions, sum, 0) is not { } terms)
            return null;

        var locals = terms.OfType<LocalVariable>().ToList();
        if (locals.Count != 1 || InterfaceDispatchRecovery.ChaseCopies(definitions, locals[0]) is not { OpCode: OpCode.Phi } phi)
            return null;

        return (phi, terms.OfType<Immediate>().Sum(t => t.Value));
    }

    // the constants the helper's slot operand can be: one, or a phi of several
    private static HashSet<int>? SlowSlots(Dictionary<LocalVariable, Instruction> definitions, IOperand operand)
    {
        if (InterfaceDispatchRecovery.ImmediateOperand(definitions, operand) is { } single)
            return single is >= 0 and <= ushort.MaxValue ? [(int)single] : null;

        if (operand is not LocalVariable local || InterfaceDispatchRecovery.ChaseCopies(definitions, local) is not { OpCode: OpCode.Phi } phi)
            return null;

        var slots = new HashSet<int>();
        foreach (var input in phi.Operands.Skip(1))
        {
            if (InterfaceDispatchRecovery.ImmediateOperand(definitions, input) is not { } value || value is < 0 or > ushort.MaxValue)
                return null;
            slots.Add((int)value);
        }

        return slots;
    }
}
