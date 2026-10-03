using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Merge the copies left behind by SSA destruction.
public static class CopyCoalescer
{
    public static void Run(MethodAnalysisContext method) => Run(method.ControlFlowGraph!, method.ParameterLocals);

    public static void Run(ISILControlFlowGraph cfg) => Run(cfg, []);

    /// <param name="pinned">Locals that must survive coalescing under their own identity (parameters and
    /// <c>this</c>): they are defined by the caller, so a group containing one is always represented by it,
    /// and two pinned locals are never merged.</param>
    public static void Run(ISILControlFlowGraph cfg, ICollection<LocalVariable> pinned)
    {
        var copyBarriers = CopyProvenanceBarriers.Collect(cfg, pinned);
        var storage = LocalStorageAccess.Collect(cfg);
        var copies = FindSameSlotCopies(cfg, copyBarriers);
        copies.RemoveAll(copy => storage.Contains(copy.Destination) || storage.Contains(copy.Source));
        var escapedSlots = FindEscapedSlotGroups(cfg);

        if (copies.Count == 0 && escapedSlots.Count == 0)
            return;

        var candidates = new HashSet<LocalVariable>();
        foreach (var (destination, source, _) in copies)
        {
            candidates.Add(destination);
            candidates.Add(source);
        }
        foreach (var group in escapedSlots)
            candidates.UnionWith(group);

        var interference = BuildInterference(cfg, candidates);
        // Pin both ends: skipping the barrier edge alone would still allow an indirect merge through
        // another copy or an escaped-slot group to erase the origin/width distinction.
        var preserved = new HashSet<LocalVariable>(pinned);
        foreach (var barrier in copyBarriers)
            preserved.UnionWith(barrier.Operands.OfType<LocalVariable>());
        var groups = new DisjointSet(candidates, preserved);

        // Native frame slots are reused for unrelated values. An untyped byte
        // store does not become a Single merely because an earlier four-byte
        // version at the same SP offset escaped. Retain all member evidence so
        // an intermediate untyped copy cannot circumvent this check.
        var frameWidths = new Dictionary<LocalVariable, HashSet<long>>();
        foreach (var instruction in cfg.Instructions)
            if (instruction.Destination is LocalVariable frame && FrameSlots.OffsetOf(frame) != null
                && System.Math.Max(instruction.MemoryAccessSize, instruction.AggregateStoreSize) is > 0 and var width)
            {
                if (!frameWidths.TryGetValue(frame, out var widths)) frameWidths[frame] = widths = [];
                widths.Add(width);
            }
        bool FrameWidthConflict(LocalVariable a, LocalVariable b)
        {
            foreach (var typed in new[] { a, b })
            {
                if (typed.Type is not { } type || !ScalarMemoryRecovery.IsScalar(type)
                    || TypeSizes.SizeAndAlignment(type, type.AppContext.Binary.PointerSizeBytes) is not { Size: > 0 } extent) continue;
                if (groups.Members(a).Concat(groups.Members(b))
                    .Any(member => frameWidths.TryGetValue(member, out var widths) && widths.Any(width => width != extent.Size))) return true;
            }
            return false;
        }

        // a local something dereferences holds a pointer; merging it with a struct-typed local (a phi input from a
        // path that parked an unrelated value in the register) would type the pointer as that struct
        var dereferenced = new HashSet<LocalVariable>();
        foreach (var instruction in cfg.Instructions)
            foreach (var operand in instruction.Operands)
                switch (operand)
                {
                    case MemoryOperand { Base: LocalVariable memoryBase }: dereferenced.Add(memoryBase); break;
                    case FieldReference { Local: { } fieldLocal }: dereferenced.Add(fieldLocal); break;
                }
        bool KindConflict(LocalVariable x, LocalVariable y) =>
            dereferenced.Contains(x) && y.Type is { IsValueType: true } yType && yType is not (RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext)
            || dereferenced.Contains(y) && x.Type is { IsValueType: true } xType && xType is not (RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext);

        foreach (var group in escapedSlots)
        {
            for (var i = 1; i < group.Count; i++)
            {
                var a = groups.Find(group[0]);
                var b = groups.Find(group[i]);

                if (a == b || storage.Contains(a) || storage.Contains(b) || (a.Type != null && b.Type != null && !ReferenceEquals(a.Type, b.Type))
                    || groups.BothPinned(a, b) || FrameWidthConflict(a, b))
                {
                    if (a != b) Logging.Logger.VerboseNewline($"escaped slot versions not merged: {a} ({a.Type?.FullName ?? "?"}) | {b} ({b.Type?.FullName ?? "?"}) pinned={groups.BothPinned(a, b)}", "Coalesce");
                    continue;
                }

                Logging.Logger.VerboseNewline($"escaped slot versions merged: {a} ({a.Type?.FullName ?? "?"}) + {b} ({b.Type?.FullName ?? "?"})", "Coalesce");
                groups.Union(a, b);
            }
        }

        foreach (var (destination, source, _) in copies)
        {
            var a = groups.Find(destination);
            var b = groups.Find(source);

            // different types would need a cast at every use, so do this only when the types agree, or one side is null
            if (a.Type != null && b.Type != null && !ReferenceEquals(a.Type, b.Type))
                continue;

            if (a == b || groups.BothPinned(a, b) || Interferes(interference, groups, a, b) || KindConflict(destination, source) || KindConflict(a, b)
                || FrameWidthConflict(a, b))
                continue;

            groups.Union(a, b);
        }

        Rewrite(cfg, groups, copyBarriers);
    }

    private static List<(LocalVariable Destination, LocalVariable Source, Instruction Instruction)> FindSameSlotCopies(ISILControlFlowGraph cfg, HashSet<Instruction> copyBarriers)
    {
        var copies = new List<(LocalVariable, LocalVariable, Instruction)>();

        foreach (var instruction in cfg.Instructions)
        {
            if (instruction.OpCode == OpCode.Move
                && !copyBarriers.Contains(instruction)
                && instruction.Operands[0] is LocalVariable destination
                && instruction.Operands[1] is LocalVariable source
                && !ReferenceEquals(destination, source)
                && destination.Register.Number == source.Register.Number)
                copies.Add((destination, source, instruction));
        }

        return copies;
    }

    private static List<List<LocalVariable>> FindEscapedSlotGroups(ISILControlFlowGraph cfg)
    {
        var escapedSlotNumbers = new HashSet<int>();
        foreach (var instruction in cfg.Instructions)
            foreach (var operand in instruction.Operands)
                if (operand is AddressOf { Target: LocalVariable addressed })
                    escapedSlotNumbers.Add(addressed.Register.Number);

        // a slot version that is read but never defined is the "callee may have assigned it" version SSA made at an
        // address-take; when that address-take has since been resolved away (an inlined callee's accesses through
        // it became direct slot accesses, leaving the take dead), the slot still has to rejoin its real versions
        var definedLocals = new HashSet<LocalVariable>();
        foreach (var instruction in cfg.Instructions)
            if (Defined(instruction) is { } definedHere)
                definedLocals.Add(definedHere);
        foreach (var instruction in cfg.Instructions)
            foreach (var used in Used(instruction))
                if (!definedLocals.Contains(used) && (used.Register.Name ?? "").StartsWith("stack_", System.StringComparison.Ordinal))
                    escapedSlotNumbers.Add(used.Register.Number);

        if (escapedSlotNumbers.Count == 0)
            return [];

        var bySlot = new Dictionary<int, List<LocalVariable>>();
        var seen = new HashSet<LocalVariable>();

        foreach (var instruction in cfg.Instructions)
        {
            var locals = Used(instruction);
            if (Defined(instruction) is { } defined)
                locals = locals.Append(defined);

            foreach (var local in locals)
                if (escapedSlotNumbers.Contains(local.Register.Number) && seen.Add(local))
                {
                    if (!bySlot.TryGetValue(local.Register.Number, out var versions))
                        bySlot[local.Register.Number] = versions = [];
                    versions.Add(local);
                }
        }

        return bySlot.Values.Where(versions => versions.Count > 1).ToList();
    }

    private static bool Interferes(Dictionary<LocalVariable, HashSet<LocalVariable>> interference, DisjointSet groups, LocalVariable a, LocalVariable b)
    {
        foreach (var member in groups.Members(a))
        {
            if (!interference.TryGetValue(member, out var edges))
                continue;

            foreach (var edge in edges)
                if (groups.Find(edge) == b)
                    return true;
        }

        return false;
    }

    
    // interference edges between the candidates.
    // whatever is alive where a local is assigned has to keep its own storage, because both values are wanted at once.
    // except: the source of a copy is exempt against its own destination, so after <c>a = b</c> the two agree, because that is, after all, the whole point.
    private static Dictionary<LocalVariable, HashSet<LocalVariable>> BuildInterference(ISILControlFlowGraph cfg, HashSet<LocalVariable> candidates)
    {
        var liveOut = ComputeBlockLiveOut(cfg);
        var interference = new Dictionary<LocalVariable, HashSet<LocalVariable>>();

        void Connect(LocalVariable a, LocalVariable b)
        {
            if (ReferenceEquals(a, b))
                return;

            if (!interference.TryGetValue(a, out var edges))
                interference[a] = edges = [];
            edges.Add(b);

            if (!interference.TryGetValue(b, out var otherEdges))
                interference[b] = otherEdges = [];
            otherEdges.Add(a);
        }

        foreach (var block in cfg.Blocks)
        {
            var live = new HashSet<LocalVariable>(liveOut[block]);

            for (var i = block.Instructions.Count - 1; i >= 0; i--)
            {
                var instruction = block.Instructions[i];
                var defined = Defined(instruction);

                if (defined != null && candidates.Contains(defined))
                {
                    var copySource = instruction.OpCode == OpCode.Move ? instruction.Operands[1] as LocalVariable : null;

                    foreach (var other in live)
                        if (candidates.Contains(other) && !ReferenceEquals(other, copySource))
                            Connect(defined, other);
                }

                if (defined != null)
                    live.Remove(defined);

                foreach (var used in Used(instruction))
                    live.Add(used);
            }
        }

        return interference;
    }

    internal static Dictionary<Block, HashSet<LocalVariable>> ComputeBlockLiveOut(ISILControlFlowGraph cfg)
    {
        var liveIn = new Dictionary<Block, HashSet<LocalVariable>>();
        var liveOut = new Dictionary<Block, HashSet<LocalVariable>>();

        foreach (var block in cfg.Blocks)
        {
            liveIn[block] = [];
            liveOut[block] = [];
        }

        var remaining = new Stack<Block>(cfg.Blocks);

        while (remaining.Count > 0)
        {
            var block = remaining.Pop();

            var outSet = new HashSet<LocalVariable>();
            foreach (var successor in block.Successors)
                outSet.UnionWith(liveIn[successor]);

            var inSet = new HashSet<LocalVariable>(outSet);
            for (var i = block.Instructions.Count - 1; i >= 0; i--)
            {
                var instruction = block.Instructions[i];

                if (Defined(instruction) is { } defined)
                    inSet.Remove(defined);

                foreach (var used in Used(instruction))
                    inSet.Add(used);
            }

            if (!outSet.SetEquals(liveOut[block]) || !inSet.SetEquals(liveIn[block]))
            {
                liveOut[block] = outSet;
                liveIn[block] = inSet;
                
                foreach (var predecessor in block.Predecessors)
                    remaining.Push(predecessor);
            }
        }

        return liveOut;
    }

    private static LocalVariable? Defined(Instruction instruction) => instruction.Destination as LocalVariable;

    private static IEnumerable<LocalVariable> Used(Instruction instruction)
    {
        var defined = Defined(instruction);

        foreach (var operand in instruction.Operands)
        {
            switch (operand)
            {
                case LocalVariable local when !ReferenceEquals(local, defined):
                    yield return local;
                    break;
                case MemoryOperand memory:
                    if (memory.Base is LocalVariable memoryBase)
                        yield return memoryBase;
                    if (memory.Index is LocalVariable memoryIndex)
                        yield return memoryIndex;
                    break;
                case FieldReference { Local: { } fieldLocal }:
                    yield return fieldLocal;
                    break;
                case ArrayAccess array:
                    yield return array.Array;
                    foreach (var arrayIndex in OperandLocals.Read(array.Index)) yield return arrayIndex;
                    break;
                case ArrayLength length:
                    yield return length.Array;
                    break;
                case AddressOf { Target: LocalVariable addressed }:
                    yield return addressed;
                    break;
                // the owner of an addressed field, the array of an addressed element: read like the field itself
                case AddressOf { Target: FieldReference { Local: { } addressedOwner } }:
                    yield return addressedOwner;
                    break;
                case AddressOf { Target: ArrayAccess addressedElement }:
                    yield return addressedElement.Array;
                    foreach (var addressedIndex in OperandLocals.Read(addressedElement.Index)) yield return addressedIndex;
                    break;
            }
        }
    }

    private static void Rewrite(ISILControlFlowGraph cfg, DisjointSet groups, HashSet<Instruction> copyBarriers)
    {
        foreach (var block in cfg.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                for (var i = 0; i < instruction.Operands.Count; i++)
                {
                    switch (instruction.Operands[i])
                    {
                        case LocalVariable local:
                            instruction.SetOperand(i, groups.Find(local));
                            break;
                        case MemoryOperand memory:
                            if (memory.Base is LocalVariable memoryBase)
                                memory.Base = groups.Find(memoryBase);
                            if (memory.Index is LocalVariable memoryIndex)
                                memory.Index = groups.Find(memoryIndex);
                            instruction.SetOperand(i, memory); // MemoryOperand is a struct, write the copy back
                            break;
                        case FieldReference { Local: { } } field:
                            field.Local = groups.Find(field.Local);
                            break;
                        case AddressOf { Target: FieldReference { Local: { } } addressedField }:
                            addressedField.Local = groups.Find(addressedField.Local);
                            break;
                        case AddressOf { Target: ArrayAccess addressedElement }:
                            addressedElement.Array = groups.Find(addressedElement.Array);
                            addressedElement.Index = OperandLocals.Rewrite(addressedElement.Index, groups.Find);
                            break;
                        case ArrayAccess array:
                            array.Array = groups.Find(array.Array);
                            array.Index = OperandLocals.Rewrite(array.Index, groups.Find);
                            break;
                        case ArrayLength length:
                            length.Array = groups.Find(length.Array);
                            break;
                        case AddressOf { Target: LocalVariable addressed } addressOf:
                            addressOf.Target = groups.Find(addressed);
                            break;
                    }
                }
            }

            // the copies that have become self-assignments are why we did this, they're now noise
            foreach (var instruction in block.Instructions)
            {
                if (instruction.OpCode == OpCode.Move
                    && !copyBarriers.Contains(instruction)
                    && instruction.Operands[0] is LocalVariable destination
                    && instruction.Operands[1] is LocalVariable source
                    && ReferenceEquals(destination, source))
                {
                    instruction.OpCode = OpCode.Nop;
                    instruction.SetOperands();
                }
            }
        }
    }

    private class DisjointSet(IEnumerable<LocalVariable> locals, ICollection<LocalVariable> pinned)
    {
        private readonly HashSet<LocalVariable> _pinned = [.. pinned];

        public bool BothPinned(LocalVariable a, LocalVariable b) => _pinned.Contains(a) && _pinned.Contains(b);

        private readonly Dictionary<LocalVariable, LocalVariable> _parent = locals.ToDictionary(l => l, l => l);
        private readonly Dictionary<LocalVariable, List<LocalVariable>> _members = locals.ToDictionary(l => l, l => new List<LocalVariable> { l });

        public LocalVariable Find(LocalVariable local)
        {
            if (!_parent.TryGetValue(local, out var parent))
                return local;

            while (!ReferenceEquals(parent, _parent[parent]))
                parent = _parent[parent];

            _parent[local] = parent;
            return parent;
        }

        public IEnumerable<LocalVariable> Members(LocalVariable representative) => _members[representative];

        public void Union(LocalVariable a, LocalVariable b)
        {
            // a pinned local (parameter/this) is defined by the caller, so it has to stay the name in use;
            // otherwise keep whichever already carries a type
            var (keep, drop) = _pinned.Contains(b) ? (b, a)
                : _pinned.Contains(a) || a.Type != null || b.Type == null ? (a, b)
                : (b, a);

            _parent[drop] = keep;
            _members[keep].AddRange(_members[drop]);
            _members.Remove(drop);

            keep.Type ??= drop.Type;
            keep.IsThis |= drop.IsThis;
            keep.IsReturn |= drop.IsReturn;
            keep.IsMethodInfo |= drop.IsMethodInfo;
        }
    }
}
