using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Analysis.Patterns;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// A struct that lives in the stack frame is a run of stack-slot locals, one per 8 bytes, and the code reads and
/// writes its fields straight through those slots (a foreach loop reads the enumerator's <c>_currentValue</c> that
/// way, and copies the enumerator slot by slot). Once a slot is known to hold a struct - it was assigned one, or
/// its address was passed to one of the struct's methods - every slot the struct covers is really one of its
/// fields, so:
/// <list type="bullet">
/// <item>uses of those slots become <c>structLocal.field</c> references, which is what the IL needs;</item>
/// <item>a slot-by-slot copy of every field between two struct slots becomes one struct assignment;</item>
/// <item>anything left is at least typed with the field's type.</item>
/// </list>
/// </summary>
public static class StructSlotFieldTyping
{
    private const string SlotPrefix = "stack_";

    public static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;

        // every stack-slot local by frame offset (all SSA versions)
        var slotsByOffset = new Dictionary<long, List<LocalVariable>>();
        foreach (var instruction in cfg.Instructions)
        {
            foreach (var operand in instruction.Operands)
            {
                foreach (var local in Locals(operand))
                {
                    if (SlotOffset(local) is not { } offset)
                        continue;

                    if (!slotsByOffset.TryGetValue(offset, out var list))
                        slotsByOffset[offset] = list = [];
                    if (!list.Contains(local))
                        list.Add(local);
                }
            }
        }

        if (slotsByOffset.Count == 0)
            return false;

        // struct-typed slots: every SSA version of a base slot that carries a struct type, with its layout. One
        // frame slot is reused for different structs over a method's life (an enumerator here, an element copy
        // there), so the versions are kept apart and each field slot is matched to the struct version that was
        // live where it is used.
        var structVersions = new Dictionary<long, List<(LocalVariable Slot, TypeAnalysisContext Type, List<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)> Layout)>>();
        foreach (var (offset, locals) in slotsByOffset)
        {
            foreach (var local in locals)
            {
                if (local.Type is not { IsValueType: true } structType || IsPrimitive(structType))
                    continue;

                var layout = FieldLayout(structType, pointerSize).ToList();
                if (layout.Count == 0)
                {
                    Logging.Logger.VerboseNewline($"slot typing in {method.FullName}: no layout for {structType.FullName} ({structType.GetType().Name}, definition {(structType.Definition == null ? "null" : "ok")})", "SlotType");
                    continue;
                }

                if (!structVersions.TryGetValue(offset, out var versions))
                    structVersions[offset] = versions = [];
                versions.Add((local, structType, layout));
            }
        }

        if (structVersions.Count == 0)
            return false;

        var changed = false;
        var positions = Positions(cfg);
        var context = new MatchContext(method);
        // Native storage provenance remains true when another recovery consumes the clobbering store.
        // Remember only definite overwrites, not failures caused by missing or incomplete evidence.
        const string invalidatedKey = "StructSlotInvalidatedViews";
        var invalidated = method.GetExtraData<Dictionary<Instruction, HashSet<(LocalVariable Slot, long Offset)>>>(invalidatedKey);
        if (invalidated == null)
        {
            invalidated = [];
            method.PutExtraData(invalidatedKey, invalidated);
        }
        Graphs.DominatorInfo? dominators = null;

        // 1. field slots -> struct.field references, or at least the field's type
        foreach (var (baseOffset, versions) in structVersions)
        {
            // every pointer-sized slot the struct extends over (nested structs put fields at offsets no top-level field has)
            var extent = versions.Max(v => TypeSizes.UnboxedSize(v.Type, pointerSize));
            var covered = slotsByOffset.Keys.Where(o => o >= baseOffset && o < baseOffset + Math.Max(extent, pointerSize)).OrderBy(o => o).ToList();
            foreach (var slotOffset in covered)
            {
                var fieldOffset = slotOffset - baseOffset;
                if (!slotsByOffset.TryGetValue(baseOffset + fieldOffset, out var fieldSlots))
                    continue;

                foreach (var fieldSlot in fieldSlots)
                {
                    if (structVersions.TryGetValue(baseOffset + fieldOffset, out var rootsAtOffset) && rootsAtOffset.Any(v => ReferenceEquals(v.Slot, fieldSlot)))
                        continue;

                    // Every use of the field slot is a use of whichever struct version is live right there: a call
                    // that fills the struct through its address redefines the whole struct but not the slot's SSA
                    // version, so a read after it must go to the struct version the call defined.
                    changed |= RewriteSlotUsesAsField(cfg, fieldSlot, versions, fieldOffset, positions, invalidated, ref dominators, pointerSize, context);
                }
            }
        }

        var structSlots = structVersions.ToDictionary(kv => kv.Key, kv => kv.Value[0]);

        // 2. a copy of every field from one struct slot to another is a struct copy
        changed |= CoalesceStructCopies(cfg, structSlots.Values.Select(s => s.Slot).ToList());

        return changed;
    }

    // Retain instruction identity: nested field recovery may insert instructions before these positions.
    private sealed record Position(Block Block, Instruction Instruction)
    {
        public int Index => Block.Instructions.IndexOf(Instruction);
    }

    // where each local is defined (block, index); a local without a definition (a phi-less entry value) uses its first use
    private static Dictionary<LocalVariable, Position> Positions(Graphs.ISILControlFlowGraph cfg)
    {
        var definitions = new Dictionary<LocalVariable, Position>();
        var firstUses = new Dictionary<LocalVariable, Position>();
        foreach (var block in cfg.Blocks)
        {
            for (var i = 0; i < block.Instructions.Count; i++)
            {
                var instruction = block.Instructions[i];
                for (var k = 0; k < instruction.Operands.Count; k++)
                {
                    foreach (var local in Locals(instruction.Operands[k]))
                    {
                        if (k == 0 && ReferenceEquals(instruction.Destination, local))
                            definitions.TryAdd(local, new Position(block, instruction));
                        else
                            firstUses.TryAdd(local, new Position(block, instruction));
                    }
                }
            }
        }

        foreach (var (local, position) in firstUses)
            definitions.TryAdd(local, position);
        return definitions;
    }

    private static (LocalVariable Slot, TypeAnalysisContext Type, List<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)> Layout) Nearest(
        List<(LocalVariable Slot, TypeAnalysisContext Type, List<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)> Layout)> versions,
        LocalVariable fieldSlot, Dictionary<LocalVariable, Position> positions, ref Graphs.DominatorInfo? dominators, Graphs.ISILControlFlowGraph cfg)
    {
        if (!positions.TryGetValue(fieldSlot, out var at))
            return default;

        dominators ??= new Graphs.DominatorInfo(cfg);
        var best = default((LocalVariable Slot, TypeAnalysisContext Type, List<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)> Layout));
        var bestDepth = -1;
        foreach (var version in versions)
        {
            if (!positions.TryGetValue(version.Slot, out var defined))
                continue;

            var dominates = ReferenceEquals(defined.Block, at.Block) ? defined.Index <= at.Index : dominators.Dominates(defined.Block, at.Block);
            if (!dominates)
                continue;

            // deeper in the dominator tree = nearer; same block: the later definition wins
            var depth = dominators.Dominators.TryGetValue(defined.Block, out var doms) ? doms.Count * 100000 + (ReferenceEquals(defined.Block, at.Block) ? defined.Index : 0) : 0;
            if (depth > bestDepth)
            {
                best = version;
                bestDepth = depth;
            }
        }

        return best;
    }

    private static bool RewriteSlotUsesAsField(Graphs.ISILControlFlowGraph cfg, LocalVariable fieldSlot,
        List<(LocalVariable Slot, TypeAnalysisContext Type, List<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)> Layout)> versions,
        long fieldOffset, Dictionary<LocalVariable, Position> positions, Dictionary<Instruction, HashSet<(LocalVariable Slot, long Offset)>> invalidated, ref Graphs.DominatorInfo? dominators, int method_pointerSize, MatchContext context)
    {
        var changed = false;
        foreach (var block in cfg.Blocks)
        {
            for (var index = 0; index < block.Instructions.Count; index++)
            {
                var instruction = block.Instructions[index];
                // A phi selects versions; its operands are not memory accesses at this program point.
                if (instruction.OpCode == OpCode.Phi) continue;
                for (var i = 0; i < instruction.Operands.Count; i++)
                {
                    var isDirect = instruction.Operands[i] is LocalVariable direct && ReferenceEquals(direct, fieldSlot);
                    var isAddress = instruction.Operands[i] is AddressOf { Target: LocalVariable addressed } && ReferenceEquals(addressed, fieldSlot);
                    if (!isDirect && !isAddress)
                        continue;

                    // A whole native aggregate store can replace the frame layout. Do not disguise it
                    // as a scalar field store before its new type and extent have been recovered.
                    if (isDirect && i == 0 && instruction.AggregateStoreSize > 0) continue;

                    var chosen = NearestAt(versions, fieldOffset, block, index, positions, invalidated, ref dominators, cfg);
                    if (chosen == default)
                        continue;

                    // Resolve the complete native load span before selecting any one field.
                    // A single X-register load may contain two adjacent Int32 members.
                    if (isDirect && i == 1 && PackedIntegralLoadRecovery.TryRewrite(context.Method, instruction,
                            chosen.Slot, fieldOffset, out var packedLoad))
                    {
                        block.Instructions.InsertRange(index, packedLoad);
                        index += packedLoad.Count;
                        changed = true;
                        break;
                    }

                    if (fieldOffset == 0 && chosen.Layout.Count == 1)
                        continue; // a single-field wrapper: the slot is the struct itself

                    // An address can be prepared before native scalar stores fill its referent. The
                    // newest root-cell SSA version then has the scalar type, while the existing typed
                    // address still names the struct storage. Recover only a width/type-proved first
                    // field store; arbitrary root values (including boxed headers) stay separate.
                    if (fieldOffset == 0 && (!isDirect || i != 0 || instruction.OpCode != OpCode.Move
                        || chosen.Layout.FirstOrDefault(f => f.Offset == 0) is not { Type: { } firstType }
                        || !RootFieldStore(instruction, firstType, chosen.Slot, block, index, context, method_pointerSize))) continue;

                    FieldReference reference;
                    TypeAnalysisContext fieldType;
                    var inserted = new List<(Instruction Before, Instruction Inserted)>();
                    if (chosen.Layout.FirstOrDefault(f => f.Offset == fieldOffset) is { Field: { } field, Type: { } directType })
                    {
                        reference = new FieldReference(field, chosen.Slot, (int)fieldOffset);
                        fieldType = directType;
                    }
                    else if (NestedField(chosen.Layout, fieldOffset, method_pointerSize) is var (containing, containingOffset, inner, innerOffset, innerType))
                    {
                        // a field of a struct field (an enumerator's _current.value): address the inner struct through a
                        // by-ref temporary right before the use, then access the sub-field on it
                        var holder = new LocalVariable("nested", new Register(null, "NESTED")) { Type = new ByRefTypeAnalysisContext(containing.FieldType) };
                        inserted.Add((instruction, new Instruction(-1, OpCode.Move, holder, new AddressOf(new FieldReference(containing, chosen.Slot, (int)containingOffset)))));
                        reference = new FieldReference(inner, holder, (int)innerOffset);
                        fieldType = innerType;
                    }
                    else
                        continue;

                    if (isDirect)
                    {
                        if (NarrowAggregateFieldAccess.Resolve(reference, instruction.MemoryAccessSize, method_pointerSize, instruction, inserted) is { } leaf)
                        {
                            reference = leaf;
                            fieldType = leaf.Field.FieldType;
                        }
                        // One native word can span several scalar members (including nested float
                        // fields). A member name never authorizes dropping the rest of that word.
                        if (instruction.NativeMemoryAccess is { Ordered: true }
                            || instruction.NativeMemoryLane is { Ordered: true }
                            || instruction.MemoryAccessSize > 0
                                && TypeSizes.SizeAndAlignment(fieldType, method_pointerSize)?.Size != instruction.MemoryAccessSize) continue;
                    }
                    foreach (var (_, step) in inserted) block.Instructions.Insert(index++, step);
                    fieldSlot.Type ??= fieldType;
                    instruction.SetOperand(i, isDirect ? reference : new AddressOf(reference));
                    changed = true;
                }
            }
        }

        return changed;
    }

    private static bool RootFieldStore(Instruction instruction, TypeAnalysisContext fieldType, LocalVariable root,
        Block block, int index, MatchContext context, int pointerSize)
    {
        if (instruction.NativeMemoryAccess is not { Ordered: false } native || instruction.MemoryAccessSize != native.ByteCount
            || TypeSizes.SizeAndAlignment(fieldType, pointerSize)?.Size != native.ByteCount
            || !ScalarMemoryRecovery.IsScalar(fieldType)
            || native.Floating != (fieldType.FullName is "System.Single" or "System.Double")
            || instruction.Operands.Count != 2) return false;
        var source = context.TypeOf(instruction.Operands[1]);
        if (source == null && context.Definition(instruction.Operands[1]) is { OpCode: OpCode.ExtractFloatAggregate,
                Operands: [_, TypeAnalysisContext aggregate, _, Immediate lane] }
            && Arm64HfaLayout.Get(aggregate) is { } layout && lane.Value >= 0 && lane.Value < layout.Count)
            source = layout[(int)lane.Value].Type;
        if (!FrameScalarStoreRecovery.ExactIntegerLiteral(instruction, fieldType)
            && (source?.FullName != fieldType.FullName || !ReferenceEquals(source.DeclaringAssembly, fieldType.DeclaringAssembly))) return false;
        // This case is about an already addressed storage object, not inferring an aggregate from a
        // coincidentally matching scalar. Same-block address formation must precede this store.
        return block.Instructions.Take(index).Any(i => i.Operands.Any(o => o is AddressOf { Target: LocalVariable local } && ReferenceEquals(local, root)));
    }

    private static (LocalVariable Slot, TypeAnalysisContext Type, List<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)> Layout) NearestAt(
        List<(LocalVariable Slot, TypeAnalysisContext Type, List<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)> Layout)> versions,
        long fieldOffset, Block block, int index, Dictionary<LocalVariable, Position> positions, Dictionary<Instruction, HashSet<(LocalVariable Slot, long Offset)>> invalidated, ref Graphs.DominatorInfo? dominators, Graphs.ISILControlFlowGraph cfg)
    {
        dominators ??= new Graphs.DominatorInfo(cfg);
        var best = default((LocalVariable Slot, TypeAnalysisContext Type, List<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)> Layout));
        var bestDepth = -1;
        var bestIsLive = false;
        var use = block.Instructions[index];
        invalidated.TryGetValue(use, out var blocked);
        foreach (var version in versions)
        {
            if (!positions.TryGetValue(version.Slot, out var defined))
                continue;

            var dominates = ReferenceEquals(defined.Block, block) ? defined.Index <= index : dominators.Dominates(defined.Block, block);
            if (!dominates)
                continue;

            // Record every superseded view, including views hidden by a newer aggregate. Otherwise
            // consuming the newer definition can make an even older layout appear live again.
            var live = false;
            if ((blocked == null || !blocked.Contains((version.Slot, fieldOffset))) && FrameSlots.OffsetOf(version.Slot) is { } root)
            {
                live = RootStillLive(root, version.Type, fieldOffset, defined, block, index, out var overwritten);
                if (overwritten)
                {
                    if (blocked == null) invalidated[use] = blocked = [];
                    blocked.Add((version.Slot, fieldOffset));
                }
            }
            var size = TypeSizes.UnboxedSize(version.Type, version.Type.AppContext.Binary.PointerSizeBytes);
            if (size <= fieldOffset) continue;
            var depth = dominators.Dominators.TryGetValue(defined.Block, out var doms) ? doms.Count * 100000 + (ReferenceEquals(defined.Block, block) ? defined.Index : 0) : 0;
            if (depth > bestDepth)
            {
                best = version;
                bestDepth = depth;
                bestIsLive = live;
            }
        }

        return bestIsLive ? best : default;
    }

    // A typed frame view ends when a later write replaces its root. Dominance alone is insufficient:
    // a temporary aggregate can be copied away, then the same bytes reused for an unrelated value.
    // Check every incoming path, stopping at the view's defining instruction. Phis do not write memory.
    private static bool RootStillLive(long root, TypeAnalysisContext view, long fieldOffset, Position origin, Block useBlock, int before, out bool overwritten)
    {
        overwritten = false;
        var pointerSize = view.AppContext.Binary.PointerSizeBytes;
        var viewSize = TypeSizes.UnboxedSize(view, pointerSize);
        var pending = new Stack<(Block Block, int Before)>();
        var visited = new HashSet<(Block Block, int Before)>();
        pending.Push((useBlock, before));
        while (pending.Count > 0)
        {
            var point = pending.Pop();
            if (!visited.Add(point)) continue;
            var reachedOrigin = false;
            for (var i = point.Before - 1; i >= 0; i--)
            {
                var instruction = point.Block.Instructions[i];
                if (ReferenceEquals(instruction, origin.Instruction)) { reachedOrigin = true; break; }
                if (instruction.OpCode == OpCode.Phi) continue;
                var destination = instruction.OpCode == OpCode.WriteLocal ? instruction.Operands[0] : instruction.Destination;
                if (destination is not LocalVariable slot || FrameSlots.OffsetOf(slot) is not { } offset) continue;
                var size = Math.Max(instruction.AggregateStoreSize, Math.Max(instruction.MemoryAccessSize, instruction.NativeMemoryAccess?.ByteCount ?? 0));
                if (instruction.AggregateStoreSize > 0 && instruction is { OpCode: OpCode.Move, Operands: [_, LocalVariable { Type: { } assigned }] }
                    && NestedAggregateWrite(view, offset - root, assigned, instruction.AggregateStoreSize, pointerSize, 0))
                {
                    // Sibling fields still belong to the outer snapshot. Bytes in the replaced child
                    // must instead resolve through the newer child value, never through the old parent.
                    var relative = offset - root;
                    if (fieldOffset >= relative && fieldOffset - relative < size) { overwritten = true; return false; }
                    continue;
                }
                var coversRoot = offset <= root && (offset == root || size > 0 && unchecked((ulong)root - (ulong)offset) < (ulong)size);
                var replacesInterior = instruction.AggregateStoreSize > 0 && viewSize > 0 && size > 0
                    && (offset <= root ? unchecked((ulong)root - (ulong)offset) < (ulong)size : unchecked((ulong)offset - (ulong)root) < (ulong)viewSize);
                if (coversRoot || replacesInterior) { overwritten = true; return false; }
                if (offset < root && size == 0) return false;
            }
            if (reachedOrigin) continue;
            if (point.Block.Predecessors.Count == 0) return false;
            foreach (var predecessor in point.Block.Predecessors) pending.Push((predecessor, predecessor.Instructions.Count));
        }
        return true;
    }

    // A proved whole write of a declared nested field keeps its containing view alive.
    private static bool NestedAggregateWrite(TypeAnalysisContext owner, long offset, TypeAnalysisContext assigned, long size, int pointerSize, int depth)
    {
        if (offset < 0 || depth > 16) return false;
        foreach (var (fieldOffset, _, fieldType) in FieldLayout(owner, pointerSize))
        {
            if (!fieldType.IsValueType || fieldOffset > offset) continue;
            var fieldSize = TypeSizes.UnboxedSize(fieldType, pointerSize);
            if (fieldSize <= 0 || offset - fieldOffset >= fieldSize) continue;
            if (offset == fieldOffset && fieldSize == size && fieldType.FullName == assigned.FullName
                && ReferenceEquals(fieldType.DeclaringAssembly, assigned.DeclaringAssembly)) return true;
            if (!IsPrimitive(fieldType) && NestedAggregateWrite(fieldType, offset - fieldOffset, assigned, size, pointerSize, depth + 1)) return true;
        }
        return false;
    }

    private static bool RewriteSlotAsField(Graphs.ISILControlFlowGraph cfg, LocalVariable fieldSlot, LocalVariable structLocal, FieldAnalysisContext field, int offset)
    {
        var changed = false;

        foreach (var instruction in cfg.Instructions)
        {
            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                switch (instruction.Operands[i])
                {
                    case LocalVariable local when ReferenceEquals(local, fieldSlot):
                        // reads and plain writes of the slot are the field
                        instruction.SetOperand(i, new FieldReference(field, structLocal, offset));
                        changed = true;
                        break;
                    case AddressOf { Target: LocalVariable addressed } when ReferenceEquals(addressed, fieldSlot):
                        instruction.SetOperand(i, new AddressOf(new FieldReference(field, structLocal, offset)));
                        changed = true;
                        break;
                }
            }
        }

        return changed;
    }

    /// <summary>Post-SSA entry point: once copies have been propagated, slot-by-slot struct copies can be coalesced.</summary>
    public static void CoalesceCopies(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var structLocals = cfg.Instructions.SelectMany(i => i.Operands).OfType<FieldReference>().Select(f => f.Local).Where(l => l.Type is { IsValueType: true }).Distinct().ToList();
        if (structLocals.Count > 0)
            CoalesceStructCopies(cfg, structLocals);
    }

    private static bool CoalesceStructCopies(Graphs.ISILControlFlowGraph cfg, List<LocalVariable> structLocals)
    {
        var changed = false;

        // x.f = x.f says nothing
        foreach (var instruction in cfg.Instructions)
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [FieldReference { Local: { } a } fa, FieldReference { Local: { } b } fb] }
                && ReferenceEquals(a, b) && a.Type is { IsValueType: true } and not WrappedTypeAnalysisContext
                && !fa.Field.IsStatic && SameField(fa, fb) && !InstructionReadEffects.MustRetain(instruction))
            {
                instruction.OpCode = OpCode.Nop;
                instruction.SetOperands();
                changed = true;
            }
        }

        foreach (var block in cfg.Blocks)
        {
            // consecutive "dst.field = src.field" moves for the same (dst, src) pair
            for (var start = 0; start < block.Instructions.Count; start++)
            {
                if (block.Instructions[start] is not { OpCode: OpCode.Move, Operands: [FieldReference { Local: { } dst } first, FieldReference { Local: { } src } firstSource] }
                    || !structLocals.Contains(dst) || !structLocals.Contains(src) || dst.Type == null || !ReferenceEquals(dst.Type, src.Type) && dst.Type.FullName != src.Type?.FullName
                    || !SameField(first, firstSource) || !ExactFieldTransfer(block.Instructions[start], first))
                    continue;

                var copied = new List<FieldReference> { first };
                var members = new List<int> { start };
                for (var next = start + 1; next < block.Instructions.Count; next++)
                {
                    var candidate = block.Instructions[next];
                    if (candidate is { OpCode: OpCode.Move, Operands: [FieldReference { Local: { } nextDst } nextField, FieldReference { Local: { } nextSrc } nextSource] }
                        && ReferenceEquals(nextDst, dst) && ReferenceEquals(nextSrc, src) && SameField(nextField, nextSource)
                        && ExactFieldTransfer(candidate, nextField))
                    {
                        copied.Add(nextField);
                        members.Add(next);
                        continue;
                    }

                    // unrelated straight-line work between the pieces of the copy is fine; anything that could
                    // touch either struct, or transfer control, ends the run
                    if (candidate.OpCode == OpCode.Nop)
                        continue;
                    if (candidate.IsCall || candidate.OpCode is OpCode.IndirectCall or OpCode.Jump or OpCode.ConditionalJump or OpCode.Return or OpCode.Throw or OpCode.IndirectJump)
                        break;
                    if (InstructionReadEffects.MustRetain(candidate)
                        || candidate.Destination is FieldReference or MemoryOperand or ArrayAccess
                        || candidate.Operands.Any(o => Mentions(o, dst) || Mentions(o, src)))
                        break;
                }
                var end = members[^1];

                // Every metadata field, not merely one field per pointer-sized slot,
                // must be transferred in full. Unknown extents, gaps and overlaps do
                // not authorize a whole-value rewrite.
                var pointerSize = dst.Type.AppContext.Binary.PointerSizeBytes;
                var layout = FieldLayout(dst.Type, pointerSize).ToList();
                long covered = 0;
                var complete = layout.Count > 0;
                foreach (var member in layout.OrderBy(f => f.Offset))
                {
                    if (member.Offset != covered || TypeSizes.SizeAndAlignment(member.Type, pointerSize) is not { Size: > 0 } extent
                        || !copied.Any(f => f.Offset == member.Offset && SameDefinition(f.Field, member.Field)))
                    { complete = false; break; }
                    covered += extent.Size;
                }
                if (end == start || !complete || covered != TypeSizes.UnboxedSize(dst.Type, pointerSize))
                    continue;

                // one struct assignment replaces the run
                block.Instructions[start].SetOperands(dst, src);
                block.Instructions[start].MemoryAccessSize = checked((int)covered);
                block.Instructions[start].AggregateStoreSize = covered;
                block.Instructions[start].NativeMemoryAccess = null;
                foreach (var k in members.Skip(1))
                {
                    block.Instructions[k].OpCode = OpCode.Nop;
                    block.Instructions[k].SetOperands();
                }

                changed = true;
            }
        }

        return changed;
    }

    private static bool SameDefinition(FieldAnalysisContext left, FieldAnalysisContext right)
    {
        while (left is ConcreteGenericFieldAnalysisContext l) left = l.BaseFieldContext;
        while (right is ConcreteGenericFieldAnalysisContext r) right = r.BaseFieldContext;
        return ReferenceEquals(left, right);
    }
    private static bool SameField(FieldReference left, FieldReference right) => left.Offset == right.Offset
        && SameDefinition(left.Field, right.Field) && ConstructorInitializationSummary.SameType(left.Field.FieldType, right.Field.FieldType);

    private static bool ExactFieldTransfer(Instruction instruction, FieldReference field)
    {
        if (field.Field.IsStatic || instruction.NativeMemoryAccess is { Ordered: true } || instruction.NativeMemoryLane != null
            || TypeSizes.SizeAndAlignment(field.Field.FieldType, field.Local.Type!.AppContext.Binary.PointerSizeBytes) is not { Size: > 0 } size) return false;
        return (instruction.MemoryAccessSize == 0 || instruction.MemoryAccessSize == size.Size)
            && (instruction.NativeMemoryAccess == null || instruction.NativeMemoryAccess.ByteCount == size.Size);
    }

    private static bool Mentions(IOperand operand, LocalVariable local) =>
        operand switch
        {
            LocalVariable l => ReferenceEquals(l, local),
            FieldReference { Local: { } fl } => ReferenceEquals(fl, local),
            AddressOf { Target: LocalVariable al } => ReferenceEquals(al, local),
            AddressOf { Target: FieldReference { Local: { } afl } } => ReferenceEquals(afl, local),
            MemoryOperand { Base: LocalVariable mb } => ReferenceEquals(mb, local),
            _ => false
        };

    private static bool IsPrimitive(TypeAnalysisContext type) =>
        type.IsEnumType || type.FullName is "System.Boolean" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char"
            or "System.Int32" or "System.UInt32" or "System.Single" or "System.Int64" or "System.UInt64" or "System.Double" or "System.IntPtr" or "System.UIntPtr";

    private static IEnumerable<LocalVariable> Locals(IOperand operand)
    {
        switch (operand)
        {
            case LocalVariable local:
                yield return local;
                break;
            case AddressOf { Target: LocalVariable addressed }:
                yield return addressed;
                break;
            case MemoryOperand { Base: LocalVariable memoryBase }:
                yield return memoryBase;
                break;
        }
    }

    private static long? SlotOffset(LocalVariable local)
    {
        var name = local.Register.Name;
        if (name == null || !name.StartsWith(SlotPrefix, StringComparison.Ordinal))
            return null;

        var text = name[SlotPrefix.Length..];
        var negative = text.StartsWith('-');
        if (negative)
            text = text[1..];

        if (!long.TryParse(text, System.Globalization.NumberStyles.HexNumber, null, out var value))
            return null;

        return negative ? -value : value;
    }

    /// <summary>Instance fields of a struct with their unboxed offsets, generic arguments substituted.</summary>
    // The struct-typed field of the layout that covers the offset, and the field inside it at that offset
    private static (FieldAnalysisContext Containing, long ContainingOffset, FieldAnalysisContext Inner, long InnerOffset, TypeAnalysisContext InnerType)? NestedField(
        List<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)> layout, long offset, int pointerSize)
    {
        foreach (var (containingOffset, containing, containingType) in layout)
        {
            if (!containingType.IsValueType || containingType.IsEnumType || IsPrimitive(containingType) || containingOffset > offset)
                continue;

            var size = TypeSizes.UnboxedSize(containingType, pointerSize);
            if (size <= 0 || offset >= containingOffset + size)
                continue;

            var innerOffset = offset - containingOffset;
            foreach (var (candidateOffset, inner, innerType) in FieldLayout(containingType, pointerSize))
            {
                if (candidateOffset == innerOffset)
                    return (containing, containingOffset, inner, innerOffset, innerType);
            }
        }

        return null;
    }

    private static IEnumerable<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)> FieldLayout(TypeAnalysisContext structType, int pointerSize)
    {
        if (structType is GenericInstanceTypeAnalysisContext { GenericType: { } definition, GenericArguments: { } arguments })
        {
            long offset = 0;
            foreach (var field in definition.Fields)
            {
                if (field.IsStatic)
                    continue;

                var fieldType = GenericInstantiation.Instantiate(field.FieldType, arguments, []);
                if (TypeSizes.SizeAndAlignment(fieldType, pointerSize) is not var (size, alignment) || size == 0)
                    yield break;

                offset = (offset + alignment - 1) & ~(alignment - 1);
                yield return (offset, new ConcreteGenericFieldAnalysisContext(field, (GenericInstanceTypeAnalysisContext)structType), fieldType);
                offset += size;
            }

            yield break;
        }

        foreach (var field in structType.Fields)
        {
            if (field.IsStatic || field.BackingData == null)
                continue;

            yield return (field.BackingData.FieldOffset, field, field.FieldType);
        }
    }
}
