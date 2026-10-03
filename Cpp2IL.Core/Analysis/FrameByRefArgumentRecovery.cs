using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Separate a reused frame region from its earlier typed SSA value at a proved ref call.</summary>
internal static class FrameByRefArgumentRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        if (method.AppContext.Binary.PointerSizeBytes != 8 || !method.AppContext.Binary.IsLittleEndian) return false;
        var calls = cfg.Instructions.Where(i => i.HasSignatureArguments && i.Operands[0] is MethodAnalysisContext target
            && target.Parameters.Any(p => p.ParameterType is ByRefTypeAnalysisContext { ElementType: { IsValueType: true } element }
                && !ScalarMemoryRecovery.IsScalar(element))).ToArray();
        if (calls.Length == 0) return false;
        var rawStarts = cfg.Instructions.Where(i => i.OpCode == OpCode.Move && Ordinary(i))
            .Select(i => i.Operands.FirstOrDefault() switch
            {
                LocalVariable local => FrameSlots.OffsetOf(local),
                FieldReference field when FrameSlots.OffsetOf(field.Local) is { } offset => offset + field.Offset,
                _ => null
            }).Where(offset => offset != null).Select(offset => offset!.Value).ToHashSet();
        if (rawStarts.Count == 0) return false;
        var insertions = new List<(Instruction Before, Instruction Inserted)>();
        void InsertBefore(Instruction before, Instruction inserted) => insertions.Add((before, inserted));
        var changed = false;
        foreach (var call in calls)
        {
            if (call.Operands[0] is not MethodAnalysisContext callee
                || callee is ConcreteGenericMethodAnalysisContext { IsPartialInstantiation: true }) continue;
            var first = (call.OpCode == OpCode.Call ? 2 : 1) + (callee.IsStatic ? 0 : 1);
            for (var p = 0; p < callee.Parameters.Count && first + p < call.Operands.Count; p++)
            {
                if (callee.Parameters[p].ParameterType is not ByRefTypeAnalysisContext { ElementType: { IsValueType: true } type }
                    || type.HasAnyGenericParameters() || ScalarMemoryRecovery.IsScalar(type)
                    || type is not GenericInstanceTypeAnalysisContext && type.GenericParameters.Count != 0) continue;
                var declared = call.Operands[first + p] switch
                {
                    LocalVariable { Type: ByRefTypeAnalysisContext declaredReference } => declaredReference.ElementType,
                    AddressOf { Target: LocalVariable slot } when FrameSlots.OffsetOf(slot) != null => slot.Type,
                    _ => null
                };
                if (declared == null
                    || call.Operands[first + p] is AddressOf { Target: LocalVariable direct }
                        && FrameSlots.OffsetOf(direct) is { } directOffset && !rawStarts.Contains(directOffset)) continue;
                var context = new MatchContext(method);
                if (Address(call.Operands[first + p], call, context) is not { Type: { IsValueType: true } oldType } old
                    || FrameSlots.OffsetOf(old) is not { } start || start is <= -0x8000 or >= 0x8000
                    || !rawStarts.Contains(start)) continue;
                var sameType = ConstructorInitializationSummary.SameType(type, oldType);
                var size = FrameConstructorStorage.StorageLayout(type, 8, 0)?.Size ?? 0;
                var fields = GenericInstanceFieldLayout.Layout(type, 8).OrderBy(f => f.Offset).ToArray();
                // This first region rule has no padding or unions: every byte is an exact
                // metadata field, and each field has a representable native 32-bit view.
                if (size <= 0 || size > 64 || fields.Length * 4 != size
                    || fields.Where((f, i) => f.Offset != i * 4 || f.Type.FullName is not ("System.Single" or "System.Int32" or "System.UInt32")).Any()) continue;
                var inputs = new List<(FieldAnalysisContext Field, long Offset, TypeAnalysisContext Type, IOperand Source, int Byte)>();
                foreach (var field in fields)
                {
                    if (context.FrameMemory.ReachingStore(start + field.Offset, 4, call) is not
                        { OpCode: OpCode.Move, Operands: [_, var source] } store
                        || StoreStart(store, context) is not { } at || !Ordinary(store)
                        || at < start || at + store.MemoryAccessSize > start + size
                        || source is LocalVariable local && !context.SameValue(local, store, local, call)) break;
                    // Native immediate moves can precede managed type propagation. Their
                    // exact bits are sufficient; an untyped computed value is not.
                    var input = SourceCovers(source, store.MemoryAccessSize) ? source : ConstantBits(source, store, context);
                    if (input == null || !SourceCovers(input, store.MemoryAccessSize)) break;
                    inputs.Add((field.Field, field.Offset, field.Type, input, checked((int)(start + field.Offset - at))));
                }
                if (inputs.Count != fields.Length || !SafeAddressUses(start, size, call, first + p, context)
                    || !ExclusiveAddress(call, first + p, start, size, context)) continue;
                var reads = new List<(Instruction Instruction, long Offset)>();
                var existingViews = 0;
                var successors = ReachableAfter(call, context);
                var safe = true;
                foreach (var instruction in cfg.Instructions)
                {
                    if (ReferenceEquals(instruction, call) || !successors.Contains(context.HomeBlock[instruction])
                        || ReferenceEquals(context.HomeBlock[instruction], context.HomeBlock[call])
                            && context.HomeBlock[call].Instructions.IndexOf(instruction) < context.HomeBlock[call].Instructions.IndexOf(call)) continue;
                    var inside = MatchContext.ReadLocals(instruction).Where(l => FrameSlots.OffsetOf(l) is { } offset
                        && offset >= start && offset < start + size).Distinct().ToArray();
                    if (inside.Length == 0) continue;
                    // An existing typed value/field already observes this exact managed ref
                    // cell. Its raw initializer may nevertheless live in an older SSA slot.
                    if (sameType && inside.Length == 1 && ReferenceEquals(inside[0], old)
                        && instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, var value] }
                        && (ReferenceEquals(value, old) && instruction.MemoryAccessSize <= size
                            || value is FieldReference member && ReferenceEquals(member.Local, old)
                                && instruction.MemoryAccessSize == 4 && fields.Any(f => f.Offset == member.Offset
                                    && SameField(f.Field, member.Field)))
                        && Ordinary(instruction) && context.Dominates(call, instruction)
                        && UnchangedAfterCall(call, instruction, start, size, context))
                    { existingViews++; continue; }
                    if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable destination, LocalVariable source] }
                        || inside.Length != 1 || !ReferenceEquals(inside[0], source) || !Ordinary(instruction)
                        || FrameSlots.OffsetOf(source) is not { } offset || (offset - start) % 4 != 0
                        || offset + instruction.MemoryAccessSize > start + size
                        || destination.Type?.FullName is not ("System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.Single" or "System.Double")
                        || instruction.MemoryAccessSize == 8 && destination.Type?.FullName is not ("System.Int64" or "System.UInt64" or "System.Double")
                        || instruction.MemoryAccessSize == 4 && destination.Type?.FullName == "System.Double"
                        || !context.Dominates(call, instruction) || !UnchangedAfterCall(call, instruction, start, size, context))
                    { safe = false; break; }
                    reads.Add((instruction, offset - start));
                }
                if (!safe || reads.Count + existingViews == 0) continue;
                var t = method.AppContext.SystemTypes;
                LocalVariable Fresh(TypeAnalysisContext localType, string prefix)
                {
                    var result = new LocalVariable(prefix, new(null, "BYREF_FRAME_" + method.Locals.Count), localType);
                    method.Locals.Add(result); return result;
                }
                var storage = sameType ? old : Fresh(type, "refFrameValue");
                foreach (var input in inputs)
                {
                    var bits = input.Source switch
                    {
                        FloatLiteral f => (IOperand)new Immediate(unchecked((uint)BitConverter.SingleToInt32Bits(f.Value))),
                        DoubleLiteral d => new Immediate(BitConverter.DoubleToInt64Bits(d.Value)),
                        _ => input.Source
                    };
                    var word = Fresh(t.SystemUInt32Type, "refFrameWord");
                    InsertBefore(call, new(-1, OpCode.ExtractIntegerWord, word, t.SystemUInt32Type, bits, new Immediate(input.Byte)) { Address = call.Address });
                    var value = Fresh(input.Type, "refFrameMember");
                    InsertBefore(call, new(-1, input.Type.FullName == "System.Single" ? OpCode.BitCast : OpCode.Convert,
                        value, input.Type, word, t.SystemUInt32Type) { Address = call.Address });
                    InsertBefore(call, new(-1, OpCode.Move, new FieldReference(input.Field, storage, (int)input.Offset), value) { Address = call.Address });
                }
                call.SetOperand(first + p, new AddressOf(storage));
                foreach (var (instruction, offset) in reads)
                {
                    // Capture every member at the post-call load. Leaving an eight-byte
                    // MemoryOperand for later field resolution can truncate it to the
                    // first four-byte member before the packed-value pass sees it.
                    var destination = (LocalVariable)instruction.Operands[0];
                    var width = instruction.MemoryAccessSize;
                    LocalVariable Word(long memberOffset)
                    {
                        var member = fields.Single(f => f.Offset == memberOffset);
                        var word = Fresh(t.SystemUInt32Type, "refFrameReadWord");
                        InsertBefore(instruction, new(-1, member.Type.FullName == "System.Single" ? OpCode.BitCast : OpCode.Convert,
                            word, t.SystemUInt32Type, new FieldReference(member.Field, storage, (int)memberOffset), member.Type)
                            { Address = instruction.Address });
                        return word;
                    }
                    IOperand bits = Word(offset);
                    if (width == 8)
                    {
                        var low = Fresh(t.SystemUInt64Type, "refFrameLow"); var high = Fresh(t.SystemUInt64Type, "refFrameHigh");
                        var shifted = Fresh(t.SystemUInt64Type, "refFrameShift"); var pair = Fresh(t.SystemUInt64Type, "refFramePair");
                        InsertBefore(instruction, new(-1, OpCode.Convert, low, t.SystemUInt64Type, bits, t.SystemUInt32Type) { Address = instruction.Address });
                        var upper = Word(offset + 4);
                        InsertBefore(instruction, new(-1, OpCode.Convert, high, t.SystemUInt64Type, upper, t.SystemUInt32Type) { Address = instruction.Address });
                        InsertBefore(instruction, new(-1, OpCode.ShiftLeft, shifted, high, new Immediate(32)) { Address = instruction.Address, IntegerShiftWidth = 64 });
                        InsertBefore(instruction, new(-1, OpCode.Or, pair, low, shifted) { Address = instruction.Address, IntegerArithmeticWidth = 64 });
                        bits = pair;
                    }
                    instruction.OpCode = destination.Type!.FullName is "System.Single" or "System.Double" ? OpCode.BitCast : OpCode.Convert;
                    instruction.SetOperands(destination, destination.Type, bits, width == 8 ? t.SystemUInt64Type : t.SystemUInt32Type);
                }
                changed = true;
            }
        }
        // Plan every argument against the same native frame facts. Managed field writes
        // introduced for an earlier ref argument must not erase the next argument's facts.
        if (insertions.Count != 0)
        {
            var commit = new MatchContext(method);
            foreach (var (before, inserted) in insertions) commit.InsertBefore(before, inserted);
        }
        return changed;
    }

    private static bool Ordinary(Instruction instruction) => instruction.MemoryAccessSize is 4 or 8
        && instruction.NativeMemoryAccess is { Ordered: false } native && native.ByteCount == instruction.MemoryAccessSize
        && native.RegisterWidth == native.ByteCount * 8 && instruction.NativeMemoryLane == null;

    private static long? StoreStart(Instruction instruction, MatchContext context) => instruction.Operands.FirstOrDefault() switch
    {
        LocalVariable slot => FrameSlots.OffsetOf(slot),
        FieldReference => context.FrameMemory.ProvenFieldStoreRange(instruction)?.Start,
        _ => null
    };

    private static bool SourceCovers(IOperand source, int width) => source switch
    {
        Immediate or DoubleLiteral => true,
        FloatLiteral => width == 4,
        LocalVariable { Type.FullName: "System.Int64" or "System.UInt64" or "System.Double" } => true,
        LocalVariable { Type.FullName: "System.Int32" or "System.UInt32" or "System.Single" } => width == 4,
        _ => false
    };

    private static IOperand? ConstantBits(IOperand source, Instruction at, MatchContext context)
    {
        var seen = new HashSet<LocalVariable>();
        while (source is LocalVariable { Type: null } local)
        {
            if (!seen.Add(local) || context.MultiplyDefined.Contains(local)
                || !context.Definitions.TryGetValue(local, out var definition) || !context.Dominates(definition, at)
                || !PlainAddressCopy(definition) || definition.Operands is not [_, var input]) return null;
            source = input; at = definition;
        }
        return source is Immediate ? source : null;
    }

    private static bool SameField(FieldAnalysisContext a, FieldAnalysisContext b)
    {
        while (a is ConcreteGenericFieldAnalysisContext ga) a = ga.BaseFieldContext;
        while (b is ConcreteGenericFieldAnalysisContext gb) b = gb.BaseFieldContext;
        return ReferenceEquals(a, b);
    }

    private static bool PlainAddressCopy(Instruction instruction) => instruction is
    {
        OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null, NativeMemoryLane: null,
        IntegerMoveWidth: 0 or 64, FloatingMoveWidth: 0, IntegerToFloatBitMoveWidth: 0, SimdMoveWidth: 0
    };

    private static LocalVariable? Address(IOperand operand, Instruction at, MatchContext context)
    {
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local)
        {
            if (!seen.Add(local) || context.MultiplyDefined.Contains(local)
                || !context.Definitions.TryGetValue(local, out var definition) || !context.Dominates(definition, at)
                || !PlainAddressCopy(definition) || definition.Operands is not [_, var source]) return null;
            operand = source; at = definition;
        }
        return operand is AddressOf { Target: LocalVariable slot } ? slot : null;
    }

    private static bool ExclusiveAddress(Instruction call, int position, long start, long size, MatchContext context)
    {
        foreach (var other in context.Cfg.Instructions.Where(i => i.IsCall || i.OpCode == OpCode.IndirectCall))
        for (var i = 1; i < other.Operands.Count; i++)
        {
            if (ReferenceEquals(other, call) && i == position) continue;
            if (Address(other.Operands[i], other, context) is not { } slot || FrameSlots.OffsetOf(slot) is not { } at) continue;
            // Addressed values outside this range need a concrete metadata extent too.
            var extent = slot.Type is { } type ? FrameConstructorStorage.StorageLayout(type, 8, 0)?.Size ?? 0 : 0;
            if (extent <= 0) return false;
            if (at < start + size && start < at + extent
                && (ReferenceEquals(other, call) || !context.Dominates(other, call))) return false;
        }
        return true;
    }

    private static bool SafeAddressUses(long start, long size, Instruction call, int position, MatchContext context)
    {
        var pending = new Stack<LocalVariable>(); var seen = new HashSet<LocalVariable>();
        foreach (var instruction in context.Cfg.Instructions)
        foreach (var operand in instruction.Operands)
            if (operand is AddressOf address && AddressRange(address.Target) is { } range
                && range.Offset < start + size && start < range.Offset + range.Size)
            {
                if (ReferenceEquals(instruction, call) && ReferenceEquals(call.Operands[position], operand)) continue;
                if (!PlainAddressCopy(instruction) || instruction.Operands is not [LocalVariable pointer, AddressOf]) return false;
                pending.Push(pointer);
            }
        while (pending.TryPop(out var pointer))
        {
            if (!seen.Add(pointer) || context.MultiplyDefined.Contains(pointer)) return false;
            foreach (var reader in context.DistinctReaders(pointer))
            {
                if (ReferenceEquals(reader, call) && ReferenceEquals(reader.Operands[position], pointer)
                    && reader.Operands.Count(o => ReferenceEquals(o, pointer)) == 1) continue;
                if (!PlainAddressCopy(reader) || reader.Operands is not [LocalVariable alias, LocalVariable source]
                    || !ReferenceEquals(source, pointer)) return false;
                pending.Push(alias);
            }
        }
        return true;

        (long Offset, long Size)? AddressRange(IOperand target)
        {
            if (target is LocalVariable slot && FrameSlots.OffsetOf(slot) is { } offset)
                return (offset, slot.Type is { } slotType ? FrameConstructorStorage.StorageLayout(slotType, 8, 0)?.Size ?? 1 : 1);
            if (target is FieldReference { Local: { } owner } field && FrameSlots.OffsetOf(owner) is { } root)
                return (root + field.Offset, TypeSizes.SizeAndAlignment(field.Field.FieldType, 8)?.Size ?? 1);
            return null;
        }
    }

    private static HashSet<Block> ReachableAfter(Instruction call, MatchContext context)
    {
        var visited = new HashSet<Block>(); var pending = new Stack<Block>(); pending.Push(context.HomeBlock[call]);
        while (pending.TryPop(out var block))
            if (visited.Add(block)) foreach (var next in block.Successors) pending.Push(next);
        return visited;
    }

    private static bool UnchangedAfterCall(Instruction call, Instruction read, long start, long size, MatchContext context)
    {
        var begin = context.HomeBlock[call]; var end = context.HomeBlock[read];
        var relevant = new HashSet<Block>(); var pending = new Stack<Block>(); pending.Push(end);
        while (pending.TryPop(out var block))
            if (relevant.Add(block)) foreach (var prior in block.Predecessors) pending.Push(prior);
        var seen = new HashSet<Block>(); pending.Push(begin);
        while (pending.TryPop(out var block))
        {
            if (!relevant.Contains(block) || !seen.Add(block)) continue;
            var from = ReferenceEquals(block, begin) ? block.Instructions.IndexOf(call) + 1 : 0;
            var to = ReferenceEquals(block, end) ? block.Instructions.IndexOf(read) : block.Instructions.Count;
            for (var i = from; i < to; i++)
            {
                var instruction = block.Instructions[i];
                if (instruction.IsCall || instruction.OpCode is OpCode.IndirectCall or OpCode.WriteMemory or OpCode.WriteLocal
                        or OpCode.NotImplemented or OpCode.Invalid or OpCode.Interrupt or OpCode.NativeTrap or OpCode.IndirectJump
                    || instruction.Destination is MemoryOperand or FieldReference or ArrayAccess
                    || instruction.Operands.FirstOrDefault() is FieldReference
                    || instruction.NativeMemoryAccess is { Ordered: true }) return false;
                if (instruction.Destination is LocalVariable local && FrameSlots.OffsetOf(local) is { } offset)
                {
                    var width = Math.Max(instruction.MemoryAccessSize, instruction.AggregateStoreSize);
                    if (width <= 0 || offset < start + size && start < offset + width) return false;
                }
            }
            if (ReferenceEquals(block, end)) continue;
            foreach (var next in block.Successors)
            { if (ReferenceEquals(next, begin)) return false; pending.Push(next); }
        }
        return seen.Contains(end);
    }
}
