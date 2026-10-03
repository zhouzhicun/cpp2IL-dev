using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis.DataFlow;

/// <summary>Must-reaching native frame writes for one graph snapshot, shared by all recovery queries.
/// Merge retains only identical writes on every reachable predecessor. Unknown effects kill facts.</summary>
internal sealed class FrameMemoryFlow
{
    private sealed record Write(long Start, int Width, Instruction Instruction);
    private sealed class State(Dictionary<long, Write> writes)
    {
        internal readonly Dictionary<long, Write> Writes = writes;
        internal State Copy() => new(new(Writes));
    }
    private readonly MatchContext _context;
    private readonly System.Func<MethodAnalysisContext, long?> _receiverOnly;
    private readonly BlockDataFlow<State> _flow;
    private readonly Dictionary<Instruction, State> _before = new();

    internal FrameMemoryFlow(MatchContext context, System.Func<MethodAnalysisContext, long?>? receiverOnly = null)
    {
        _context = context;
        _receiverOnly = receiverOnly ?? ReceiverOnlyCallSummary.Get;
        _flow = new(context.Cfg, new State([]), Merge, Transfer, Same);
    }

    internal Instruction? ReachingStore(long start, int width, Instruction before)
    {
        if (width <= 0 || start > long.MaxValue - width || !_context.HomeBlock.TryGetValue(before, out var block)
            || !_flow.Inputs.TryGetValue(block, out var input)) return null;
        if (!_before.TryGetValue(before, out var state))
        {
            state = input.Copy();
            foreach (var instruction in block.Instructions)
            {
                if (ReferenceEquals(instruction, before)) break;
                Apply(state, instruction);
            }
            _before[before] = state;
        }
        return state.Writes.Values.FirstOrDefault(w => w.Start <= start && start + width <= w.Start + w.Width)?.Instruction;
    }

    internal Instruction? ReachingStoreAtExit(long start, int width, Block block)
        => width > 0 && start <= long.MaxValue - width && _flow.Outputs.TryGetValue(block, out var state)
            ? state.Writes.Values.FirstOrDefault(w => w.Start <= start && start + width <= w.Start + w.Width)?.Instruction : null;

    private static State Merge(IReadOnlyList<State> predecessors)
    {
        if (predecessors.Count == 0) return new([]);
        var state = predecessors[0].Copy();
        foreach (var offset in state.Writes.Keys.ToArray())
            if (predecessors.Skip(1).Any(p => !p.Writes.TryGetValue(offset, out var other) || other != state.Writes[offset]))
                state.Writes.Remove(offset);
        return state;
    }
    private static bool Same(State left, State right) => left.Writes.Count == right.Writes.Count
        && left.Writes.All(p => right.Writes.TryGetValue(p.Key, out var value) && p.Value == value);
    private State Transfer(Block block, State input)
    {
        var state = input.Copy();
        foreach (var instruction in block.Instructions) Apply(state, instruction);
        return state;
    }

    private void Apply(State state, Instruction instruction)
    {
        if (instruction.NativeMemoryAccess is { Ordered: true } || instruction.NativeMemoryLane is { Ordered: true })
        { state.Writes.Clear(); return; }
        if (instruction.OpCode is OpCode.Nop or OpCode.Phi) return;
        if (ReceiverRange(instruction) is { } effect)
        {
            foreach (var prior in state.Writes.Values.Where(w => w.Start < effect.Start + effect.Size
                && effect.Start < w.Start + w.Width).ToArray()) state.Writes.Remove(prior.Start);
            return;
        }
        if (ProvenFieldStoreRange(instruction) is { } fieldWrite)
        {
            foreach (var prior in state.Writes.Values.Where(w => w.Start < fieldWrite.Start + fieldWrite.Width
                && fieldWrite.Start < w.Start + w.Width).ToArray()) state.Writes.Remove(prior.Start);
            state.Writes[fieldWrite.Start] = new(fieldWrite.Start, fieldWrite.Width, instruction);
            return;
        }
        if (instruction is { OpCode: OpCode.Move, Operands: [FieldReference field, _] }
            && field.Local.Type is { IsValueType: false } owner && owner is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext)
            || instruction is { OpCode: OpCode.Move, Operands: [ArrayAccess { Array.Type: SzArrayTypeAnalysisContext }, _] }) return;
        // ISIL Destination intentionally omits FieldReference (it is treated as a
        // constant operand there). A failed precise-store proof must still kill facts.
        if (instruction.Operands.FirstOrDefault() is FieldReference)
        { state.Writes.Clear(); return; }
        if (instruction.OpCode is not (OpCode.Move or OpCode.Newobj or OpCode.Jump or OpCode.ConditionalJump
            or OpCode.Convert or OpCode.BitCast or OpCode.ExtractIntegerWord
            or OpCode.Add or OpCode.Subtract or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Not
            or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.Multiply
            or OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckGreater
            or OpCode.CheckLessUnsigned or OpCode.CheckGreaterUnsigned or OpCode.CheckLessOrEqual
            or OpCode.CheckGreaterOrEqual or OpCode.CheckLessOrEqualUnsigned or OpCode.CheckGreaterOrEqualUnsigned)
            || instruction.Destination is MemoryOperand or FieldReference or ArrayAccess)
        { state.Writes.Clear(); return; }
        if (instruction.Destination is not LocalVariable slot || FrameSlots.OffsetOf(slot) is not { } offset) return;
        var width = ProvenStoreWidth(instruction, slot);
        if (width <= 0 || offset > long.MaxValue - width) { state.Writes.Clear(); return; }
        foreach (var prior in state.Writes.Values.Where(w => w.Start < offset + width && offset < w.Start + w.Width).ToArray())
            state.Writes.Remove(prior.Start);
        if (instruction.OpCode != OpCode.Move || instruction.NativeMemoryAccess is { } native
            && (native.ByteCount != width || native.RegisterWidth < width * 8)) return;
        state.Writes[offset] = new(offset, width, instruction);
    }

    // An aggregate return/copy is one complete typed write even though it did not originate
    // from one native load/store. Its metadata extent, not the register width, defines the range.
    internal int ProvenStoreWidth(Instruction instruction, LocalVariable slot)
    {
        if (instruction.MemoryAccessSize > 0) return instruction.MemoryAccessSize;
        if (instruction is not { OpCode: OpCode.Move, NativeMemoryAccess: null, AggregateStoreSize: > 0 and <= int.MaxValue }
            || slot.Type is not { IsValueType: true } type
            || type is GenericParameterTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext
            || TypeSizes.UnboxedSize(type, _context.Method.AppContext.Binary.PointerSizeBytes) != instruction.AggregateStoreSize) return 0;
        return checked((int)instruction.AggregateStoreSize);
    }

    // Field recovery can give a native stack write a managed member name. Keep its native
    // byte range only when that member and every byte touched are covered by the same closed
    // layout. A D/Q write may cover several adjacent fields; padding or a mismatched member
    // cannot be treated as a precise memory effect.
    internal (long Start, int Width)? ProvenFieldStoreRange(Instruction instruction)
    {
        if (instruction is not { OpCode: OpCode.Move, Operands: [FieldReference field, _], MemoryAccessSize: > 0 and <= 64 }
            || FrameSlots.OffsetOf(field.Local) is not { } root
            || field.Local.Type is not { IsValueType: true } type || type.HasAnyGenericParameters()
            || field.Offset < 0) return null;
        var width = instruction.MemoryAccessSize;
        var scalar = instruction.NativeMemoryLane == null && instruction.NativeMemoryAccess is { Ordered: false } native
            && native.ByteCount == width && native.RegisterWidth >= width * 8;
        var vectorLane = instruction.NativeMemoryAccess == null
            && instruction.NativeMemoryLane is { Ordered: false, TransferByteCount: 16 or 32, ByteCount: 8 } lane
            && width == 8 && lane.Offset >= 0 && lane.Offset % 8 == 0 && lane.Offset + width <= lane.TransferByteCount;
        if (!scalar && !vectorLane) return null;
        var pointerSize = _context.Method.AppContext.Binary.PointerSizeBytes;
        if (FrameConstructorStorage.StorageLayout(type, pointerSize, 0) is not { } storage
            || field.Offset > storage.Size - width) return null;
        var fields = GenericInstanceFieldLayout.Layout(type, pointerSize).OrderBy(f => f.Offset).ToArray();
        var offset = (long)field.Offset; var begin = offset; var end = offset + width; var first = true;
        foreach (var member in fields.Where(f => f.Offset >= begin && f.Offset < end))
        {
            if (member.Offset != offset || member.Type.HasAnyGenericParameters()
                || TypeSizes.SizeAndAlignment(member.Type, pointerSize) is not { Size: > 0 } extent
                || member.Offset + extent.Size > end || first && !SameField(member.Field, field.Field)) return null;
            first = false; offset += extent.Size;
        }
        if (first || offset != end || root > long.MaxValue - end) return null;
        return (root + field.Offset, width);

        static bool SameField(FieldAnalysisContext a, FieldAnalysisContext b)
        {
            if (a is ConcreteGenericFieldAnalysisContext ga) a = ga.BaseFieldContext;
            if (b is ConcreteGenericFieldAnalysisContext gb) b = gb.BaseFieldContext;
            return ReferenceEquals(a, b);
        }
    }

    private (long Start, long Size)? ReceiverRange(Instruction call)
    {
        if (call.OpCode != OpCode.CallVoid || !call.HasSignatureArguments || call.RequiresVirtualDispatch
            || call.Operands is not [MethodAnalysisContext { IsStatic: false, IsVoid: true } target, var receiver, ..]
            || _receiverOnly(target) is not (> 0 and var size)) return null;
        var use = call; var seen = new HashSet<LocalVariable>();
        while (receiver is LocalVariable local)
        {
            if (!seen.Add(local) || _context.MultiplyDefined.Contains(local)
                || !_context.Definitions.TryGetValue(local, out var definition) || !_context.Dominates(definition, use)
                || definition is not { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    IntegerMoveWidth: 0 or 64, Operands: [_, var source] }) return null;
            receiver = source; use = definition;
        }
        if (receiver is not AddressOf { Target: LocalVariable slot } || FrameSlots.OffsetOf(slot) is not { } start
            || !ConstructorInitializationSummary.SameType(slot.Type, target.DeclaringType)
            || start > long.MaxValue - size) return null;
        return (start, size);
    }
}
