using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Copy a proved sequence of complete fields, retaining every byte of a struct subregion.</summary>
internal static class StructRegionCopyRecovery
{
    private sealed record Piece(long Offset, int Size, TypeAnalysisContext Type, IOperand Value);

    internal static bool IsCopy(Instruction instruction, MethodAnalysisContext method) => instruction.IsCall
        && (instruction.NativePrototype?.Name ?? (instruction.Operands[0] is Immediate address
            ? Arm64ImportResolver.GetImportName(method.AppContext, address.UnsignedValue) : null))
            is "memcpy" or "memmove" or "__memcpy_chk";

    internal static IOperand Resolve(IOperand operand, Instruction use, MatchContext context, int depth = 0)
    {
        if (depth > 32 || operand is not LocalVariable local || context.MultiplyDefined.Contains(local)
            || !context.Definitions.TryGetValue(local, out var definition) || !context.Dominates(definition, use)) return operand;
        if (definition is { OpCode: OpCode.Move, Operands: [_, var source] } && FullWidthPointerMove(definition))
            return Resolve(source, definition, context, depth + 1);
        if (definition is { OpCode: OpCode.Add, MemoryAccessSize: 0, NativeMemoryAccess: null,
            IntegerArithmeticWidth: 0 or 64, Operands: [_, var pointer, Immediate offset] })
        {
            var resolved = Resolve(pointer, definition, context, depth + 1);
            if (resolved is AddressOf { Target: LocalVariable slot } && FrameSlots.OffsetOf(slot) != null
                && FrameSlots.At(context.Method, slot, offset.Value) is { } interior) return new AddressOf(interior);
        }
        return operand;
    }

    internal static bool FullWidthPointerMove(Instruction instruction) => instruction.IntegerMoveWidth is 0 or 64
        && instruction.FloatingMoveWidth == 0 && instruction.SimdMoveWidth == 0 && instruction.IntegerToFloatBitMoveWidth == 0
        && instruction.NativeMemoryLane == null
        && instruction.MemoryAccessSize is 0 or 8
        && (instruction.NativeMemoryAccess is null
            || instruction.NativeMemoryAccess is { ByteCount: 8, RegisterWidth: 64, Signed: false, Floating: false, Ordered: false });

    internal static bool CapacityAllows(Instruction call, string import, long size, Func<IOperand, IOperand> resolve)
    {
        if (import != "__memcpy_chk") return true;
        var first = call.OpCode == OpCode.CallVoid ? 1 : 2;
        return size > 0 && call.Operands.Count > first + 3
            && resolve(call.Operands[first + 3]) is Immediate capacity && capacity.UnsignedValue >= (ulong)size;
    }

    internal static long? FrameAddress(IOperand operand) => operand switch
    {
        AddressOf { Target: LocalVariable slot } => FrameSlots.OffsetOf(slot),
        AddressOf { Target: FieldReference field } when field.Local.Type is { IsValueType: true } type
            && type is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
            && FrameSlots.OffsetOf(field.Local) is { } start => start + field.Offset,
        _ => null
    };

    internal static LocalVariable? CurrentFrameValue(IOperand address, long size, Instruction use, MatchContext context)
    {
        if (FrameAddress(address) is not { } offset || size is <= 0 or > int.MaxValue) return null;
        var flow = context.FrameMemory;
        if (flow.ReachingStore(offset, checked((int)size), use)
            is not { OpCode: OpCode.Move, Operands: [LocalVariable { Type: { IsValueType: true } type } slot, _] } store
            || type is GenericParameterTypeAnalysisContext or ByRefTypeAnalysisContext
            || FrameSlots.OffsetOf(slot) != offset || flow.ProvenStoreWidth(store, slot) != size
            || TypeSizes.UnboxedSize(type, context.Method.AppContext.Binary.PointerSizeBytes) != size) return null;
        return slot;
    }

    internal static bool Run(MethodAnalysisContext method)
    {
        var changed = false;
        MatchContext? context = null;
        DominatorInfo? dominators = null;
        // The first copy snapshots fields into a private frame region; following copies may then consume it.
        // Rebuild the graph facts after each committed rewrite, so no stale reaching definition is reused.
        foreach (var call in method.ControlFlowGraph!.Instructions.Where(i => IsCopy(i, method)).ToArray())
        {
            context ??= new MatchContext(method, dominators);
            var first = call.OpCode == OpCode.Call ? 2 : 1;
            if (call.Operands.Count <= first + 2
                || Resolve(call.Operands[first + 2], call, context) is not Immediate { Value: > 0 and <= 4096 } count) continue;
            var size = checked((int)count.Value);
            var import = call.NativePrototype?.Name ?? (call.Operands[0] is Immediate target
                ? Arm64ImportResolver.GetImportName(method.AppContext, target.UnsignedValue) : null);
            if (!CapacityAllows(call, import!, size, o => Resolve(o, call, context))) continue;
            var destinationAddress = Resolve(call.Operands[first], call, context);
            var sourceAddress = Resolve(call.Operands[first + 1], call, context);
            if (FrameAddress(destinationAddress) is not { } destination) continue;
            var pieces = Source(sourceAddress, size, call, context);
            if (pieces == null || pieces.Count <= 1) continue;
            // Snapshot every source before writing any destination, including overlapping memmove regions.
            var snapshots = new List<(Piece Piece, LocalVariable Value)>();
            foreach (var piece in pieces)
            {
                var snapshot = new LocalVariable("regionValue", new Register(null, "REGION_VALUE_" + method.Locals.Count), piece.Type);
                method.Locals.Add(snapshot);
                context.InsertBefore(call, new Instruction(-1, OpCode.Move, snapshot, piece.Value) { Address = call.Address });
                snapshots.Add((piece, snapshot));
            }
            var returned = call.Destination as LocalVariable;
            foreach (var (piece, snapshot) in snapshots)
            {
                var offset = destination + piece.Offset;
                var name = offset < 0 ? $"stack_-{-offset:X}" : $"stack_{offset:X}";
                var slot = new LocalVariable("regionField", new Register(null, name + "_vREGION_" + method.Locals.Count), piece.Type);
                method.Locals.Add(slot);
                context.InsertBefore(call, new Instruction(-1, OpCode.Move, slot, snapshot)
                { Address = call.Address, MemoryAccessSize = piece.Size, AggregateStoreSize = piece.Size });
            }
            if (returned != null && context.DistinctReaders(returned).Any())
            { call.OpCode = OpCode.Move; call.SetOperands(returned, destinationAddress); }
            else { call.OpCode = OpCode.Nop; call.SetOperands(); }
            changed = true;
            dominators = context.BlockDominators;
            context = null;
        }
        return changed;
    }

    private static List<Piece>? Source(IOperand address, int size, Instruction use, MatchContext context)
    {
        if (address is AddressOf { Target: FieldReference first } && first.Local.Type is { IsValueType: true } type
            && type is not ByRefTypeAnalysisContext && CurrentOwner(first.Local, use, context) is { } owner)
        {
            var pointerSize = context.Method.AppContext.Binary.PointerSizeBytes;
            var extent = TypeSizes.UnboxedSize(type, pointerSize);
            if (first.Offset < 0 || first.Offset > extent - size) return null;
            var selected = GenericInstanceFieldLayout.Layout(type, pointerSize)
                .Where(f => f.Offset >= first.Offset && f.Offset < first.Offset + size).OrderBy(f => f.Offset).ToArray();
            var pieces = new List<Piece>(); long end = first.Offset;
            foreach (var field in selected)
            {
                var width = TypeSizes.SizeAndAlignment(field.Type, pointerSize)?.Size ?? 0;
                if (field.Offset != end || width <= 0 || width > first.Offset + size - end) return null;
                pieces.Add(new(field.Offset - first.Offset, checked((int)width), field.Type,
                    new FieldReference(field.Field, owner, checked((int)field.Offset))));
                end += width;
            }
            return end == first.Offset + size ? pieces : null;
        }
        if (FrameAddress(address) is not { } start || !PrivateCopyRegion(start, size, context)) return null;
        var result = new List<Piece>(); var selectedWrites = new HashSet<Instruction>(); long covered = 0;
        while (covered < size)
        {
            var writes = context.Cfg.Instructions.Where(i => i is { OpCode: OpCode.Move, Operands: [LocalVariable slot, _] }
                && FrameSlots.OffsetOf(slot) == start + covered && i.MemoryAccessSize > 0).ToArray();
            if (writes.Length != 1 || writes[0] is not { Operands: [LocalVariable { Type: { } stored } value, _] } write
                || !context.Dominates(write, use) || write.MemoryAccessSize > size - covered
                || write.NativeMemoryAccess is { } native && (native.Ordered || native.ByteCount != write.MemoryAccessSize || native.RegisterWidth < write.MemoryAccessSize * 8)
                || TypeSizes.SizeAndAlignment(stored, context.Method.AppContext.Binary.PointerSizeBytes)?.Size != write.MemoryAccessSize)
                return null;
            selectedWrites.Add(write);
            result.Add(new(covered, write.MemoryAccessSize, stored, value)); covered += write.MemoryAccessSize;
        }
        foreach (var write in context.Cfg.Instructions)
            if (write.Destination is LocalVariable slot && FrameSlots.OffsetOf(slot) is { } at
                && at < start + size && at + Math.Max(1, Math.Max(write.MemoryAccessSize, write.AggregateStoreSize)) > start
                && !selectedWrites.Contains(write)) return null;
        return covered == size ? result : null;
    }

    // A saved frame address names physical storage, not the SSA version from when the address was formed.
    // The current complete write must be visible on one predecessor chain, before any unknown effect.
    private static LocalVariable? CurrentOwner(LocalVariable original, Instruction use, MatchContext context)
    {
        if (FrameSlots.OffsetOf(original) == null) return original;
        var size = TypeSizes.UnboxedSize(original.Type!, context.Method.AppContext.Binary.PointerSizeBytes);
        var current = CurrentFrameValue(new AddressOf(original), size, use, context);
        return current != null && ConstructorInitializationSummary.SameType(current.Type, original.Type) ? current : null;
    }

    // A region reused through arbitrary pointers needs full memory SSA. Here every address alias is used only
    // by known copies; no address escapes to managed fields, unknown calls, returns, or indirect memory accesses.
    private static bool PrivateCopyRegion(long start, int size, MatchContext context)
    {
        var aliases = new HashSet<LocalVariable>();
        var queue = new Queue<LocalVariable>();
        void AddAlias(LocalVariable local)
        {
            if (aliases.Add(local)) queue.Enqueue(local);
        }
        bool SafeUse(Instruction instruction, IOperand address)
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, FieldReference read] }
                && ReferenceEquals(read.Local, address)
                && read.Field.FieldType is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext))
                return true; // Reading a value through a managed field address does not let the address escape.
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable destination, var source] }
                && ReferenceEquals(source, address) && FullWidthPointerMove(instruction))
            { AddAlias(destination); return true; }
            if (instruction is { OpCode: OpCode.Add, MemoryAccessSize: 0, NativeMemoryAccess: null,
                IntegerArithmeticWidth: 0 or 64, Operands: [LocalVariable sum, var pointer, Immediate] }
                && ReferenceEquals(pointer, address))
            { AddAlias(sum); return true; }
            if (IsCopy(instruction, context.Method))
            {
                var first = instruction.OpCode == OpCode.Call ? 2 : 1;
                if (instruction.Operands.Count <= first + 2
                    || Resolve(instruction.Operands[first + 2], instruction, context) is not Immediate { Value: > 0 } count) return false;
                // Copy sources are read-only. Every destination that aliases the frame must be bounded,
                // including an address preceding this region whose range overlaps its beginning.
                if (FrameAddress(Resolve(instruction.Operands[first], instruction, context)) is { } destinationOffset
                    && (destinationOffset > long.MaxValue - count.Value || destinationOffset < start + size && start < destinationOffset + count.Value)) return false;
                return ReferenceEquals(address, instruction.Operands[first]) || ReferenceEquals(address, instruction.Operands[first + 1]);
            }
            if (!instruction.HasSignatureArguments || instruction.Operands[0] is not MethodAnalysisContext target) return false;
            var parameter = (instruction.OpCode == OpCode.Call ? 2 : 1) + (target.IsStatic ? 0 : 1);
            var found = false;
            for (var position = 0; position < instruction.Operands.Count; position++)
                if (ReferenceEquals(instruction.Operands[position], address))
                {
                    var p = position - parameter;
                    if (p < 0 || p >= target.Parameters.Count) return false;
                    var type = target.Parameters[p].ParameterType;
                    // ABI addresses of by-value managed structs are consumed as values, never retained pointers.
                    if (!type.IsValueType || type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext or GenericParameterTypeAnalysisContext
                        || TypeSizes.UnboxedSize(type, context.Method.AppContext.Binary.PointerSizeBytes) <= 0) return false;
                    found = true;
                }
            return found;
        }
        foreach (var instruction in context.Cfg.Instructions)
        {
            if (instruction.NativeMemoryAccess is { Ordered: true }
                || instruction.OpCode is OpCode.Invalid or OpCode.NotImplemented or OpCode.Interrupt or OpCode.WriteMemory or OpCode.WriteLocal) return false;
            if (instruction.Operands.Count > 0 && instruction.Operands[0] is FieldReference field && FrameSlots.OffsetOf(field.Local) != null)
            {
                if (context.FrameMemory.ProvenFieldStoreRange(instruction) is not { } range
                    || range.Start < start + size && start < range.Start + range.Width) return false;
            }
            // Any frame pointer can reach this region by arithmetic, regardless of where its base starts.
            // Therefore all frame-address escapes must be ruled out, not only bases within [start,end).
            foreach (var operand in instruction.Operands)
                if (operand is AddressOf && FrameAddress(operand) != null && !SafeUse(instruction, operand)) return false;
        }
        while (queue.Count > 0)
        {
            var alias = queue.Dequeue();
            if (context.MultiplyDefined.Contains(alias)) return false;
            foreach (var reader in context.DistinctReaders(alias))
                if (!SafeUse(reader, alias)) return false;
        }
        foreach (var instruction in context.Cfg.Instructions)
        {
            if (IsCopy(instruction, context.Method))
            {
                var first = instruction.OpCode == OpCode.Call ? 2 : 1;
                if (instruction.Operands.Count > first && FrameAddress(Resolve(instruction.Operands[first], instruction, context)) is { } write
                    && write >= start && write < start + size) return false;
            }
            if (instruction.Destination is LocalVariable slot && FrameSlots.OffsetOf(slot) is { } at
                && at >= start && at < start + size && instruction.MemoryAccessSize <= 0) return false;
        }
        return true;
    }
}
