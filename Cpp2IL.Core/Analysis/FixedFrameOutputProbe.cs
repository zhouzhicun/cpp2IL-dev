using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.DataFlow;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>A native-void output call and all complete observations of its private fixed frame result.
/// Proofs are collected against one graph snapshot; physical offsets never become global SSA aliases.</summary>
internal static class FixedFrameOutputProbe
{
    internal sealed record Output(long Start, int Width, TypeAnalysisContext Type, MethodAnalysisContext Target);
    internal sealed record Result(IReadOnlyList<Instruction> Reads);

    // An open reference class/array still has a pointer-sized result. An unconstrained T or
    // an open value layout does not. In particular, one LDR X is not a whole 64-bit struct.
    internal static Output? Describe(IOperand pointer, MethodAnalysisContext target, Instruction call, MatchContext context)
    {
        var type = target.ReturnType;
        if (type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
            || RuntimeInvokerRecovery.Resolve(pointer, call, context) is not AddressOf { Target: LocalVariable frame }
            || FrameSlots.OffsetOf(frame) is not { } start
            || TypeSizes.SizeAndAlignment(type, 8) is not { Size: > 0 and <= int.MaxValue } layout
            || start > long.MaxValue - layout.Size) return null;
        return new(start, (int)layout.Size, type, target);
    }

    internal static Result? Probe(Instruction producer, Output output, MatchContext context,
        IReadOnlyDictionary<Instruction, Output> outputs, FrameMemoryFlow memory)
    {
        if (!PrivateAddresses(producer, output, context, outputs, memory)) return null;
        var reachable = ReachableAfter(producer, context);
        var reads = new List<Instruction>();
        foreach (var instruction in reachable)
        {
            if (instruction.OpCode == OpCode.Nop || ReferenceEquals(instruction, producer)) continue;
            var operandCount = outputs.ContainsKey(instruction) ? Math.Min(7, instruction.Operands.Count) : instruction.Operands.Count;
            for (var index = 0; index < operandCount; index++)
            {
                if (index == (instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0)
                    && instruction.Destination is LocalVariable
                    && ReferenceEquals(instruction.Operands[index], instruction.Destination)) continue;
                var operand = instruction.Operands[index];
                if (operand is AddressOf) continue; // Address observations were checked separately, including escapes.
                if (operand is ArrayAccess array && OperandLocals.Read(array.Index).Any(l => FrameSlots.OffsetOf(l) is { } at
                    && Overlaps(at, l.Type is { } t ? TypeSizes.SizeAndAlignment(t, 8)?.Size ?? 0 : 0, output.Start, output.Width))) return null;
                if (index == 0 && instruction.OpCode == OpCode.Move
                    && (operand is FieldReference { Local.Type.IsValueType: true }
                        || operand is MemoryOperand { Index: null, Scale: 0, Base: not null } written
                            && (RuntimeInvokerRecovery.Resolve(written.Base, instruction, context) is AddressOf
                                || written.Base is LocalVariable { Type.IsValueType: true } valueBase
                                    && !ScalarMemoryRecovery.IsScalar(valueBase.Type!)))) continue;
                if (ReadRange(operand, instruction, context) is not { } range)
                {
                    // A field/array/phi view of the frame needs a separate typed projection proof.
                    if (OperandLocals.Read(operand).Any(l => FrameSlots.OffsetOf(l) is { } at
                        && Overlaps(at, l.Type is { } t ? TypeSizes.SizeAndAlignment(t, 8)?.Size ?? 0 : 0,
                            output.Start, output.Width))) return null;
                    continue;
                }
                if (!Overlaps(range.Start, range.Width, output.Start, output.Width)) continue;
                var writer = memory.ReachingStore(range.Start, range.Width, instruction);
                if (writer == null) return null; // Includes partially overwritten or mixed-path observations.
                if (!ReferenceEquals(writer, producer)) continue;
                if (range.Start != output.Start || range.Width != output.Width
                    || !context.Dominates(producer, instruction) || !WholeRead(instruction, output)
                    || index != 1 || !(operand is LocalVariable
                        || operand is MemoryOperand { Base: not null } memorySource
                            && RuntimeInvokerRecovery.Resolve(memorySource.Base, instruction, context) is AddressOf { Target: LocalVariable })
                    || instruction.Destination is not LocalVariable destination
                    || FrameSlots.OffsetOf(destination) != null || context.MultiplyDefined.Contains(destination)) return null;
                reads.Add(instruction);
            }
        }
        return reads.Count == 0 ? null : new(reads.Distinct().ToArray());
    }

    private static bool WholeRead(Instruction read, Output output)
    {
        if (read is not { OpCode: OpCode.Move, Operands.Count: 2, NativeMemoryLane: null,
                ImplicitDefinition: null, AggregateStoreSize: 0, IntegerToFloatBitMoveWidth: 0, SimdMoveWidth: 0,
                NativeMemoryAccess: { Ordered: false } native }
            || read.AggregateFrameDefinitions is { Count: > 0 }
            || read.MemoryAccessSize != output.Width || native.ByteCount != output.Width) return false;
        if (!output.Type.IsValueType)
            return output.Width == 8 && native is { RegisterWidth: 64, Signed: false, Floating: false }
                && read.IntegerMoveWidth is 0 or 64 && read.FloatingMoveWidth == 0;
        if (!ScalarMemoryRecovery.IsScalar(output.Type)) return false;
        var type = output.Type.IsEnumType ? output.Type.EnumUnderlyingType : output.Type;
        var floating = type?.FullName is "System.Single" or "System.Double";
        var signed = output.Width < 4 && type?.FullName is "System.SByte" or "System.Int16";
        return native.Floating == floating && native.Signed == signed
            && native.RegisterWidth == Math.Max(32, output.Width * 8)
            && (floating ? read.IntegerMoveWidth == 0 && (read.FloatingMoveWidth == 0 || read.FloatingMoveWidth == native.RegisterWidth)
                : read.FloatingMoveWidth == 0 && (read.IntegerMoveWidth == 0 || read.IntegerMoveWidth == native.RegisterWidth));
    }

    private static (long Start, int Width)? ReadRange(IOperand operand, Instruction instruction, MatchContext context)
    {
        // A struct frame root can be the address view created by AddressOffsetFolding.
        // A scalar/reference frame root instead supplies the pointer used by the access;
        // even a store through it reads that pointer from the frame.
        if (operand is MemoryOperand { Index: null, Scale: 0, Base: LocalVariable baseLocal } raw
            && FrameSlots.OffsetOf(baseLocal) is { } baseOffset)
        {
            if (baseLocal.Type?.IsValueType == true && !ScalarMemoryRecovery.IsScalar(baseLocal.Type)
                && baseLocal.Type is not (PointerTypeAnalysisContext or ByRefTypeAnalysisContext)
                && !Overflows(baseOffset, raw.Addend))
                return (baseOffset + raw.Addend, instruction.MemoryAccessSize);
            return (baseOffset, baseLocal.Type is { } baseType && TypeSizes.SizeAndAlignment(baseType, 8)?.Size is > 0 and <= int.MaxValue and var size
                ? (int)size : 0);
        }
        long? start = operand switch
        {
            LocalVariable local => FrameSlots.OffsetOf(local),
            MemoryOperand { Index: null, Scale: 0, Base: not null } memory
                when RuntimeInvokerRecovery.Resolve(memory.Base, instruction, context) is AddressOf { Target: LocalVariable frame }
                    && FrameSlots.OffsetOf(frame) is { } at && !Overflows(at, memory.Addend) => at + memory.Addend,
            FieldReference field when FrameSlots.OffsetOf(field.Local) is { } at && !Overflows(at, field.Offset)
                => field.Local.Type?.IsValueType == true ? at + field.Offset : at,
            ArrayAccess array => FrameSlots.OffsetOf(array.Array),
            ArrayLength length => FrameSlots.OffsetOf(length.Array),
            _ => null
        };
        if (start == null) return null;
        var width = instruction.MemoryAccessSize;
        if (operand is FieldReference { Local.Type.IsValueType: false }) width = 8;
        if (operand is ArrayAccess or ArrayLength) width = 8;
        if (width <= 0 && operand is LocalVariable { Type: { } type })
            width = TypeSizes.SizeAndAlignment(type, 8)?.Size is > 0 and <= int.MaxValue and var size ? (int)size : 0;
        // Unknown widths are not evidence that a frame read is unrelated.
        return width > 0 && start <= long.MaxValue - width ? (start.Value, width) : (start.Value, 0);
    }

    private static bool PrivateAddresses(Instruction producer, Output output, MatchContext context,
        IReadOnlyDictionary<Instruction, Output> outputs, FrameMemoryFlow memory)
    {
        var aliases = new Queue<LocalVariable>(); var seen = new HashSet<LocalVariable>();
        var argumentPointers = new HashSet<Instruction>();
        foreach (var (call, described) in outputs)
        {
            if (described.Target.Parameters.Count == 0) continue;
            if (RuntimeInvokerRecovery.Resolve(call.Operands[5], call, context) is not AddressOf { Target: LocalVariable args }
                || FrameSlots.OffsetOf(args) is not { } start) return false;
            if (!ArgumentRange(producer, output, call, start, described.Target.Parameters.Count * 8L, context, memory)) return false;
            for (var index = 0; index < described.Target.Parameters.Count; index++)
            {
                var expected = described.Target.Parameters[index].ParameterType;
                if (!expected.IsValueType && expected is not ByRefTypeAnalysisContext) continue;
                if (start > long.MaxValue - index * 8L
                    || memory.ReachingStore(start + index * 8L, 8, call) is not
                        { OpCode: OpCode.Move, Operands: [_, var value] } store) return false;
                if (RuntimeInvokerRecovery.Resolve(value, store, context) is not AddressOf { Target: LocalVariable input }
                    || FrameSlots.OffsetOf(input) is not { } at) continue;
                var type = expected is ByRefTypeAnalysisContext byref ? byref.ElementType : expected;
                if (TypeSizes.SizeAndAlignment(type, 8) is not { Size: > 0 } layout
                    || !ArgumentRange(producer, output, call, at, layout.Size, context, memory)) return false;
                argumentPointers.Add(store);
            }
        }
        foreach (var instruction in context.Cfg.Instructions)
        {
            if (instruction.OpCode == OpCode.Nop) continue;
            var count = outputs.ContainsKey(instruction) ? Math.Min(7, instruction.Operands.Count) : instruction.Operands.Count;
            for (var index = 0; index < count; index++)
            {
                if (instruction.Operands[index] is not AddressOf address) continue;
                var range = address.Target switch
                {
                    LocalVariable frame when FrameSlots.OffsetOf(frame) is { } start => (Start: start, Width: 1L),
                    FieldReference field when FrameSlots.OffsetOf(field.Local) is { } start && !Overflows(start, field.Offset)
                        => (Start: start + field.Offset, Width: TypeSizes.SizeAndAlignment(field.Field.FieldType, 8)?.Size ?? 1),
                    _ => ((long Start, long Width)?)null
                };
                if (range == null) continue;
                // Do not let pointer arithmetic from another named frame cell manufacture an
                // untracked alias into this output. Such expressions need interval normalization.
                if (instruction.OpCode is OpCode.Add or OpCode.Subtract) return false;
                if (AllowedCallPointer(producer, instruction, index, output, context, outputs, memory)) continue;
                if (index == 1 && argumentPointers.Contains(instruction)) continue;
                if (index != 1 || !RuntimeInvokerRecovery.PlainPointerMove(instruction)
                    || instruction.Destination is not LocalVariable pointer || FrameSlots.OffsetOf(pointer) != null) return false;
                aliases.Enqueue(pointer);
            }
        }
        while (aliases.TryDequeue(out var alias))
        {
            if (!seen.Add(alias)) continue;
            if (context.MultiplyDefined.Contains(alias)) return false;
            foreach (var use in context.DistinctReaders(alias))
            {
                if (outputs.ContainsKey(use))
                {
                    for (var index = 0; index < Math.Min(7, use.Operands.Count); index++)
                        if (OperandLocals.Read(use.Operands[index]).Contains(alias)
                            && !AllowedCallPointer(producer, use, index, output, context, outputs, memory)) return false;
                    continue;
                }
                if (argumentPointers.Contains(use) && use.Operands.Count == 2
                    && ReferenceEquals(use.Operands[1], alias)) continue;
                if (RuntimeInvokerRecovery.PlainPointerMove(use) && use.Operands is [LocalVariable next, LocalVariable source]
                    && ReferenceEquals(source, alias) && FrameSlots.OffsetOf(next) == null)
                { aliases.Enqueue(next); continue; }
                if (use is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable basis, Index: null, Scale: 0 }] }
                    && ReferenceEquals(basis, alias) && ReadRange(use.Operands[1], use, context) != null) continue;
                return false;
            }
        }
        return true;
    }

    private static bool AllowedCallPointer(Instruction producer, Instruction call, int index, Output current, MatchContext context,
        IReadOnlyDictionary<Instruction, Output> outputs, FrameMemoryFlow memory)
    {
        if (!outputs.TryGetValue(call, out var output) || index is not (5 or 6)
            || RuntimeInvokerRecovery.Resolve(call.Operands[index], call, context) is not AddressOf { Target: LocalVariable frame }
            || FrameSlots.OffsetOf(frame) is not { } start) return false;
        if (index == 5) return ArgumentRange(producer, current, call, start,
            Math.Max(1L, output.Target.Parameters.Count * 8L), context, memory);
        return output.Start == current.Start && output.Width == current.Width
            || !Overlaps(output.Start, output.Width, current.Start, current.Width);
    }

    // An old result may have been read and its frame bytes reused for a later
    // invoker's arguments. Approve that particular lifetime only: every byte of
    // both the input and old result must have an ordinary, complete overwrite
    // after the producer, on every path to the later call. A call's own input
    // and output are never made disjoint by such a lifetime argument.
    private static bool ArgumentRange(Instruction producer, Output output, Instruction consumer, long start, long width,
        MatchContext context, FrameMemoryFlow memory)
        => !Overlaps(start, width, output.Start, output.Width)
            || !ReferenceEquals(producer, consumer) && context.Dominates(producer, consumer)
                && OverwrittenAfter(producer, consumer, start, width, context, memory)
                && OverwrittenAfter(producer, consumer, output.Start, output.Width, context, memory);

    private static bool OverwrittenAfter(Instruction producer, Instruction consumer, long start, long width,
        MatchContext context, FrameMemoryFlow memory)
    {
        if (width <= 0 || start > long.MaxValue - width) return false;
        var end = start + width;
        for (var cursor = start; cursor < end;)
        {
            // A parameter array can comprise several native stores. Query one
            // byte to find the writer, then advance by its proven whole range.
            if (memory.ReachingStore(cursor, 1, consumer) is not
                    { OpCode: OpCode.Move, Operands: [LocalVariable slot, _], NativeMemoryLane: null,
                        NativeMemoryAccess: { Ordered: false } } writer
                || ReferenceEquals(writer, producer) || !context.Dominates(producer, writer)
                || FrameSlots.OffsetOf(slot) is not { } writtenStart
                || memory.ProvenStoreWidth(writer, slot) is not (> 0 and var writtenWidth)
                || writtenStart > cursor || writtenStart > long.MaxValue - writtenWidth
                || writtenStart + writtenWidth <= cursor) return false;
            cursor = System.Math.Min(end, writtenStart + writtenWidth);
        }
        return true;
    }

    private static bool Overflows(long a, long b) => b > 0 ? a > long.MaxValue - b : b < 0 && a < long.MinValue - b;
    private static bool Overlaps(long a, long aSize, long b, long bSize)
        => aSize <= 0 || bSize <= 0 || a > long.MaxValue - aSize || b > long.MaxValue - bSize || a < b + bSize && b < a + aSize;

    private static HashSet<Instruction> ReachableAfter(Instruction producer, MatchContext context)
    {
        var block = context.HomeBlock[producer];
        var result = block.Instructions.Skip(block.Instructions.IndexOf(producer) + 1).ToHashSet();
        var seen = new HashSet<Block>(); var pending = new Queue<Block>(block.Successors);
        while (pending.TryDequeue(out var next))
            if (seen.Add(next))
            {
                result.UnionWith(next.Instructions);
                foreach (var successor in next.Successors) pending.Enqueue(successor);
            }
        return result;
    }
}
