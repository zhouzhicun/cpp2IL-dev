using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Complete native stores from immutable typed value snapshots, after field and SSA recovery.</summary>
internal static class AggregateLaneStoreRecovery
{
    private readonly record struct Piece(LocalVariable Value, long Offset, int Width);

    internal static bool Run(MethodAnalysisContext method, IReadOnlyDictionary<Instruction, AggregateArrayLoadRecovery.Piece>? arrayReads = null)
    {
        var cfg = method.ControlFlowGraph!;
        if (!cfg.Instructions.Any(i => i.OpCode == OpCode.Move && i.MemoryAccessSize > 0)) return false;
        var context = new MatchContext(method);var changed = false;
        foreach (var block in cfg.Blocks)
        for (var at = 0; at < block.Instructions.Count; at++)
        {
            var first = block.Instructions[at];
            LocalVariable? source = null;IOperand? destination = null;long size = 0;
            var covered = new SortedDictionary<long, int>();var stores = new List<Instruction>();
            for (var next = at; next < block.Instructions.Count; next++)
            {
                var store = block.Instructions[next];
                if (store.OpCode == OpCode.Nop) continue;
                if (store is not { OpCode: OpCode.Move, MemoryAccessSize: > 0, Operands: [var target, var value] }
                    || !Ordinary(store, store.MemoryAccessSize)
                    || Origin(value, store.MemoryAccessSize, first, context, false, 0, arrayReads) is not { } piece) break;
                IOperand? candidate = target switch
                {
                    MemoryOperand memory => new MemoryOperand(memory.Base, memory.Index, memory.Addend - piece.Offset, memory.Scale),
                    LocalVariable { Type.IsValueType: true } local when piece.Offset == 0 => local,
                    FieldReference field when field.Local.Type is { IsValueType: true } && field.Offset == piece.Offset
                        && KnownField(field, method.AppContext.Binary.PointerSizeBytes) => field.Local,
                    FieldReference field when field.Local.Type is ByRefTypeAnalysisContext reference
                        && reference.ElementType.IsValueType && field.Offset == piece.Offset
                        && Inference.ReferenceTypeConstraints.Same(reference.ElementType, piece.Value.Type)
                        && ArrayElementAddressRecovery.Stable(field.Local, context)
                        && KnownField(field, method.AppContext.Binary.PointerSizeBytes)
                        => new MemoryOperand(field.Local),
                    _ => null,
                };
                if (candidate == null || candidate is LocalVariable typed && typed.Type?.FullName != piece.Value.Type?.FullName
                    || source != null && !ReferenceEquals(source, piece.Value) || destination != null && !destination.Equals(candidate)) break;
                source = piece.Value;destination = candidate;
                size = NativeGenericValueSize.Get(method, source.Type!, method.AppContext.Binary.PointerSizeBytes);
                if (piece.Offset < 0 || piece.Offset > size - piece.Width
                    || covered.Any(p => p.Key < piece.Offset + piece.Width && piece.Offset < p.Key + p.Value)) break;
                covered[piece.Offset] = piece.Width;stores.Add(store);
                long end = 0;
                foreach (var (offset, width) in covered) { if (offset != end) break;end += width; }
                if (end != size) continue;
                // Prove the whole indirect destination is a valid element before merging potentially faulting
                // stores. Typed value-local destinations are already storage for the exact complete value.
                IOperand complete = destination;
                if (destination is MemoryOperand address)
                {
                    if (address is { Base: LocalVariable { Type: ByRefTypeAnalysisContext reference } receiver,
                            Index: null, Scale: 0, Addend: 0 }
                        && Inference.ReferenceTypeConstraints.Same(reference.ElementType, source.Type)
                        && ArrayElementAddressRecovery.Stable(receiver, context))
                    {
                        // A managed ref is storage for this complete value. Keep an
                        // indirect store; assigning the ref local would change its address.
                        complete = address;
                    }
                    else if (address is { Base: LocalVariable buffer, Index: null, Scale: 0, Addend: 0 }
                        && buffer.Register.Name == "RETURN_BUFFER_STORAGE" && method.Locals.Contains(buffer)
                        && buffer.Type?.FullName == source.Type?.FullName && buffer.Type?.FullName == method.ReturnType.FullName
                        && method.AppContext.InstructionSet.CallingConventionResolver?.NativeBodyReturnBuffer(method) != null)
                    {
                        complete = buffer;
                    }
                    else
                    {
                        if (AggregateArrayStoreRecovery.TryAccess(address, source, size, first, context) is not { } access) break;
                        complete = AggregateArrayStoreRecovery.ManagedIndex(access, store, context);
                    }
                }
                // Field recovery may already have turned the destination into the hidden
                // storage local. Both raw-memory and field paths need the same explicit use.
                if (complete is LocalVariable returned && returned.Register.Name == "RETURN_BUFFER_STORAGE"
                    && method.Locals.Contains(returned) && returned.Type?.FullName == method.ReturnType.FullName
                    && method.AppContext.InstructionSet.CallingConventionResolver?.NativeBodyReturnBuffer(method) != null)
                    foreach (var exit in cfg.Instructions.Where(i => i.OpCode == OpCode.Return))
                    { exit.SetOperands(returned); context.Rewrote(exit); }
                foreach (var removed in stores.SkipLast(1)) { removed.OpCode = OpCode.Nop;removed.SetOperands(); context.Rewrote(removed); }
                store.SetOperands(complete, source);store.MemoryAccessSize = 0;store.NativeMemoryAccess = null;store.AggregateStoreSize = size;
                context.Rewrote(store);
                changed = true;at = block.Instructions.IndexOf(store);break;
            }
        }
        return changed;
    }

    private static bool Ordinary(Instruction instruction, int width)
        => instruction.NativeMemoryAccess is not { Ordered: true }
            && (instruction.NativeMemoryAccess is not { } native || native.ByteCount == width);

    private static bool KnownField(FieldReference field, int pointerSize)
        => GenericInstanceFieldLayout.Layout(field.Local.Type is ByRefTypeAnalysisContext reference ? reference.ElementType : field.Local.Type!, pointerSize)
            .Any(f => f.Offset == field.Offset && f.Field.Name == field.Field.Name && f.Type.FullName == field.Field.FieldType.FullName);

    private static Piece? Origin(IOperand operand, int width, Instruction firstStore, MatchContext context, bool nativeRead, int depth,
        IReadOnlyDictionary<Instruction, AggregateArrayLoadRecovery.Piece>? arrayReads)
    {
        if (depth > 12) return null;
        if (operand is LocalVariable local)
        {
            if (!ArrayElementAddressRecovery.Stable(local, context)) return null;
            Instruction? definition;
            if (arrayReads != null && FrameSlots.OffsetOf(local) is { } offset)
            {
                definition = FrameValueArgumentCopyRecovery.ReachingStore(offset, width, firstStore, context, []);
                if (definition is not { Operands: [LocalVariable frame, _] } || FrameSlots.OffsetOf(frame) != offset
                    || definition.MemoryAccessSize != width) return null;
            }
            else if (!context.Definitions.TryGetValue(local, out definition) || !context.Dominates(definition, firstStore)) return null;
            if (WholeValue(local, context)) return new(local, 0, width);
            if (definition is not { OpCode: OpCode.Move, Operands: [_, var copied] }
                || definition.MemoryAccessSize != 0 && definition.MemoryAccessSize != width
                || definition.MemoryAccessSize == 0 && definition.IntegerMoveWidth != 0 && definition.IntegerMoveWidth < width * 8
                || definition.IntegerToFloatBitMoveWidth != 0 && definition.IntegerToFloatBitMoveWidth < width * 8
                || !Ordinary(definition, width)) return null;
            if (arrayReads != null && arrayReads.TryGetValue(definition, out var piece))
                return piece.Width == width ? new(piece.Value, piece.Offset, width) : null;
            return Origin(copied, width, definition, context, nativeRead || definition.MemoryAccessSize == width, depth + 1, arrayReads);
        }
        if (operand is not FieldReference field || !WholeValue(field.Local, context)
            || !context.Definitions.TryGetValue(field.Local, out var owner) || !context.Dominates(owner, firstStore)) return null;
        var pointerSize = context.Method.AppContext.Binary.PointerSizeBytes;
        var layout = GenericInstanceFieldLayout.Layout(field.Local.Type!, pointerSize)
            .FirstOrDefault(f => f.Offset == field.Offset && f.Field.Name == field.Field.Name && f.Type.FullName == field.Field.FieldType.FullName);
        // A native lane can include padding or more than the named first field. Without its original read
        // width, a scalar field expression only proves the bytes of that field itself.
        if (layout.Field == null || !nativeRead && TypeSizes.SizeAndAlignment(layout.Type, pointerSize)?.Size != width) return null;
        return new(field.Local, field.Offset, width);
    }

    private static bool WholeValue(LocalVariable local, MatchContext context)
    {
        if (local.Type is not { IsValueType: true } type || !ArrayElementAddressRecovery.Stable(local, context)
            || ScalarMemoryRecovery.IsScalar(type)
            || TypeSizes.UnboxedSize(type, context.Method.AppContext.Binary.PointerSizeBytes) is not (> 0 and <= 4096 and var size)
            || !context.Definitions.TryGetValue(local, out var definition) || definition.AggregateStoreSize != size
            || definition.OpCode != OpCode.Move) return false;
        // A nested field address also exposes the owning value, although the SSA local itself was not taken.
        foreach (var reader in context.DistinctReaders(local))
        foreach (var operand in reader.Operands)
            if (operand is AddressOf { Target: FieldReference field } && ReferenceEquals(field.Local, local)
                || operand is MemoryOperand memory && (ReferenceEquals(memory.Base, local) || ReferenceEquals(memory.Index, local))) return false;
        return true;
    }
}
