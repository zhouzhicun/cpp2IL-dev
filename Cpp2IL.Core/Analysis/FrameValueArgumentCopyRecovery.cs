using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Lift complete native parameter-to-frame copy chains into a value snapshot at the original reads.</summary>
internal static class FrameValueArgumentCopyRecovery
{
    private sealed record Read(LocalVariable Parameter, Instruction Instruction, long Offset, int Width, bool ArraySnapshot = false);
    private sealed record FieldWrite(Instruction Instruction, List<(FieldAnalysisContext Field, long Offset)> Path);
    private sealed record ParameterStorage(HashSet<LocalVariable> Aliases, List<FieldWrite> Writes);

    internal static bool Run(MethodAnalysisContext method, IReadOnlyDictionary<Instruction, AggregateArrayLoadRecovery.Piece>? arrayReads = null)
    {
        var context = new MatchContext(method);
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var changed = false;
        foreach (var call in context.Cfg.Instructions.ToArray())
        {
            if (!call.HasSignatureArguments || call.Operands[0] is not MethodAnalysisContext target) continue;
            var first = (call.OpCode == OpCode.Call ? 2 : 1) + (target.IsStatic ? 0 : 1);
            for (var p = 0; p < target.Parameters.Count && first + p < call.Operands.Count; p++)
            {
                var type = target.Parameters[p].ParameterType;
                var size = TypeSizes.UnboxedSize(type, pointerSize);
                if (!type.IsValueType || type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                    || type.HasAnyGenericParameters() || size is <= 16 or > 4096 || Arm64HfaLayout.Get(type) != null) continue;
                if (TryPhiArgument(call, first + p, type, size, context, arrayReads))
                {
                    changed = true;
                    continue;
                }
                if (Address(call.Operands[first + p], call, context) is not { } start) continue;
                var reads = new List<Read>();
                long end = 0;
                while (end < size)
                {
                    var store = ReachingStore(start + end, 1, call, context, []);
                    if (store is not { OpCode: OpCode.Move, Operands: [LocalVariable slot, var source], MemoryAccessSize: > 0 }
                        || FrameSlots.OffsetOf(slot) != start + end || !Ordinary(store, store.MemoryAccessSize)
                        || store.MemoryAccessSize > size - end
                        || ReachingStore(start + end, store.MemoryAccessSize, call, context, []) != store
                        || Source(source, store.MemoryAccessSize, store, type, size, context, [], arrayReads) is not { } read
                        || read.Offset != end || reads.Count > 0 && read.Parameter != reads[0].Parameter) break;
                    reads.Add(read); end += store.MemoryAccessSize;
                }
                if (end != size || reads.Count == 0) continue;
                var block = context.HomeBlock[reads[0].Instruction];
                if (reads.Any(r => context.HomeBlock[r.Instruction] != block || !context.Dominates(r.Instruction, call))) continue;
                var ordered = reads.OrderBy(r => block.Instructions.IndexOf(r.Instruction)).ToArray();
                var firstRead = ordered[0].Instruction;
                var lastRead = ordered[^1].Instruction;
                if (reads.All(r => r.ArraySnapshot))
                {
                    call.SetOperand(first + p, ordered[0].Parameter); context.Rewrote(call);
                    changed = true;
                    continue;
                }
                // A single value snapshot is valid only if nothing can change the source between its lane reads.
                var interval = block.Instructions.Skip(block.Instructions.IndexOf(firstRead))
                    .Take(block.Instructions.IndexOf(lastRead) - block.Instructions.IndexOf(firstRead) + 1);
                if (interval.Any(i => i.OpCode != OpCode.Nop && (i.OpCode != OpCode.Move
                    || i.Operands[0] is not LocalVariable || i.NativeMemoryAccess is { Ordered: true }))
                    || ProveParameterStorage(ordered[0].Parameter, firstRead, type, context) is not { } storage) continue;

                // Native copies of an indirect value parameter carry its address, not an earlier value.
                // Make that storage identity explicit before creating a snapshot of the updated parameter.
                CanonicalizeStorage(ordered[0].Parameter, storage, context);

                var snapshot = new LocalVariable("valueSnapshot", new Register(null, "VALUECOPY"), type);
                method.Locals.Add(snapshot);
                var capture = new Instruction(-1, OpCode.Move, snapshot, ordered[0].Parameter)
                    { Address = firstRead.Address, AggregateStoreSize = size };
                context.InsertBefore(firstRead, capture);
                foreach (var read in reads) read.Instruction.ReadEffectsRepresentedBy = capture;
                call.SetOperand(first + p, snapshot); context.Rewrote(call);
                changed = true;
            }
        }
        return changed;
    }

    // A native indirect value argument can select different stack copies on incoming edges.
    // Prove every edge before committing a separate managed value phi; the original address phi
    // may still serve pointer consumers and must not be retyped or partially rewritten.
    private static bool TryPhiArgument(Instruction call, int argument, TypeAnalysisContext type, long size,
        MatchContext context, IReadOnlyDictionary<Instruction, AggregateArrayLoadRecovery.Piece>? pieces)
    {
        if (pieces == null || call.Operands[argument] is not LocalVariable local
            || context.MultiplyDefined.Contains(local) || !context.Definitions.TryGetValue(local, out var phi)
            || phi.OpCode != OpCode.Phi || !context.Dominates(phi, call)) return false;
        var merge = context.HomeBlock[phi];
        if (context.HomeBlock[call] != merge || phi.Operands.Count != merge.Predecessors.Count + 1
            || merge.Predecessors.Count < 2) return false;
        // Do not move a value read across a possible write/escape of the selected frame storage.
        foreach (var between in merge.Instructions.Take(merge.Instructions.IndexOf(call)))
            if (between.OpCode is not (OpCode.Nop or OpCode.Phi)
                && !(between is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    Operands: [LocalVariable destination, LocalVariable or Immediate] }
                    && FrameSlots.OffsetOf(destination) == null)) return false;
        var values = new List<IOperand>();
        for (var edge = 0; edge < merge.Predecessors.Count; edge++)
        {
            var predecessor = merge.Predecessors[edge];
            if (predecessor == merge || predecessor.Instructions.Count == 0) return false;
            var last = predecessor.Instructions[^1];
            if (Address(phi.Operands[edge + 1], last, context) is not { } start) return false;
            LocalVariable? value = null;
            long end = 0;
            while (end < size)
            {
                var store = context.FrameMemory.ReachingStoreAtExit(start + end, 1, predecessor);
                if (store is not { OpCode: OpCode.Move, Operands: [LocalVariable slot, var source], MemoryAccessSize: > 0 }
                    || FrameSlots.OffsetOf(slot) != start + end || !Ordinary(store, store.MemoryAccessSize)
                    || store.MemoryAccessSize > size - end
                    || context.FrameMemory.ReachingStoreAtExit(start + end, store.MemoryAccessSize, predecessor) != store
                    || Source(source, store.MemoryAccessSize, store, type, size, context, [], pieces) is not { ArraySnapshot: true } read
                    || read.Offset != end || value != null && value != read.Parameter
                    || !context.Dominates(read.Instruction, last)) return false;
                value = read.Parameter;
                end += store.MemoryAccessSize;
            }
            if (value == null) return false;
            values.Add(value);
        }
        var result = new LocalVariable("valueArgument", new Register(null, "VALUE_PHI_" + context.Method.Locals.Count), type);
        context.Method.Locals.Add(result);
        values.Insert(0, result);
        context.InsertBefore(phi, new Instruction(-1, OpCode.Phi, values) { Address = phi.Address });
        call.SetOperand(argument, result); context.Rewrote(call);
        return true;
    }

    private static long? Address(IOperand operand, Instruction use, MatchContext context)
    {
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local)
        {
            if (!seen.Add(local) || context.MultiplyDefined.Contains(local)
                || !context.Definitions.TryGetValue(local, out var definition) || !context.Dominates(definition, use)
                || definition is not { OpCode: OpCode.Move, AggregateStoreSize: 0, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    IntegerMoveWidth: 0 or 64, Operands: [_, var source] }) return null;
            operand = source; use = definition;
        }
        return operand is AddressOf { Target: LocalVariable slot } ? FrameSlots.OffsetOf(slot) : null;
    }

    private static Read? Source(IOperand operand, int width, Instruction use, TypeAnalysisContext type, long size,
        MatchContext context, HashSet<Instruction> visiting, IReadOnlyDictionary<Instruction, AggregateArrayLoadRecovery.Piece>? arrayReads)
    {
        if (visiting.Count >= 128 || operand is not LocalVariable local || context.MultiplyDefined.Contains(local)) return null;
        Instruction? definition;
        if (FrameSlots.OffsetOf(local) is { } offset)
        {
            definition = ReachingStore(offset, width, use, context, []);
            if (definition is not { Operands: [LocalVariable slot, _] } || FrameSlots.OffsetOf(slot) != offset
                || definition.MemoryAccessSize != width) return null;
        }
        else if (!context.Definitions.TryGetValue(local, out definition) || !context.Dominates(definition, use)) return null;
        if (!visiting.Add(definition) || definition is not { OpCode: OpCode.Move, Operands: [_, var source] }
            || definition.MemoryAccessSize != 0 && definition.MemoryAccessSize != width || !Ordinary(definition, width)) return null;
        if (definition.MemoryAccessSize == 0 && (definition.NativeMemoryAccess != null
            || definition.IntegerMoveWidth != 0 && definition.IntegerMoveWidth < width * 8
            || definition.IntegerToFloatBitMoveWidth != 0 && definition.IntegerToFloatBitMoveWidth < width * 8)) return null;
        if (arrayReads != null && arrayReads.TryGetValue(definition, out var piece))
            return piece.Width == width && piece.Value.Type!.FullName == type.FullName
                ? new(piece.Value, definition, piece.Offset, width, true) : null;
        if (source is MemoryOperand { Base: LocalVariable owner, Index: null, Scale: 0 } memory)
        {
            if (definition.MemoryAccessSize != width || memory.Addend < 0 || memory.Addend > size - width
                || Parameter(owner, definition, type, context) is not { } parameter) return null;
            return new(parameter, definition, memory.Addend, width);
        }
        return Source(source, width, definition, type, size, context, visiting, arrayReads);
    }

    private static LocalVariable? Parameter(LocalVariable local, Instruction use, TypeAnalysisContext type, MatchContext context)
    {
        var seen = new HashSet<LocalVariable>();
        while (context.Definitions.TryGetValue(local, out var definition))
        {
            if (!seen.Add(local) || context.MultiplyDefined.Contains(local) || FrameSlots.OffsetOf(local) != null
                || !context.Dominates(definition, use) || definition is not { OpCode: OpCode.Move, AggregateStoreSize: 0, MemoryAccessSize: 0,
                    NativeMemoryAccess: null, IntegerMoveWidth: 0 or 64, Operands: [_, LocalVariable source] }) return null;
            local = source; use = definition;
        }
        if (context.MultiplyDefined.Contains(local) || local.IsThis || local.IsMethodInfo
            || !context.Method.ParameterLocals.Contains(local) || local.Type?.FullName != type.FullName) return null;
        // ParameterLocals can omit an unused earlier argument. Resolve the signature by the ABI operand,
        // rather than treating its position in the shortened locals list as its parameter index.
        var method = context.Method; var first = method.IsStatic ? 0 : 1;
        for (var p = 0; p < method.Parameters.Count && p + first < method.ParameterOperands.Count; p++)
            if (method.ParameterOperands[p + first] is Register register && register.Number == local.Register.Number
                && Same(method.Parameters[p].ParameterType, type)) return local;
        return null;
    }

    // SSA versions alone do not prove frame memory: a narrower overlapping store or a later call
    // may have changed the bytes. Walk the native region on every predecessor and require agreement.
    internal static Instruction? ReachingStore(long start, int width, Instruction before, MatchContext context, HashSet<Block> visiting)
        => context.FrameMemory.ReachingStore(start, width, before);

    // Before the snapshot, permit exact scalar field writes only when native representation and
    // metadata identify their complete destination. Unknown writes and escapes still prevent recovery.
    private static ParameterStorage? ProveParameterStorage(LocalVariable parameter, Instruction snapshot,
        TypeAnalysisContext type, MatchContext context)
    {
        var ancestors = new HashSet<Block>(); var pending = new Stack<Block>(); pending.Push(context.HomeBlock[snapshot]);
        while (pending.Count != 0)
        {
            var block = pending.Pop(); if (!ancestors.Add(block)) continue;
            foreach (var previous in block.Predecessors) pending.Push(previous);
        }
        if (context.HomeBlock[snapshot].Successors.Any(ancestors.Contains)) return null;
        var aliases = new HashSet<LocalVariable> { parameter };
        bool added;
        do
        {
            added = false;
            foreach (var pair in context.Definitions)
                if (!context.MultiplyDefined.Contains(pair.Key) && FrameSlots.OffsetOf(pair.Key) == null
                    && pair.Value is { OpCode: OpCode.Move, AggregateStoreSize: 0, MemoryAccessSize: 0, NativeMemoryAccess: null,
                        IntegerMoveWidth: 0 or 64, Operands: [_, LocalVariable source] }
                    && aliases.Contains(source)
                    && (!context.Definitions.TryGetValue(source, out var origin) || context.Dominates(origin, pair.Value)))
                    added |= aliases.Add(pair.Key);
        } while (added);
        var writes = new List<FieldWrite>();
        foreach (var block in ancestors)
        foreach (var instruction in block.Instructions.Take(block == context.HomeBlock[snapshot] ? block.Instructions.IndexOf(snapshot) : block.Instructions.Count))
        {
            if (!MatchContext.ReadLocals(instruction).Any(aliases.Contains)) continue;
            if (MatchContext.ReadLocals(instruction).Any(local => aliases.Contains(local)
                && context.Definitions.TryGetValue(local, out var definition) && !context.Dominates(definition, instruction))) return null;
            if (instruction is { OpCode: OpCode.Move, AggregateStoreSize: 0, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    IntegerMoveWidth: 0 or 64, Operands: [LocalVariable destination, LocalVariable source] }
                && aliases.Contains(source) && aliases.Contains(destination)) continue;
            // An explicit managed value capture reads the parameter; its destination is independent
            // storage and must never join the native address aliases canonicalized below.
            if (instruction is { OpCode: OpCode.Move, AggregateStoreSize: > 0, MemoryAccessSize: 0,
                    NativeMemoryAccess: null, Operands: [LocalVariable capture, LocalVariable captured] }
                && captured == parameter && capture.Type is { } capturedType && Same(capturedType, type)
                && instruction.AggregateStoreSize == TypeSizes.UnboxedSize(type, context.Method.AppContext.Binary.PointerSizeBytes)) continue;
            if (instruction is { OpCode: OpCode.Move, MemoryAccessSize: > 0, Operands: [LocalVariable, MemoryOperand { Base: LocalVariable owner, Index: null, Scale: 0 }] }
                && aliases.Contains(owner) && Ordinary(instruction, instruction.MemoryAccessSize)) continue;
            if (instruction is { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable written, Index: null, Scale: 0 } memory, var value],
                    NativeMemoryAccess: { Ordered: false } native }
                && aliases.Contains(written) && instruction.MemoryAccessSize == native.ByteCount
                && native.ByteCount is 1 or 2 or 4 or 8
                && native.RegisterWidth == (native.ByteCount <= 4 ? 32 : 64)
                && RecursiveFieldAccess.Path(type, memory.Addend, native.ByteCount, context.Method.AppContext.Binary.PointerSizeBytes, 0) is { Count: > 0 } path)
            {
                var leaf = path[^1].Field.FieldType;
                if (leaf is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                    || leaf.IsValueType && !ScalarMemoryRecovery.IsScalar(leaf)
                    || native.Floating != (leaf.FullName is "System.Single" or "System.Double")
                    || value is not (LocalVariable or Immediate or FloatLiteral or DoubleLiteral)) return null;
                if (native.Floating && value is Immediate
                    || value is FloatLiteral && leaf.FullName != "System.Single"
                    || value is DoubleLiteral && leaf.FullName != "System.Double") return null;
                if (value is LocalVariable aliasValue && aliases.Contains(aliasValue)) return null; // native address bits are not a managed field value
                var sourceType = context.TypeOf(value);
                if (sourceType != null && leaf.IsValueType && !Same(sourceType, leaf)) return null;
                if (!leaf.IsValueType && value is not Immediate { Value: 0 }
                    && !CanStoreReference(sourceType, leaf)) return null;
                if (leaf.FullName == "System.Boolean" && value is not Immediate { Value: 0 or 1 }
                    && sourceType?.FullName != "System.Boolean") return null;
                writes.Add(new(instruction, path));
                continue;
            }
            return null;
        }
        return new(aliases, writes);
    }

    private static void CanonicalizeStorage(LocalVariable parameter, ParameterStorage storage, MatchContext context)
    {
        // Keep all surviving lane consumers attached to the same parameter storage, including reads
        // after a proved write. Copy cleanup must not freeze an address alias into an earlier T value.
        foreach (var instruction in context.Cfg.Instructions.ToArray())
        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            var operand = instruction.Operands[i];
            var owner = operand switch { MemoryOperand { Base: LocalVariable local } => local, FieldReference field => field.Local, _ => null };
            if (owner == null || owner == parameter || !storage.Aliases.Contains(owner)
                || !context.Definitions.TryGetValue(owner, out var definition) || !context.Dominates(definition, instruction)) continue;
            if (operand is MemoryOperand memory)
                instruction.SetOperand(i, new MemoryOperand(parameter, memory.Index, memory.Addend, memory.Scale));
            else if (operand is FieldReference field)
                instruction.SetOperand(i, new FieldReference(field.Field, parameter, field.Offset));
            context.Rewrote(instruction);
        }
        foreach (var write in storage.Writes)
        {
            var owner = parameter;
            for (var p = 0; p < write.Path.Count; p++)
            {
                var part = write.Path[p];
                var field = new FieldReference(part.Field, owner, checked((int)part.Offset));
                if (p == write.Path.Count - 1) write.Instruction.SetOperand(0, field);
                else
                {
                    var address = new LocalVariable("parameterMember", new Register(null, "PARAMETER_MEMBER_" + context.Method.Locals.Count),
                        new ByRefTypeAnalysisContext(part.Field.FieldType));
                    context.Method.Locals.Add(address);
                    context.InsertBefore(write.Instruction, new Instruction(-1, OpCode.Move, address, new AddressOf(field)));
                    owner = address;
                }
            }
            context.Rewrote(write.Instruction);
        }
    }

    private static bool Ordinary(Instruction instruction, int width) => instruction.NativeMemoryAccess is not { Ordered: true }
        && (instruction.NativeMemoryAccess is not { } native || native.ByteCount == width && native.RegisterWidth >= width * 8);
    private static bool CanStoreReference(TypeAnalysisContext? source, TypeAnalysisContext target)
    {
        if (source == null || source.IsValueType || source is ByRefTypeAnalysisContext or PointerTypeAnalysisContext) return false;
        var seen = new HashSet<TypeAnalysisContext>();
        for (var current = source; current != null && seen.Add(current); current = current.BaseType)
            if (Same(current, target)) return true;
        return false;
    }
    private static bool Same(TypeAnalysisContext a, TypeAnalysisContext b) => a.FullName == b.FullName
        && ReferenceEquals(a.DeclaringAssembly, b.DeclaringAssembly);
}
