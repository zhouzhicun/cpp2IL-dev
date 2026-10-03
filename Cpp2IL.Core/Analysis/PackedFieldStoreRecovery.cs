using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>A native scalar transfer can initialize several adjacent fields. Its register bank is not a field type.</summary>
internal static class PackedFieldStoreRecovery
{
    private sealed record Part(FieldAnalysisContext Field, (FieldAnalysisContext Field, int Offset)[] Parents, long Offset, int Size, int FieldOffset);

    public static bool Run(MethodAnalysisContext method)
    {
        if (!method.AppContext.Binary.IsLittleEndian) return false;
        MatchContext? context = null;
        HashSet<LocalVariable>? addressing = null;
        var changed = false;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var store in block.Instructions.ToArray())
        {
            if (store is not { OpCode: OpCode.Move, AggregateStoreSize: 0, Operands: [var destination, var source] }) continue;
            // A previous metadata pass may already have named the enclosing field
            // while the source bits were still untyped. Its native width continues
            // to describe a partial write, not an assignment of that whole field.
            IOperand? storeLocation = destination switch
            {
                MemoryOperand rawMemory => rawMemory,
                FieldReference field => new MemoryOperand(field.Local, addend: field.Offset),
                // A frame SSA cell may already name the complete aggregate because
                // its address was typed earlier. A native word store at its base
                // still replaces only that word, not the whole managed value.
                LocalVariable { Type.IsValueType: true } frame
                    when FrameSlots.OffsetOf(frame) != null && !ScalarMemoryRecovery.IsScalar(frame.Type)
                        && frame.Type is not WrappedTypeAnalysisContext
                        && TypeSizes.SizeAndAlignment(frame.Type, method.AppContext.Binary.PointerSizeBytes) is { } extent
                        && store.MemoryAccessSize > 0 && store.MemoryAccessSize < extent.Size
                    => new MemoryOperand(frame),
                _ => null
            };
            if (storeLocation is not MemoryOperand { Base: LocalVariable { Type: { } owner } receiver, Index: null, Scale: 0 } memory
                || StoreAccess(store) is not { Ordered: false, Signed: false } native
                || native.ByteCount is not (2 or 4 or 8) || native.RegisterWidth != (native.ByteCount <= 4 ? 32 : 64)
                || native.ByteCount == 2 && native.Floating
                || store.MemoryAccessSize != native.ByteCount || memory.Addend < 0 || memory.Addend > int.MaxValue - native.ByteCount)
                continue;
            // Static storage is a separate block for exactly one declaring type. It is neither
            // an object instance nor the per-thread block, whose offsets carry a different tag.
            if (owner is ThreadStaticFieldStorageTypeAnalysisContext) continue;
            var staticStorage = owner is StaticFieldStorageTypeAnalysisContext;
            if (owner is StaticFieldStorageTypeAnalysisContext storage) owner = storage.OwnerType;
            if (owner is ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
            {
                owner = ((WrappedTypeAnalysisContext)owner).ElementType;
                // A ref to a reference is a slot containing an object reference, not the object's
                // field storage. Only value-type pointees can be addressed directly this way.
                if (!owner.IsValueType) continue;
            }
            var parts = Layout(owner, memory.Addend, native.ByteCount, method.AppContext.Binary.PointerSizeBytes, staticStorage);
            if (parts == null) continue;
            if (source is LocalVariable)
            {
                context ??= new MatchContext(method);
                addressing ??= InferenceContext.Build(method).Addressing;
                source = ProvenSource(source, block, store, native.RegisterWidth, context, addressing) ?? source;
            }
            var sourceSteps = new List<Instruction>();
            if (!SourceBits(source, native, out var constant, out var sourceType))
            {
                // A by-value struct parameter may arrive in the same X register
                // as two scalar fields. Snapshot its exact low lane before writing
                // the receiver; never interpret a value-type this pointer as bits.
                if (source is not LocalVariable { IsThis: false, Type.IsValueType: true } aggregate
                    || aggregate.Type is WrappedTypeAnalysisContext || native.Floating
                    // An unresolved vector helper returns a placeholder Object. A later
                    // store may have guessed an aggregate type for its result; that is
                    // not proof of a complete managed value with readable fields.
                    || context?.Definition(aggregate) is { IsCall: true, Operands: [MethodAnalysisContext producer, ..] }
                        && LocalVariables.IsInjectedHelper(producer) && producer.ReturnType.FullName == "System.Object"
                    || !PackedIntegralLoadRecovery.TryCapture(method, aggregate, 0, native.ByteCount, store.Address,
                        out var packed, out sourceSteps, true)) continue;
                source = packed!;
                if (!SourceBits(source, native, out constant, out sourceType)) continue;
            }
            // Arbitrary bytes do not prove a canonical managed Boolean representation.
            if (parts.Any(p => p.Field.FieldType.FullName == "System.Boolean"
                && (constant == null || ((constant.Value >> (int)((p.Offset - memory.Addend) * 8)) & 255) > 1))) continue;

            var types = method.AppContext.SystemTypes;
            var integer = native.RegisterWidth == 32 ? types.SystemInt32Type : types.SystemInt64Type;
            var instructions = new List<Instruction>(sourceSteps);
            var locals = new List<LocalVariable>();
            var names = new HashSet<string>(method.Locals.Select(l => l.Name).Concat(method.Parameters.Select(p => p.ParameterName)));
            LocalVariable Temp(TypeAnalysisContext type)
            {
                var index = method.Locals.Count + locals.Count;
                string name;
                do name = "FIELD_BITS_" + index++; while (!names.Add(name));
                var result = new LocalVariable(name, new Register(null, name), type);
                locals.Add(result);return result;
            }
            void Add(OpCode op, params List<IOperand> operands) => instructions.Add(new(-1, op, operands) { Address = store.Address });
            // Snapshot once, before writing any of the fields. Never numerically convert FP bits.
            IOperand bits;
            if (constant is { } raw) bits = new Immediate(unchecked((long)raw));
            else
            {
                bits = Temp(integer);
                if (sourceType!.FullName is "System.Single" or "System.Double") Add(OpCode.BitCast, bits, integer, source, sourceType);
                else Add(OpCode.Convert, bits, integer, source, sourceType);
            }
            foreach (var part in parts)
            {
                var shift = (int)((part.Offset - memory.Addend) * 8);
                var fieldType = part.Field.FieldType;
                var representation = fieldType.IsEnumType ? fieldType.EnumUnderlyingType! : fieldType;
                IOperand value;
                if (constant is { } rawBits)
                {
                    var slice = (rawBits >> shift) & ((1UL << (part.Size * 8)) - 1);
                    value = representation.FullName switch
                    {
                        "System.SByte" => new Immediate(unchecked((sbyte)slice)),
                        "System.Int16" => new Immediate(unchecked((short)slice)),
                        "System.Int32" => new Immediate(unchecked((int)slice)),
                        _ => new Immediate((long)slice),
                    };
                    if (fieldType.FullName == "System.Single")
                    {
                        // Keep an explicit reinterpretation through C# export too: a NaN literal
                        // can lose its payload when the decompiler prints float.NaN.
                        value = Temp(fieldType);
                        Add(OpCode.BitCast, value, fieldType, new Immediate(unchecked((int)slice)), types.SystemInt32Type);
                    }
                }
                else
                {
                    IOperand shifted = bits;
                    if (shift > 0)
                    {
                        shifted = Temp(integer);Add(OpCode.ShiftRightUnsigned, shifted, bits, new Immediate(shift));
                        instructions[instructions.Count - 1].IntegerShiftWidth = native.RegisterWidth;
                    }
                    var scalar = fieldType.FullName == "System.Single" ? types.SystemInt32Type : representation;
                    value = Temp(scalar);Add(OpCode.Convert, value, scalar, shifted, integer);
                    if (fieldType.FullName == "System.Single")
                    {
                        var floating = Temp(fieldType);Add(OpCode.BitCast, floating, fieldType, value, scalar);value = floating;
                    }
                }
                var fieldReceiver = receiver;
                foreach (var parent in part.Parents)
                {
                    var address = Temp(new ByRefTypeAnalysisContext(parent.Field.FieldType));
                    Add(OpCode.Move, address, new AddressOf(new FieldReference(parent.Field, fieldReceiver, parent.Offset)));
                    fieldReceiver = address;
                }
                Add(OpCode.Move, new FieldReference(part.Field, fieldReceiver, part.FieldOffset), value);
                // Each replacement is now an exact scalar field store, with its own representation.
                var write = instructions[instructions.Count - 1];
                write.MemoryAccessSize = part.Size;
                write.NativeMemoryAccess = new(part.Size, 32, false, fieldType.FullName == "System.Single", false);
            }
            method.Locals.AddRange(locals);
            var position = block.Instructions.IndexOf(store);
            block.Instructions.RemoveAt(position);block.Instructions.InsertRange(position, instructions);
            foreach (var branch in method.ControlFlowGraph.Instructions.Where(i => i.OpCode is OpCode.Jump or OpCode.ConditionalJump))
                if (ReferenceEquals(branch.Operands[0], store)) branch.SetOperand(0, instructions[0]);
            changed = true;
        }
        return changed;
    }

    private static NativeMemoryAccess? StoreAccess(Instruction store)
    {
        if (store.NativeMemoryAccess != null) return store.NativeMemoryAccess;
        // The lifter splits a Q store into 64-bit slices. Each slice still writes
        // all eight bytes; resolving only its first scalar field discards the rest.
        // Retain strict provenance and range checks rather than treating every
        // untyped memory operation as a scalar integer transfer.
        if (store.NativeMemoryLane is { TransferByteCount: 16 or 32, ByteCount: 8, Ordered: false } lane
            && store.MemoryAccessSize == 8 && lane.Offset >= 0 && lane.Offset % 8 == 0
            && lane.Offset + lane.ByteCount <= lane.TransferByteCount)
            return new NativeMemoryAccess(8, 64, false, false, false);
        return null;
    }

    private static IOperand? ProvenSource(IOperand value, Block block, Instruction before, int width,
        MatchContext context, HashSet<LocalVariable> addressing)
    {
        var seen = new HashSet<LocalVariable>();
        var position = block.Instructions.IndexOf(before);
        while (value is LocalVariable local)
        {
            // A W-register definition zeroes the high half of X. For a constant
            // producer, preserve that full 64-bit value before a first-field
            // inference mistakes it for just the low float/int field.
            if (width == 64 && !addressing.Contains(local) && !context.MultiplyDefined.Contains(local)
                && context.Definitions.TryGetValue(local, out var wordDefinition)
                && context.HomeBlock.TryGetValue(wordDefinition, out var wordHome) && ReferenceEquals(wordHome, block)
                && wordDefinition is { OpCode: OpCode.Move, IntegerMoveWidth: 32, MemoryAccessSize: 0,
                    Operands: [_, Immediate word] })
            {
                var wordAt = block.Instructions.IndexOf(wordDefinition);
                if (wordAt >= 0 && wordAt < position && !block.Instructions.Skip(wordAt + 1).Take(position - wordAt - 1)
                    .Any(i => i.IsCall || i.OpCode is OpCode.IndirectCall or OpCode.Newobj or OpCode.NewArr or OpCode.ConstructObject or OpCode.Box))
                    return new Immediate(unchecked((uint)word.Value));
            }
            if (local.Type is { } type && (width == 32
                ? type.FullName is not ("System.Int32" or "System.UInt32" or "System.Single")
                : type.FullName is not ("System.Int64" or "System.UInt64" or "System.Double"))) return null;
            if (seen.Count >= 8 || !seen.Add(local) || addressing.Contains(local) || context.MultiplyDefined.Contains(local)) return null;
            // A scalar parameter is also ground truth. An untyped temporary copied from it can
            // carry the same bits before the general type fixpoint reaches that temporary.
            // Preserve the snapshot only across the same unique, width-preserving copy chain
            // used below for constants; address escape or an intervening call still rejects it.
            if (context.Method.ParameterLocals.Contains(local))
                return seen.Count > 1 && local.Type != null && !context.Definitions.ContainsKey(local) ? local : null;
            if (!context.Definitions.TryGetValue(local, out var definition)
                || !context.HomeBlock.TryGetValue(definition, out var home) || !ReferenceEquals(home, block)
                || definition is not { OpCode: OpCode.Move, Operands: [_, var source] }
                || definition.IntegerMoveWidth != 0 && definition.IntegerMoveWidth != width) return null;
            var at = block.Instructions.IndexOf(definition);
            if (at < 0 || at >= position) return null;
            // Do not turn a pre-call register constant into proof about an ABI-clobbered register.
            for (var i = at + 1; i < position; i++)
                if (block.Instructions[i].IsCall || block.Instructions[i].OpCode is OpCode.IndirectCall
                    or OpCode.Newobj or OpCode.NewArr or OpCode.ConstructObject or OpCode.Box) return null;
            if (definition.NativeMemoryAccess is { } native)
            {
                if (native.Ordered || native.RegisterWidth != width || native.ByteCount * 8 != width
                    || definition.MemoryAccessSize != native.ByteCount) return null;
            }
            else if (definition.MemoryAccessSize != 0
                && (StoreAccess(definition) is not { } laneAccess || laneAccess.RegisterWidth != width
                    || laneAccess.ByteCount * 8 != width)) return null;
            position = at;value = source;
        }
        return value is Immediate or FloatLiteral or DoubleLiteral ? value : null;
    }

    private static bool SourceBits(IOperand source, NativeMemoryAccess access, out ulong? constant, out TypeAnalysisContext? type)
    {
        constant = null;type = null;
        switch (source)
        {
            case Immediate immediate: constant = unchecked((ulong)immediate.Value);return true;
            case FloatLiteral f when access.RegisterWidth == 32:
                constant = BitConverter.ToUInt32(BitConverter.GetBytes(f.Value), 0);return true;
            case DoubleLiteral d when access.ByteCount == 8:
                constant = unchecked((ulong)BitConverter.DoubleToInt64Bits(d.Value));return true;
            case LocalVariable { Type: { } sourceType }:
                type = sourceType;
                return access.RegisterWidth == 32
                    ? sourceType.FullName is "System.Int32" or "System.UInt32" or "System.Single"
                    : sourceType.FullName is "System.Int64" or "System.UInt64" or "System.Double";
            default: return false;
        }
    }

    private static List<Part>? Layout(TypeAnalysisContext owner, long start, int width, int pointerSize, bool staticStorage)
    {
        if (owner is WrappedTypeAnalysisContext or GenericParameterTypeAnalysisContext || ScalarMemoryRecovery.IsScalar(owner)) return null;
        var result = new List<Part>();
        var seen = new HashSet<TypeAnalysisContext>();
        bool Collect(TypeAnalysisContext current, long origin, (FieldAnalysisContext Field, int Offset)[] parents, bool statics)
        {
            if (parents.Length >= 8 || !seen.Add(current) || current.HasAnyGenericParameters()) return false;
            try
            {
                var index = TypeMemoryLayoutIndex.GetOrCreate(current.AppContext).GetLayout(current, pointerSize);
                var fields = statics ? index.StaticFields.Where(f => ReferenceEquals(f.Field.DeclaringType, current)) : index.InstanceFields;
                var definition = current is GenericInstanceTypeAnalysisContext generic ? generic.GenericType : current;
                if ((definition.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout)
                {
                    if (statics || ScalarAliasLayout.Read(current, pointerSize) is not { } aliases) return false;
                    var canonical = aliases.Select(f => f.Field).ToHashSet();
                    fields = fields.Where(f => canonical.Contains(f.Field));
                }
                foreach (var layout in fields)
                {
                    var field = layout.Field;
                    if (statics && field.Offset < -1) continue;
                    if (layout.Offset is not (>= 0 and <= int.MaxValue) || layout.Size is not > 0) return false;
                    var relative = (int)layout.Offset.Value;
                    var absolute = origin + relative;
                    if (absolute >= start + width || absolute + layout.Size.Value <= start) continue;
                    var representation = layout.FieldType.IsEnumType ? layout.FieldType.EnumUnderlyingType : layout.FieldType;
                    if (representation?.FullName is "System.Boolean" or "System.Byte" or "System.SByte" or "System.Char"
                        or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Single")
                    {
                        if (absolute < start || absolute + layout.Size.Value > start + width) return false;
                        result.Add(new(field, parents, absolute, (int)layout.Size.Value, relative));
                    }
                    else if (!layout.FieldType.IsValueType || ScalarMemoryRecovery.IsScalar(layout.FieldType)
                        || !Collect(layout.FieldType, absolute, [.. parents, (field, relative)], false)) return false;
                }
                return true;
            }
            finally { seen.Remove(current); }
        }
        // A subrange of an embedded value may span several primitive leaves. Prove the entire
        // written range (including overlaps and padding), then address each leaf in its original owner.
        if (!Collect(owner, 0, [], staticStorage)) return null;
        if (result.Count < 2) return null;
        result.Sort((a, b) => a.Offset.CompareTo(b.Offset));
        var offset = start;
        foreach (var part in result)
        {
            if (part.Offset != offset) return null;
            offset += part.Size;
        }
        return offset == start + width ? result : null;
    }
}
