using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// A native GP load can span several managed fields. Capture every byte in its
// proven range before field typing collapses the value to just its first member.
internal static class PackedIntegralLoadRecovery
{
    private sealed record Part(long Offset, int Size, List<(FieldAnalysisContext Field, long Offset)> Path);

    internal static bool Run(MethodAnalysisContext method)
    {
        var changed = false;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var load in block.Instructions.ToArray())
        {
            if (load.Operands is not [LocalVariable, var source]) continue;
            LocalVariable? owner = null; long offset = 0;
            if (source is LocalVariable local && local.Type?.IsValueType == true) owner = local;
            else if (source is MemoryOperand { Base: LocalVariable basis, Index: null, Scale: 0 } memory)
            { owner = basis; offset = memory.Addend; }
            else if (source is FieldReference field && (field.Local.Type is ByRefTypeAnalysisContext { ElementType.IsValueType: true }
                || field.Local.Type is { IsValueType: false } and not ByRefTypeAnalysisContext))
            { owner = field.Local; offset = field.Offset; }
            if (owner == null || !TryRewrite(method, load, owner, offset, out var inserted)) continue;
            block.Instructions.InsertRange(block.Instructions.IndexOf(load), inserted);
            changed = true;
        }
        return changed;
    }

    internal static bool TryRewrite(MethodAnalysisContext method, Instruction load, LocalVariable owner,
        long offset, out List<Instruction> inserted)
    {
        inserted = [];
        if (method.AppContext.Binary.PointerSizeBytes != 8 || !method.AppContext.Binary.IsLittleEndian
            || load is not { OpCode: OpCode.Move, AggregateStoreSize: 0, Operands: [LocalVariable result, _] }
            || Access(load) is not { ByteCount: 2 or 4 or 8, Signed: false, Ordered: false } native
            || FrameSlots.OffsetOf(result) != null || result.IsThis || method.ParameterLocals.Contains(result)
            || load.MemoryAccessSize != native.ByteCount || native.RegisterWidth != (native.ByteCount <= 4 ? 32 : 64)
            || load.NativeSimdOperation != null) return false;
        // SIMD slices also participate in complete aggregate-copy detectors. Do
        // not change their representation until every consumer is known to use
        // the raw lane; an aggregate copy/call still needs its original evidence.
        Patterns.MatchContext? useContext = null;
        if ((load.NativeMemoryLane != null || native.Floating)
            && !RawLaneUses(method, result, native.ByteCount, [], ref useContext)) return false;
        if (!TryCapture(method, owner, offset, native.ByteCount, load.Address, out var combined, out inserted)) return false;
        result.Type = native.RegisterWidth == 32 ? method.AppContext.SystemTypes.SystemUInt32Type : method.AppContext.SystemTypes.SystemUInt64Type;
        // Retain the original instruction and native access descriptor for offset/evidence audits.
        load.SetOperand(1, combined!);
        return true;
    }

    private static bool RawLaneUses(MethodAnalysisContext method, LocalVariable local, int width,
        HashSet<LocalVariable> seen, ref Patterns.MatchContext? context)
    {
        if (!seen.Add(local)) return true;
        if (seen.Count > 64) return false;
        var used = false;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (!Patterns.MatchContext.ReadLocals(instruction).Contains(local)) continue;
            used = true;
            if (instruction is { OpCode: OpCode.ExtractIntegerWord, Operands: [_, _, LocalVariable selected, Immediate { Value: 0 or 4 }] }
                && ReferenceEquals(selected, local)) continue;
            if (instruction is { OpCode: OpCode.PackIntegerPair }) continue;
            // A bounds-proved array word store consumes the captured bits, not a
            // whole aggregate. Its metadata proof also excludes padding, references
            // and partial fields before we replace the SIMD lane representation.
            if (instruction is { OpCode: OpCode.Move, Operands: [MemoryOperand, LocalVariable stored] }
                && ReferenceEquals(stored, local) && instruction.MemoryAccessSize == width
                && ArrayFieldStoreRecovery.CanStorePackedWord(instruction, context ??= new Patterns.MatchContext(method))) continue;
            // A proved complete word spill preserves all bits. Its later users can query
            // the frame-memory model; it is not an implicit aggregate argument in a register.
            if (instruction is { OpCode: OpCode.Move, AggregateStoreSize: 0, MemoryAccessSize: 8,
                    Operands: [LocalVariable frame, LocalVariable spilled] }
                && ReferenceEquals(spilled, local) && FrameSlots.OffsetOf(frame) != null
                && (frame.Type == null || frame.Type.FullName is "System.Int64" or "System.UInt64")
                && !method.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.Phi && i.Operands.Skip(1).Contains(frame))
                && (instruction.NativeMemoryAccess is { ByteCount: 8, RegisterWidth: 64, Ordered: false }
                    || instruction.NativeMemoryLane is { ByteCount: 8, TransferByteCount: 16 or 32, Ordered: false })) continue;
            if (instruction.IntegerArithmeticWidth is 32 or 64
                && instruction.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.And or OpCode.Or or OpCode.Xor
                && instruction.MemoryAccessSize == 0 && instruction.NativeMemoryAccess == null) continue;
            if (instruction.IntegerShiftWidth is 32 or 64
                && instruction.OpCode is OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                && instruction.MemoryAccessSize == 0 && instruction.NativeMemoryAccess == null) continue;
            if (instruction is { OpCode: OpCode.Return }
                && method.ReturnType.FullName is "System.Int64" or "System.UInt64") continue;
            if (instruction is { OpCode: OpCode.Move, AggregateStoreSize: 0, Operands: [LocalVariable target, LocalVariable input] }
                && ReferenceEquals(input, local) && RawLaneUses(method, target, width, seen, ref context)) continue;
            return false;
        }
        return used;
    }

    private static NativeMemoryAccess? Access(Instruction load)
    {
        if (load.NativeMemoryAccess != null) return load.NativeMemoryAccess;
        if (load.NativeMemoryLane is { TransferByteCount: 16 or 32, ByteCount: 8, Ordered: false } lane
            && lane.Offset >= 0 && lane.Offset % 8 == 0 && lane.Offset + 8 <= lane.TransferByteCount)
            return new(8, 64, false, false, false);
        return null;
    }

    internal static bool TryCapture(MethodAnalysisContext method, LocalVariable owner, long offset, int count,
        ulong address, out IOperand? combined, out List<Instruction> inserted, bool allowWhole = false)
    {
        inserted = []; combined = null;
        if (count is not (2 or 4 or 8) || offset < 0) return false;
        var type = owner.Type is ByRefTypeAnalysisContext byref ? byref.ElementType : owner.Type;
        List<Part>? parts;
        if (type is StaticFieldStorageTypeAnalysisContext storage && type is not ThreadStaticFieldStorageTypeAnalysisContext)
            parts = ObjectParts(storage.OwnerType, offset, count, true);
        else if (type is { IsValueType: false } and not WrappedTypeAnalysisContext
                 && type is not StaticFieldStorageTypeAnalysisContext)
            parts = ObjectParts(type, offset, count, false);
        else
        {
            if (type is not { IsValueType: true } || type.HasAnyGenericParameters() || type.IsEnumType
                || TypeSizes.UnboxedSize(type, 8) is not (> 0 and var size)
                || offset > size - count || !allowWhole && size <= count) return false;
            parts = Parts(type, offset, count);
        }
        if (parts is not { Count: > 1 }) return false;
        var types = method.AppContext.SystemTypes;
        LocalVariable Temp(TypeAnalysisContext temporaryType)
        {
            var local = new LocalVariable("loadBits", new Register(null, "LOAD_BITS_" + method.Locals.Count), temporaryType);
            method.Locals.Add(local); return local;
        }
        var steps = new List<Instruction>();
        void Add(OpCode op, params IOperand[] operands) => steps.Add(new(-1, op, [.. operands]) { Address = address });
        foreach (var part in parts)
        {
            var current = owner;
            foreach (var parent in part.Path.Take(part.Path.Count - 1))
            {
                var memberAddress = Temp(new ByRefTypeAnalysisContext(parent.Field.FieldType));
                Add(OpCode.Move, memberAddress, new AddressOf(new FieldReference(parent.Field, current, (int)parent.Offset)));
                current = memberAddress;
            }
            var leaf = part.Path[^1];
            var bits = Temp(types.SystemUInt64Type);
            IOperand scalar = new FieldReference(leaf.Field, current, (int)leaf.Offset);
            if (leaf.Field.FieldType.FullName is "System.Single" or "System.Double")
            {
                var wordType = part.Size == 4 ? types.SystemUInt32Type : types.SystemUInt64Type;
                var raw = Temp(wordType);
                Add(OpCode.BitCast, raw, wordType, scalar, leaf.Field.FieldType);
                scalar = raw;
            }
            Add(OpCode.Convert, bits, types.SystemUInt64Type, scalar);
            IOperand word = bits;
            if (part.Size < 8)
            {
                var masked = Temp(types.SystemUInt64Type);
                Add(OpCode.And, masked, word, new Immediate((1L << (part.Size * 8)) - 1));
                steps[^1].IntegerArithmeticWidth = 64; word = masked;
            }
            if (part.Offset != offset)
            {
                var shifted = Temp(types.SystemUInt64Type);
                Add(OpCode.ShiftLeft, shifted, word, new Immediate((part.Offset - offset) * 8));
                steps[^1].IntegerShiftWidth = 64; word = shifted;
            }
            if (combined == null) combined = word;
            else
            {
                var joined = Temp(types.SystemUInt64Type);
                Add(OpCode.Or, joined, combined, word);
                steps[^1].IntegerArithmeticWidth = 64; combined = joined;
            }
        }
        inserted = steps;
        return true;
    }

    private static List<Part>? ObjectParts(TypeAnalysisContext type, long start, int count, bool isStatic)
    {
        if (type.HasAnyGenericParameters() || start > long.MaxValue - count) return null;
        // Static offsets belong to the declaring type's own block. Do not mix inherited
        // storage, thread-local tags, padding, overlapping fields or unknown layout entries.
        var layout = TypeMemoryLayoutIndex.GetOrCreate(type.AppContext).GetLayout(type, 8);
        var fields = (isStatic ? layout.StaticFields : layout.InstanceFields)
            .Where(f => !isStatic || ConstructorInitializationSummary.SameType(f.Field.DeclaringType, type)).ToArray();
        if (fields.Any(f => f.Offset == null || f.Size == null)) return null;
        var parts = new List<Part>();
        for (var at = start; at < start + count;)
        {
            var covering = fields.Where(f => f.Offset <= at && f.Offset + f.Size > at).ToArray();
            if (covering is not [var field] || field.Size is not (> 0)) return null;
            if (field.FieldType.IsValueType && !Scalar(field.FieldType))
            {
                var end = System.Math.Min(field.Offset!.Value + field.Size.Value, start + count);
                if (fields.Any(other => !ReferenceEquals(other, field) && other.Offset < end && other.Offset + other.Size > at)
                    || Parts(field.FieldType, at - field.Offset.Value, checked((int)(end - at))) is not { } nested) return null;
                parts.AddRange(nested.Select(p => new Part(field.Offset.Value + p.Offset, p.Size,
                    [(field.Field, field.Offset.Value), .. p.Path])));
                at = end;
                continue;
            }
            if (field.Offset != at || field.Size is not (1 or 2 or 4 or 8)
                || field.Offset + field.Size > start + count || !Scalar(field.FieldType)) return null;
            var width = (int)field.Size.Value;
            if (fields.Any(other => !ReferenceEquals(other, field) && other.Offset < at + width && other.Offset + other.Size > at)) return null;
            parts.Add(new(at, width, [(field.Field, at)])); at += width;
        }
        return parts;
    }

    private static List<Part>? Parts(TypeAnalysisContext type, long start, int count)
    {
        var parts = new List<Part>();
        for (var offset = start; offset < start + count;)
        {
            Part? found = null;
            foreach (var width in new[] { 8, 4, 2, 1 })
            {
                if (width > start + count - offset) continue;
                var path = RecursiveFieldAccess.Path(type, offset, width, 8, 0);
                if (path is not { Count: > 0 }) continue;
                var leaf = path[^1].Field.FieldType;
                if (!Scalar(leaf)) continue;
                if (TypeSizes.UnboxedSize(leaf, 8) != width) continue;
                found = new(offset, width, path); break;
            }
            if (found == null) return null;
            parts.Add(found); offset += found.Size;
        }
        return parts;
    }

    private static bool Scalar(TypeAnalysisContext type) => type.FullName is
        "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char"
        or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.Single" or "System.Double";
}
