using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Analysis.DataFlow;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Build a by-value aggregate from complete scalar frame stores at the call, even when its address predates those stores.</summary>
internal static class FrameStructArgumentRecovery
{
    public static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var changed = false;
        var context = new MatchContext(method);
        var frameMemory = context.FrameMemory;
        var insertions = new List<(Instruction Before, Instruction Inserted)>();
        foreach (var block in cfg.Blocks)
        foreach (var call in block.Instructions.ToList())
        {
            if (!call.HasSignatureArguments || call.Operands[0] is not MethodAnalysisContext callee) continue;
            var firstParameter = (call.OpCode == OpCode.Call ? 2 : 1) + (callee.IsStatic ? 0 : 1);
            for (var p = 0; p < callee.Parameters.Count && firstParameter + p < call.Operands.Count; p++)
            {
                var type = callee.Parameters[p].ParameterType;
                if (!type.IsValueType || type.IsEnumType || type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                    || TypeSizes.UnboxedSize(type, method.AppContext.Binary.PointerSizeBytes) <= 16) continue;
                var argument = call.Operands[firstParameter + p];
                argument = StructRegionCopyRecovery.Resolve(argument, call, context);
                if (argument is not AddressOf { Target: LocalVariable slot } || FrameSlots.OffsetOf(slot) is not { } start) continue;
                if (TryNestedArgument(method, call, type, start, context, frameMemory, insertions) is { } assembled)
                {
                    call.SetOperand(firstParameter + p, assembled);
                    changed = true;
                    continue;
                }
            }
        }
        // Queries all use the same unmodified instruction snapshot. New field stores must not
        // invalidate the memory facts for a later argument/call while its plan is still being built.
        foreach (var (before, inserted) in insertions) context.InsertBefore(before, inserted);
        return changed;
    }

    private static LocalVariable? TryNestedArgument(MethodAnalysisContext method, Instruction call, TypeAnalysisContext type,
        long start, MatchContext context, FrameMemoryFlow frameMemory, List<(Instruction Before, Instruction Inserted)> insertions)
    {
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var wholeSize = TypeSizes.UnboxedSize(type, pointerSize);
        if (wholeSize is > 0 and <= 4096 && frameMemory.ReachingStore(start, checked((int)wholeSize), call)
            is { OpCode: OpCode.Move, Operands: [LocalVariable { Type: { } wholeType } whole, _] } wholeStore
            && frameMemory.ProvenStoreWidth(wholeStore, whole) == wholeSize && FrameSlots.OffsetOf(whole) == start
            && ConstructorInitializationSummary.SameType(wholeType, type)) return whole;
        var fields = new List<(List<(FieldAnalysisContext Field, long Offset, TypeAnalysisContext Type)> Path, IOperand Value)>();
        var inferred = new List<(LocalVariable Slot, TypeAnalysisContext Type)>();
        bool Gather(TypeAnalysisContext current, long offset, List<(FieldAnalysisContext, long, TypeAnalysisContext)> path, int depth, long available)
        {
            if (depth > 12 || current is GenericParameterTypeAnalysisContext) return false;
            var size = TypeSizes.SizeAndAlignment(current, pointerSize)?.Size ?? 0;
            if (size <= 0 || size > 4096) return false;
            var store = frameMemory.ReachingStore(start + offset, checked((int)size), call);
            if (path.Count > 0 && IsScalar(current) && current.IsValueType
                && method.AppContext.Binary.IsLittleEndian
                && store is { OpCode: OpCode.Move, Operands: [LocalVariable cell, _] }
                && FrameSlots.OffsetOf(cell) is { } cellStart && cellStart >= start
                && frameMemory.ProvenStoreWidth(store, cell) is > 0 and <= 8 and var cellWidth
                && cellStart <= start + offset && start + offset - cellStart <= cellWidth - size
                && cellStart - start <= wholeSize - cellWidth
                && FrameSourcesProven(store, cellWidth, context, frameMemory, []))
            {
                // A native word can contain several managed leaves, including leaves on
                // opposite sides of a nested-struct boundary. Project its captured bits;
                // never reload an earlier mutable source or infer a reference from bytes.
                var t = method.AppContext.SystemTypes;
                var rawType = cell.Type;
                if (rawType == null && !HasFloatingSource(store.Operands[1], store, context, []))
                    rawType = cellWidth switch { 1 => t.SystemByteType, 2 => t.SystemUInt16Type,
                        4 => t.SystemUInt32Type, 8 => t.SystemUInt64Type, _ => null };
                if (rawType != null && TypeSizes.SizeAndAlignment(rawType, pointerSize)?.Size == cellWidth
                    && ScalarProjection(current, cell, call, method, insertions, rawType,
                        checked((int)(start + offset - cellStart))) is { } wordField)
                {
                    if (cell.Type == null) inferred.Add((cell, rawType));
                    fields.Add((path, wordField)); return true;
                }
            }
            if (path.Count > 0 && store is { OpCode: OpCode.Move, Operands: [LocalVariable slot, _] }
                && FrameSlots.OffsetOf(slot) == start + offset
                && frameMemory.ProvenStoreWidth(store, slot) is > 0 and var storageWidth && storageWidth >= size && storageWidth <= available)
            {
                if ((storageWidth != size || slot.Type == null) && !FrameSourcesProven(store, storageWidth, context, frameMemory, [])) return false;
                if (ConstructorInitializationSummary.SameType(current, slot.Type))
                { fields.Add((path, slot)); return true; }
                if (IsScalar(current) && slot.Type == null)
                {
                    if (HasFloatingSource(store.Operands[1], store, context, [])) return false;
                    // The complete managed call layout identifies this scalar cell; any extra native
                    // bytes are proved padding before the next field, not a second erased value.
                    if (!current.IsValueType && storageWidth == size)
                    { inferred.Add((slot, current)); fields.Add((path, slot)); return true; }
                    var t = method.AppContext.SystemTypes;
                    var storageType = storageWidth switch { 1 => t.SystemByteType, 2 => t.SystemUInt16Type, 4 => t.SystemUInt32Type, 8 => t.SystemUInt64Type, _ => null };
                    if (storageType != null && ScalarProjection(current, slot, call, method, insertions, storageType) is { } bits)
                    { inferred.Add((slot, storageType)); fields.Add((path, bits)); return true; }
                }
                if (ScalarProjection(current, slot, call, method, insertions) is { } projected)
                { fields.Add((path, projected)); return true; }
            }
            if (IsScalar(current)) return false;
            var layout = GenericInstanceFieldLayout.Layout(current, pointerSize).OrderBy(f => f.Offset).ToArray();
            if (layout.Length == 0) return false;
            long end = 0;
            for (var m = 0; m < layout.Length; m++)
            {
                var member = layout[m];
                var width = TypeSizes.SizeAndAlignment(member.Type, pointerSize)?.Size ?? 0;
                if (member.Offset < end || width <= 0 || member.Offset > size - width) return false;
                var next = new List<(FieldAnalysisContext, long, TypeAnalysisContext)>(path) { (member.Field, member.Offset, member.Type) };
                var boundary = m + 1 < layout.Length ? layout[m + 1].Offset : size;
                if (!Gather(member.Type, offset + member.Offset, next, depth + 1, boundary - member.Offset)) return false;
                end = member.Offset + width;
            }
            return end <= size;
        }
        var insertionStart = insertions.Count;
        var localStart = method.Locals.Count;
        if (!Gather(type, 0, [], 0, wholeSize) || fields.Count == 0)
        {
            insertions.RemoveRange(insertionStart, insertions.Count - insertionStart);
            method.Locals.RemoveRange(localStart, method.Locals.Count - localStart);
            return null;
        }
        foreach (var (slot, scalarType) in inferred) slot.Type = scalarType;
        var aggregate = new LocalVariable("argumentValue", new Register(null, "FRAME_REGION_ARGUMENT_" + method.Locals.Count), type);
        method.Locals.Add(aggregate);
        foreach (var (path, value) in fields)
        {
            var owner = aggregate;
            for (var part = 0; part < path.Count; part++)
            {
                var field = new FieldReference(path[part].Field, owner, checked((int)path[part].Offset));
                if (part == path.Count - 1)
                    insertions.Add((call, new Instruction(-1, OpCode.Move, field, value) { Address = call.Address }));
                else
                {
                    var member = new LocalVariable("argumentMember", new Register(null, "FRAME_REGION_MEMBER_" + method.Locals.Count),
                        new ByRefTypeAnalysisContext(path[part].Type));
                    method.Locals.Add(member);
                    insertions.Add((call, new Instruction(-1, OpCode.Move, member, new AddressOf(field)) { Address = call.Address }));
                    owner = member;
                }
            }
        }
        return aggregate;
    }

    private static bool FrameSourcesProven(Instruction move, int width, MatchContext context, FrameMemoryFlow flow, HashSet<Instruction> visited)
    {
        if (!visited.Add(move) || visited.Count > 64) return false;
        if (move is not { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }) return true;
        if (FrameSlots.OffsetOf(source) is { } offset)
            return flow.ReachingStore(offset, width, move) is { Operands: [LocalVariable stored, _] }
                && ReferenceEquals(stored, source);
        Instruction? definition;
        if (context.MultiplyDefined.Contains(source))
        {
            var block = context.HomeBlock[move];
            definition = block.Instructions.Take(block.Instructions.IndexOf(move)).LastOrDefault(i => ReferenceEquals(i.Destination, source));
            if (definition == null || context.Cfg.Instructions.Any(i => i.Operands.Any(o => o is AddressOf { Target: LocalVariable addressed }
                    && ReferenceEquals(addressed, source)))) return false;
        }
        else if (!context.Definitions.TryGetValue(source, out definition) || !context.Dominates(definition, move)) return true;
        return definition.OpCode != OpCode.Move || FrameSourcesProven(definition,
            definition.MemoryAccessSize > 0 ? definition.MemoryAccessSize : width, context, flow, visited);
    }

    private static bool HasFloatingSource(IOperand source, Instruction use, MatchContext context, HashSet<LocalVariable> visited)
    {
        if (source is FloatLiteral) return true;
        if (source is not LocalVariable local || !visited.Add(local)) return false;
        if (local.Type?.FullName is "System.Single" or "System.Double") return true;
        if (visited.Count > 64) return true;
        Instruction? definition;
        if (context.MultiplyDefined.Contains(local))
        {
            // This is the value present when the native store captured it. A later
            // integer overwrite cannot turn an earlier floating value into raw bits.
            var block = context.HomeBlock[use];
            definition = block.Instructions.Take(block.Instructions.IndexOf(use)).LastOrDefault(i => ReferenceEquals(i.Destination, local));
            if (definition == null) return true;
        }
        else if (!context.Definitions.TryGetValue(local, out definition) || !context.Dominates(definition, use)) return false;
        return definition is { OpCode: OpCode.Move, Operands: [_, var value] }
            ? HasFloatingSource(value, definition, context, visited)
            : definition is { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext { FullName: "System.Single" or "System.Double" }, ..] };
    }

    private static LocalVariable? ScalarProjection(TypeAnalysisContext target, LocalVariable source, Instruction call,
        MethodAnalysisContext method, List<(Instruction Before, Instruction Inserted)> insertions, TypeAnalysisContext? sourceType = null,
        int byteOffset = 0)
    {
        static bool Integer(TypeAnalysisContext type) => type.IsEnumType || type.FullName is "System.Boolean" or "System.Byte"
            or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char" or "System.Int32" or "System.UInt32"
            or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr";
        if ((sourceType ?? source.Type) is not { } stored || !Integer(stored)
            || !Integer(target) && target.FullName is not ("System.Single" or "System.Double")
            || TypeSizes.SizeAndAlignment(stored, method.AppContext.Binary.PointerSizeBytes) is not { Size: > 0 and <= 8 } from
            || TypeSizes.SizeAndAlignment(target, method.AppContext.Binary.PointerSizeBytes) is not { Size: > 0 and <= 8 } to
            || byteOffset < 0 || byteOffset > from.Size - to.Size) return null;
        var value = source;
        if (byteOffset != 0)
        {
            var shifted = new LocalVariable("fieldSlice", new Register(null, "FRAME_FIELD_SLICE_" + method.Locals.Count), stored);
            method.Locals.Add(shifted);
            insertions.Add((call, new(-1, OpCode.ShiftRightUnsigned, shifted, value, new Immediate(byteOffset * 8))
                { Address = call.Address, IntegerShiftWidth = from.Size <= 4 ? 32 : 64 }));
            value = shifted;
        }
        if (target.FullName is "System.Single" or "System.Double")
        {
            var wordType = target.FullName == "System.Single" ? method.AppContext.SystemTypes.SystemUInt32Type : method.AppContext.SystemTypes.SystemUInt64Type;
            var word = new LocalVariable("fieldWord", new Register(null, "FRAME_FIELD_WORD_" + method.Locals.Count), wordType);
            method.Locals.Add(word);
            insertions.Add((call, new(-1, OpCode.Convert, word, wordType, value, stored) { Address = call.Address }));
            var floating = new LocalVariable("fieldFloat", new Register(null, "FRAME_FIELD_FLOAT_" + method.Locals.Count), target);
            method.Locals.Add(floating);
            insertions.Add((call, new(-1, OpCode.BitCast, floating, target, word, wordType) { Address = call.Address }));
            return floating;
        }
        if (target.FullName == "System.Boolean")
        {
            var masked = new LocalVariable("booleanByte", new Register(null, "FRAME_BOOLEAN_BYTE_" + method.Locals.Count), stored);
            method.Locals.Add(masked);
            insertions.Add((call, new(-1, OpCode.And, masked, value, new Immediate(255)) { Address = call.Address }));
            value = masked;
        }
        var result = new LocalVariable("fieldBits", new Register(null, "FRAME_FIELD_BITS_" + method.Locals.Count), target);
        method.Locals.Add(result);
        insertions.Add((call, target.FullName == "System.Boolean"
            ? new(-1, OpCode.CheckNotEqual, result, value, new Immediate(0)) { Address = call.Address }
            : new(-1, OpCode.Convert, result, target, value, stored) { Address = call.Address }));
        return result;
    }

    private static bool IsScalar(TypeAnalysisContext type) => !type.IsValueType || type.IsEnumType
        || type.FullName is "System.Boolean" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
            or "System.Char" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
            or "System.IntPtr" or "System.UIntPtr" or "System.Single" or "System.Double";
}
