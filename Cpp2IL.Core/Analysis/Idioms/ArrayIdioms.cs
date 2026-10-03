using System;
using System.Buffers.Binary;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Idioms;

public static class ArrayIdioms
{
    public static readonly IReadOnlyList<Idiom> All = [new ByteOffsetIndexWeb(), new ElementPointerWeb(), new ConstantTableLookup()];
}

/// <summary>
/// <c>arr[i]</c> whose index the optimizer strength-reduced to a byte offset: the loop variable steps by the element
/// size (<c>v -= 4</c>), starts from a shifted/multiplied count, is merged through phis, and reaches the access as
/// <c>[arr + 0x20 + v]</c>. The whole web of the offset's definitions is rescaled back to element units, the accesses
/// become <c>[arr + 0x20 + v'*size]</c> (which the array recovery renders as <c>arr[v']</c>), and the comparisons
/// against it are divided along.
/// </summary>
internal sealed class ByteOffsetIndexWeb : Idiom
{
    public override string Name => "byte-offset-index";
    public override bool Anchors(Instruction instruction) =>
        instruction.Operands.Any(o => o is MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext }, Index: LocalVariable, Scale: 0 or 1 }
                                     or MemoryOperand { Base: LocalVariable { Type: null or { IsValueType: false } }, Index: null, Scale: 0 });
    public override InstructionPattern Pattern { get; } = new();

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var pointerSize = context.Method.AppContext.Binary.PointerSizeBytes;
        var elementsOffset = 4L * pointerSize;
        var changed = false;

        for (var i = 0; i < anchor.Operands.Count; i++)
        {
            LocalVariable array;
            SzArrayTypeAnalysisContext arrayType;
            LocalVariable offset;
            switch (anchor.Operands[i])
            {
                case MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext directType } directArray, Index: LocalVariable directOffset, Scale: 0 or 1 } direct when direct.Addend == elementsOffset:
                    (array, arrayType, offset) = (directArray, directType, directOffset);
                    break;
                // [p + 0x20] with p = arr + offset: the element address computed first (the shape before SSA removal folds it)
                case MemoryOperand { Base: LocalVariable sum, Index: null, Scale: 0 } viaSum when viaSum.Addend == elementsOffset
                    && context.Definition(sum) is { OpCode: OpCode.Add, Operands: [LocalVariable, LocalVariable { Type: SzArrayTypeAnalysisContext sumType } sumArray, LocalVariable sumOffset] }:
                    (array, arrayType, offset) = (sumArray, sumType, sumOffset);
                    break;
                default:
                    continue;
            }

            var size = ArrayRecovery.ElementSize(arrayType.ElementType, pointerSize);
            if (size <= 0)
                size = ArrayRecovery.MetadataElementSize(arrayType.ElementType, pointerSize);
            if (size <= 1)
                continue;

            if (Rescale(offset, size, context) is not { } index)
                continue;

            anchor.SetOperand(i, new MemoryOperand(array, index, elementsOffset, (int)size));
            context.Rewrote(anchor);
            changed = true;
        }

        return changed;
    }

    // The definitions of the byte offset, all the way through phis and copies, each rescaled to element units. Every
    // other reader of a web member must be an array access of the same element size or a rescalable comparison.
    private static LocalVariable? Rescale(LocalVariable offset, long size, MatchContext context)
    {
        var web = new List<LocalVariable>();
        var queue = new Queue<LocalVariable>();
        queue.Enqueue(offset);
        var definitions = new Dictionary<LocalVariable, Instruction>();

        while (queue.Count > 0)
        {
            var local = queue.Dequeue();
            if (web.Contains(local))
                continue;
            if (!context.Definitions.TryGetValue(local, out var definition) || context.MultiplyDefined.Contains(local))
            {
                Logging.Logger.VerboseNewline($"byte-offset index: {local} has no single definition", "Idiom");
                return null;
            }
            web.Add(local);
            definitions[local] = definition;
            switch (definition)
            {
                case { OpCode: OpCode.Phi }:
                    foreach (var input in definition.Operands.Skip(1))
                    {
                        if (input is not LocalVariable inputLocal)
                            return null;
                        queue.Enqueue(inputLocal);
                    }
                    break;
                case { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }:
                    queue.Enqueue(source);
                    break;
                case { OpCode: OpCode.Move, Operands: [_, Immediate constant] } when constant.Value % size == 0:
                case { OpCode: OpCode.ShiftLeft, Operands: [_, _, Immediate shift] } when 1L << (int)shift.Value == size:
                case { OpCode: OpCode.Multiply, Operands: [_, _, Immediate factor] } when factor.Value == size:
                    break;
                case { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, LocalVariable carried, Immediate step] } when step.Value % size == 0:
                    queue.Enqueue(carried);
                    break;
                default:
                    Logging.Logger.VerboseNewline($"byte-offset index: {local} := {definition} is not a byte-offset step", "Idiom");
                    return null;
            }
            if (web.Count > 64)
                return null;
        }

        // every read of a web member must be rescalable
        var compares = new List<(Instruction Compare, int Side)>();
        var baseSums = new List<(Instruction Sum, LocalVariable Member)>();
        foreach (var member in web)
        {
            foreach (var reader in context.DistinctReaders(member))
            {
                if (definitions.Values.Contains(reader))
                    continue; // the web's own definitions
                if (reader.Operands.Any(o => o is MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext other }, Index: LocalVariable idx, Scale: 0 or 1 } && ReferenceEquals(idx, member)
                                              && ArrayRecovery.ElementSize(other.ElementType, 8) == size))
                    continue; // another access of the same element size: rewritten by its own anchor visit
                // arr + offset, the element address the accesses go through: it wants the offset back in bytes
                if (reader is { OpCode: OpCode.Add, Operands: [LocalVariable, LocalVariable { Type: SzArrayTypeAnalysisContext summed }, LocalVariable added] }
                    && ReferenceEquals(added, member) && ArrayRecovery.ElementSize(summed.ElementType, 8) == size)
                {
                    baseSums.Add((reader, member));
                    continue;
                }
                if (reader.OpCode is >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual
                    && reader.Operands.Count == 3)
                {
                    var side = ReferenceEquals(reader.Operands[1], member) ? 2 : 1;
                    var other = reader.Operands[side];
                    if (other is Immediate constant && constant.Value % size == 0 || other is LocalVariable otherLocal && web.Contains(otherLocal)
                        || context.Definition(other) is { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable, Immediate s] } && 1L << (int)s.Value == size)
                    {
                        compares.Add((reader, side));
                        continue;
                    }
                }
                Logging.Logger.VerboseNewline($"byte-offset index: reader {reader} of {member} cannot be rescaled", "Idiom");
                return null;
            }
        }

        // rescale in place: the web's locals become element indexes
        var int32 = context.Method.AppContext.SystemTypes.SystemInt32Type;
        foreach (var member in web)
        {
            var definition = definitions[member];
            switch (definition)
            {
                case { OpCode: OpCode.Move, Operands: [_, Immediate constant] }:
                    definition.SetOperand(1, new Immediate(constant.Value / size));
                    break;
                case { OpCode: OpCode.ShiftLeft or OpCode.Multiply, Operands: [_, var scaledFrom, _] }:
                    definition.OpCode = OpCode.Move;
                    definition.SetOperands(member, scaledFrom);
                    break;
                case { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, _, Immediate step] }:
                    definition.SetOperand(2, new Immediate(step.Value / size));
                    break;
            }
            member.Type = int32;
            context.Rewrote(definition);
        }

        foreach (var (compare, side) in compares)
        {
            switch (compare.Operands[side])
            {
                case Immediate constant:
                    compare.SetOperand(side, new Immediate(constant.Value / size));
                    break;
                case LocalVariable shiftedCount when context.Definition(shiftedCount) is { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable count, _] }:
                    compare.SetOperand(side, count);
                    break;
            }
            context.Rewrote(compare);
        }

        var shiftAmount = (int)System.Math.Log2(size);
        foreach (var (sum, member) in baseSums)
        {
            var bytes = context.NewLocal("scaled", int32);
            context.InsertBefore(sum, new Instruction(-1, OpCode.ShiftLeft, bytes, member, new Immediate(shiftAmount)));
            sum.SetOperand(2, bytes);
            context.Rewrote(sum);
        }

        Logging.Logger.VerboseNewline($"byte-offset index in {context.Method.DeclaringType?.Name}::{context.Method.Name}: {offset} rescaled by {size} over {web.Count} locals, {compares.Count} compares", "Idiom");
        return offset;
    }
}

/// <summary>
/// A loop that walks an array through a pointer into its elements: <c>p = arr + 0x20 + k; ... p += size</c>, with
/// the fields read as <c>[p + c]</c> (the previous element's field as <c>[p - m]</c>). The pointer web is replaced
/// by an element index web (<c>i = k/size; i += 1</c>) and every access becomes the field of <c>arr[i + d]</c>
/// through a by-ref element holder, as the array recovery renders it.
/// </summary>
internal sealed class ElementPointerWeb : Idiom
{
    public override string Name => "element-pointer";
    // (a member already converted to an index is Int32-typed by then, and its remaining accesses still need rewriting)
    public override bool Anchors(Instruction instruction) =>
        instruction.Operands.Any(o => o is MemoryOperand { Base: LocalVariable { Type: null or { IsValueType: false } or { FullName: "System.Int32" } }, Index: null, Scale: 0 });
    public override InstructionPattern Pattern { get; } = new();

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var pointerSize = context.Method.AppContext.Binary.PointerSizeBytes;
        var elementsOffset = 4L * pointerSize;
        var changed = false;

        for (var i = 0; i < anchor.Operands.Count; i++)
        {
            if (anchor.Operands[i] is not MemoryOperand { Base: LocalVariable pointer, Index: null, Scale: 0 } memory)
                continue;
            if (pointer.Type?.FullName == "System.Int32" && !ResolvedOf(context).ContainsKey(pointer))
                continue;
            if (Resolve(pointer, context) is not var (array, arrayType, index, baseOffset))
                continue;

            var size = ArrayRecovery.ElementSize(arrayType.ElementType, pointerSize);
            if (size <= 0)
                size = ArrayRecovery.MetadataElementSize(arrayType.ElementType, pointerSize);
            if (size <= 0)
                continue;

            if (PlanAccess(arrayType.ElementType, baseOffset, memory, anchor.MemoryAccessSize, size, pointerSize) is not { } access)
                continue;
            var (delta, path) = access;

            IOperand elementIndex = index;
            if (delta != 0)
            {
                var adjusted = context.NewLocal("index", context.Method.AppContext.SystemTypes.SystemInt32Type);
                context.InsertBefore(anchor, new Instruction(-1, delta > 0 ? OpCode.Add : OpCode.Subtract, adjusted, index, new Immediate(System.Math.Abs(delta))));
                elementIndex = adjusted;
            }

            if (path.Count != 0)
            {
                var holder = new LocalVariable("element", new Register(null, "ELEMENT")) { Type = new ByRefTypeAnalysisContext(arrayType.ElementType) };
                context.InsertBefore(anchor, new Instruction(-1, OpCode.Move, holder, new AddressOf(new ArrayAccess(array, elementIndex))));
                for (var member = 0; member < path.Count; member++)
                {
                    var field = path[member];
                    var reference = new FieldReference(field.Field, holder, (int)field.Offset);
                    if (member == path.Count - 1) anchor.SetOperand(i, reference);
                    else
                    {
                        holder = context.NewLocal("member", new ByRefTypeAnalysisContext(field.Field.FieldType));
                        context.InsertBefore(anchor, new Instruction(-1, OpCode.Move, holder, new AddressOf(reference)));
                    }
                }
            }
            else
            {
                anchor.SetOperand(i, new ArrayAccess(array, elementIndex));
            }
            context.Rewrote(anchor);
            Logging.Logger.VerboseNewline($"element pointer in {context.Method.DeclaringType?.Name}::{context.Method.Name}: {anchor}", "Idiom");
            changed = true;
        }
        return changed;
    }

    // Width and nested field boundaries are independent of whether the array lives on the heap.
    // Preserve the native address if any byte of an access cannot be named by an exact field path.
    private static (long Delta, List<(FieldAnalysisContext Field, long Offset)> Path)? PlanAccess(
        TypeAnalysisContext type, long residue, MemoryOperand memory, int width, long size, int pointerSize)
    {
        if (width <= 0 || memory.Addend > long.MaxValue - residue) return null;
        var total = residue + memory.Addend;
        var offset = total % size;
        if (offset < 0) offset += size;
        var delta = total / size - (total < 0 && total % size != 0 ? 1 : 0);
        if (delta is < int.MinValue or > int.MaxValue || width > size - offset
            || FieldPath(type, offset, width, pointerSize, 0) is not { } path) return null;
        return (delta, path);
    }

    private static List<(FieldAnalysisContext Field, long Offset)>? FieldPath(TypeAnalysisContext type,
        long offset, int width, int pointerSize, int depth)
    {
        if (depth > 8 || type is WrappedTypeAnalysisContext or GenericParameterTypeAnalysisContext) return null;
        var scalarSize = ArrayRecovery.ElementSize(type, pointerSize);
        var size = scalarSize > 0 ? scalarSize : ArrayRecovery.MetadataElementSize(type, pointerSize);
        if (offset == 0 && size == width) return [];
        if (!type.IsValueType || ScalarMemoryRecovery.IsScalar(type)
            || (type.Attributes & System.Reflection.TypeAttributes.LayoutMask) == System.Reflection.TypeAttributes.ExplicitLayout) return null;
        if (pointerSize == 8 && Cpp2IL.Core.Utils.Arm64HfaLayout.Get(type) is { } hfa)
        {
            var leaf = hfa.FirstOrDefault(l => l.Offset == offset && (l.Type.FullName == "System.Single" ? 4 : 8) == width);
            if (leaf != null) return leaf.Path.ToList();
        }
        if (type is GenericInstanceTypeAnalysisContext || type.GenericParameters.Count != 0) return null;
        FieldAnalysisContext? selected = null;
        foreach (var field in type.Fields.Where(f => !f.IsStatic))
        {
            var fieldSize = Cpp2IL.Core.Utils.TypeSizes.SizeAndAlignment(field.FieldType, pointerSize)?.Size ?? 0;
            if (field.Offset < 0 || fieldSize <= 0) return null;
            if (field.Offset > offset + width - 1 || field.Offset + fieldSize <= offset) continue;
            if (selected != null || field.Offset > offset || fieldSize - (offset - field.Offset) < width) return null;
            selected = field;
        }
        if (selected == null || FieldPath(selected.FieldType, offset - selected.Offset, width, pointerSize, depth + 1) is not { } nested) return null;
        return [(selected, selected.Offset), .. nested];
    }

    // per analysis (the idiom instance is shared by every method on every thread): kept on the match context
    private static Dictionary<LocalVariable, (LocalVariable Array, SzArrayTypeAnalysisContext Type, LocalVariable Index, long BaseOffset)> ResolvedOf(MatchContext context)
    {
        if (context.Scratch.TryGetValue("element-pointer", out var existing))
            return (Dictionary<LocalVariable, (LocalVariable, SzArrayTypeAnalysisContext, LocalVariable, long)>)existing;
        var created = new Dictionary<LocalVariable, (LocalVariable, SzArrayTypeAnalysisContext, LocalVariable, long)>();
        context.Scratch["element-pointer"] = created;
        return created;
    }

    // The web the pointer belongs to, converted (once) to an index web: the array, the index local standing for this
    // pointer, and the byte offset (relative to the elements' start) the index-0 position of this member carries.
    private (LocalVariable, SzArrayTypeAnalysisContext, LocalVariable, long)? Resolve(LocalVariable pointer, MatchContext context)
    {
        var resolved = ResolvedOf(context);
        if (resolved.TryGetValue(pointer, out var known))
            return known;

        // collect the web
        var web = new List<LocalVariable>();
        var queue = new Queue<LocalVariable>();
        queue.Enqueue(pointer);
        var definitions = new Dictionary<LocalVariable, Instruction>();
        LocalVariable? array = null;
        SzArrayTypeAnalysisContext? arrayType = null;
        long size = 0;
        var pointerSize = context.Method.AppContext.Binary.PointerSizeBytes;
        var elementsOffset = 4L * pointerSize;

        while (queue.Count > 0)
        {
            var local = queue.Dequeue();
            if (web.Contains(local))
                continue;
            if (!context.Definitions.TryGetValue(local, out var definition) || context.MultiplyDefined.Contains(local))
                return null;
            web.Add(local);
            definitions[local] = definition;
            switch (definition)
            {
                case { OpCode: OpCode.Phi }:
                    foreach (var input in definition.Operands.Skip(1))
                    {
                        if (input is not LocalVariable inputLocal)
                            return null;
                        queue.Enqueue(inputLocal);
                    }
                    break;
                case { OpCode: OpCode.Move, Operands: [_, LocalVariable source] }:
                    queue.Enqueue(source);
                    break;
                case { OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: SzArrayTypeAnalysisContext rootType } root, Immediate start] } when start.Value >= elementsOffset:
                    if (array != null && !ReferenceEquals(array, root))
                        return null;
                    array = root;
                    arrayType = rootType;
                    size = ArrayRecovery.ElementSize(rootType.ElementType, pointerSize);
                    if (size <= 0) size = ArrayRecovery.MetadataElementSize(rootType.ElementType, pointerSize);
                    break;
                case { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, LocalVariable carried, Immediate] }:
                    queue.Enqueue(carried);
                    break;
                default:
                    return null;
            }
            if (web.Count > 64)
                return null;
        }
        if (array == null || arrayType == null || size <= 0)
            return null;

        // every step must be a whole number of elements, every root the same residue; other readers must be accesses
        long? residue = null;
        foreach (var member in web)
        {
            switch (definitions[member])
            {
                case { OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: SzArrayTypeAnalysisContext }, Immediate start] }:
                {
                    var r = (start.Value - elementsOffset) % size;
                    if (residue is { } seen && seen != r) return null;
                    residue = r;
                    break;
                }
                case { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, LocalVariable, Immediate step] }:
                    if (step.Value % size != 0) return null;
                    break;
            }
        }
        if (residue == null)
            return null;

        // Prove every reader before converting even the first pointer definition to an index.
        // In particular, a valid outer field must not hide an unresolved inner-field access.
        foreach (var member in web)
            foreach (var reader in context.DistinctReaders(member))
            {
                if (definitions.Values.Contains(reader))
                    continue;
                if (reader.OpCode != OpCode.Move || reader.Operands.Count != 2) return null;
                var accesses = reader.Operands.OfType<MemoryOperand>().Where(m => ReferenceEquals(m.Base, member)).ToArray();
                if (accesses.Length != 1 || accesses[0] is not { Index: null, Scale: 0 }
                    || reader.Operands.Any(o => ReferenceEquals(o, member))
                    || MatchContext.ReadLocals(reader).Count(l => ReferenceEquals(l, member)) != 1
                    || PlanAccess(arrayType.ElementType, residue.Value, accesses[0], reader.MemoryAccessSize, size, pointerSize) == null)
                    return null; // unknown width, unsupported field, escape or mixed use: preserve the whole web
            }

        // rebuild as an index web in place
        var int32 = context.Method.AppContext.SystemTypes.SystemInt32Type;
        foreach (var member in web)
        {
            var definition = definitions[member];
            switch (definition)
            {
                case { OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: SzArrayTypeAnalysisContext }, Immediate start] }:
                    definition.OpCode = OpCode.Move;
                    definition.SetOperands(member, new Immediate((start.Value - elementsOffset - residue.Value) / size));
                    break;
                case { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, _, Immediate step] }:
                    definition.SetOperand(2, new Immediate(step.Value / size));
                    break;
            }
            member.Type = int32;
            context.Rewrote(definition);
            resolved[member] = (array, arrayType, member, residue.Value);
        }
        Logging.Logger.VerboseNewline($"element pointer in {context.Method.DeclaringType?.Name}::{context.Method.Name}: {pointer} over {web.Count} locals walks {arrayType.FullName} by {size} (residue {residue})", "Idiom");
        return resolved[pointer];
    }
}

/// <summary>
/// A <c>switch</c> that only maps its cases to constants, lowered by the compiler to a lookup table in the binary's
/// read-only data: <c>[table + idx*4]</c> guarded by <c>idx &lt; N</c>. The table's N entries are read back from
/// the binary and the access becomes an element of an inline constant array, <c>new T[N] { ... }[idx]</c>.
/// </summary>
internal sealed class ConstantTableLookup : Idiom
{
    private readonly Func<ulong, int, int, IReadOnlyList<long>?>? _read;
    internal ConstantTableLookup(Func<ulong, int, int, IReadOnlyList<long>?>? read = null) => _read = read;
    public override string Name => "constant-table";
    public override bool Anchors(Instruction instruction) =>
        instruction.Operands.Any(o => o is MemoryOperand { Base: LocalVariable, Index: LocalVariable, Scale: 1 or 2 or 4 or 8 });
    public override InstructionPattern Pattern { get; } = new();

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var app = context.Method.AppContext;
        for (var i = 0; i < anchor.Operands.Count; i++)
        {
            if (anchor.Operands[i] is not MemoryOperand { Base: LocalVariable page, Index: LocalVariable index, Scale: var scale and (1 or 2 or 4 or 8) } memory)
                continue;
            if (context.Definition(page) is not { OpCode: OpCode.Move, Operands: [_, Immediate { Value: > 0x10000 } pageAddress] })
                continue;
            var table = (ulong)(pageAddress.Value + memory.Addend);
            if (!app.Binary.TryMapVirtualAddressToRaw(table, out var raw) || raw < 0 || app.MethodsByAddress.ContainsKey(table))
                continue;

            // The SXTW/UXTW lowering may insert UInt32 -> Int32 -> Int64 conversions.
            // These are equal only on the accepted nonnegative range: the checking edge
            // must dominate this load. A comparison somewhere else is not bounds evidence.
            var count = BoundedCount(index, anchor, context);
            if (count is <= 0 or > 256)
                continue;
            if (anchor.NativeMemoryAccess is { Ordered: true }
                || anchor.MemoryAccessSize != 0 && anchor.MemoryAccessSize != scale)
                continue;

            var elementType = ElementTypeOf(anchor, i, context, scale);
            var values = _read != null ? _read(table, count, scale) : ReadValues(context.Method, table, count, scale);
            if (values == null || values.Count != count)
                continue;

            var arrayType = new SzArrayTypeAnalysisContext(elementType);
            var array = context.NewLocal("table", arrayType);
            context.InsertBefore(anchor, new Instruction(-1, OpCode.NewArr, array, arrayType, new Immediate(count)));
            for (var k = 0; k < count; k++)
                context.InsertBefore(anchor, new Instruction(-1, OpCode.Move, new ArrayAccess(array, new Immediate(k)), TableLiteral(values[k], elementType)));
            anchor.SetOperand(i, new ArrayAccess(array, index));
            context.Rewrote(anchor);
            Logging.Logger.VerboseNewline($"constant table in {context.Method.DeclaringType?.Name}::{context.Method.Name}: 0x{table:X} x{count} as {elementType.FullName}[] -> {anchor}", "Idiom");
            return true;
        }
        return false;
    }

    private static IOperand TableLiteral(long bits, TypeAnalysisContext type) => type.FullName switch
    {
        "System.Single" => new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)bits))),
        "System.Double" => new DoubleLiteral(BitConverter.Int64BitsToDouble(bits)),
        _ => new Immediate(bits)
    };

    private static IReadOnlyList<long>? ReadValues(MethodAnalysisContext method, ulong table, int count, int scale)
    {
        var binary = method.AppContext.Binary;
        var length = count * scale;
        if (table > ulong.MaxValue - (ulong)(length - 1)
            || !binary.TryMapVirtualAddressToRaw(table, out var raw) || raw < 0
            || raw > binary.RawLength - length || raw > int.MaxValue - length) return null;
        for (var i = 0; i < length; i++)
            if (!binary.IsReadOnlyVirtualAddress(table + (ulong)i)
                || !binary.TryMapVirtualAddressToRaw(table + (ulong)i, out var at) || at != raw + i) return null;
        var bytes = binary.GetRawBinaryContent();
        var values = new long[count];
        for (var i = 0; i < count; i++)
        {
            var entry = bytes.Slice((int)raw + i * scale, scale);
            values[i] = scale switch
            {
                1 => entry[0],
                2 => binary.IsBigEndian ? BinaryPrimitives.ReadInt16BigEndian(entry) : BinaryPrimitives.ReadInt16LittleEndian(entry),
                4 => binary.IsBigEndian ? BinaryPrimitives.ReadInt32BigEndian(entry) : BinaryPrimitives.ReadInt32LittleEndian(entry),
                _ => binary.IsBigEndian ? BinaryPrimitives.ReadInt64BigEndian(entry) : BinaryPrimitives.ReadInt64LittleEndian(entry)
            };
        }
        return values;
    }

    // Every conversion in this chain preserves [0, 255]. It need not preserve values
    // outside that interval because the controlling unsigned guard excludes them.
    internal static int BoundedCount(LocalVariable index, Instruction anchor, MatchContext context)
    {
        var seen = new HashSet<LocalVariable>();
        while (seen.Add(index) && !context.MultiplyDefined.Contains(index))
        {
            foreach (var comparison in context.DistinctReaders(index))
            {
                if (comparison.Operands is not [LocalVariable condition, var left, var right]) continue;
                var indexType = index.Type is { IsEnumType: true } enumeration ? enumeration.EnumUnderlyingType : index.Type;
                if (!IntegralWord(indexType) || comparison.IntegerComparisonWidth == 32
                    && indexType?.FullName is "System.Int64" or "System.UInt64"
                    && !ExtendedWordOrigin(index, context)) continue;
                var reversed = ReferenceEquals(right, index);
                if (!reversed && !ReferenceEquals(left, index) || (reversed ? left : right) is not Immediate bound) continue;
                (long count, bool accepted) = comparison.OpCode switch
                {
                    OpCode.CheckLessUnsigned => reversed ? (bound.Value + 1, false) : (bound.Value, true),
                    OpCode.CheckLessOrEqualUnsigned => reversed ? (bound.Value, false) : (bound.Value + 1, true),
                    OpCode.CheckGreaterUnsigned => reversed ? (bound.Value, true) : (bound.Value + 1, false),
                    OpCode.CheckGreaterOrEqualUnsigned => reversed ? (bound.Value + 1, true) : (bound.Value, false),
                    _ => (-1, false)
                };
                if (count is <= 0 or > 256 || !context.SameValue(index, comparison, index, anchor)) continue;
                if (GuardControlsLoad(condition, accepted, comparison, anchor, context)) return (int)count;
            }
            if (context.Definition(index) is not { OpCode: OpCode.Convert,
                    Operands: [_, TypeAnalysisContext target, LocalVariable source, ..] } conversion
                || !IntegralWord(target) || !IntegralWord(source.Type)
                || conversion.Operands.Count > 3 && (conversion.Operands[3] is not TypeAnalysisContext sourceType || !IntegralWord(sourceType)))
                break;
            index = source;
        }
        return -1;
    }

    private static bool ExtendedWordOrigin(LocalVariable index, MatchContext context)
    {
        // A W comparison cannot bound an arbitrary X value, but it can bound an
        // exact extension of an Int32/UInt32 (including a metadata enum field).
        // Either extension's accepted [0, 255] values equal their low 32 bits.
        // Inspect the producer, not its inferred 64-bit destination type.
        var seen = new HashSet<LocalVariable>();
        while (seen.Add(index) && !context.MultiplyDefined.Contains(index))
        {
            var definition = context.Definition(index);
            if (definition is { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext target, var source, ..] }
                && target.FullName is "System.Int64" or "System.UInt64")
            {
                var type = definition.Operands.Count > 3 && definition.Operands[3] is TypeAnalysisContext explicitSource
                    ? explicitSource : context.TypeOf(source);
                if ((type is { IsEnumType: true } enumeration ? enumeration.EnumUnderlyingType : type)?.FullName
                    is "System.Int32" or "System.UInt32") return true;
            }
            if (definition is not { OpCode: OpCode.Move, Operands: [_, LocalVariable alias] }) break;
            index = alias;
        }
        return false;
    }

    private static bool IntegralWord(TypeAnalysisContext? type) =>
        (type is { IsEnumType: true } ? type.EnumUnderlyingType : type)?.FullName is
            "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64";

    private static bool GuardControlsLoad(LocalVariable condition, bool accepted, Instruction comparison,
        Instruction anchor, MatchContext context)
    {
        var queue = new Queue<(LocalVariable Condition, bool Accepted, Instruction Definition)>();
        var seen = new HashSet<LocalVariable>();
        queue.Enqueue((condition, accepted, comparison));
        while (queue.TryDequeue(out var item))
        {
            if (!seen.Add(item.Condition) || context.MultiplyDefined.Contains(item.Condition)) continue;
            foreach (var reader in context.DistinctReaders(item.Condition))
            {
                if (!context.Dominates(item.Definition, reader)) continue;
                if (reader is { OpCode: OpCode.Not, Operands: [LocalVariable inverted, LocalVariable source] }
                    && ReferenceEquals(source, item.Condition))
                    queue.Enqueue((inverted, !item.Accepted, reader));
                else if (reader is { OpCode: OpCode.ConditionalJump, Operands: [Block taken, LocalVariable branchCondition] }
                    && ReferenceEquals(branchCondition, item.Condition)
                    && context.HomeBlock.TryGetValue(reader, out var branch)
                    && context.HomeBlock.TryGetValue(anchor, out var loadBlock)
                    && branch.Successors.Count == 2 && branch.Successors.Contains(taken))
                {
                    var allowed = item.Accepted ? taken : branch.Successors.Single(b => !ReferenceEquals(b, taken));
                    // Remove the accepted edge: if the load is still reachable, another path
                    // bypasses the guard (including a rejected branch that rejoins the load).
                    if (!context.BlockDominators.Dominates(branch, loadBlock)) continue;
                    var pending = new Stack<Block>(); var visited = new HashSet<Block>();
                    pending.Push(context.Cfg.EntryBlock);
                    while (pending.TryPop(out var block))
                    {
                        if (!visited.Add(block)) continue;
                        foreach (var next in block.Successors)
                            if (!ReferenceEquals(block, branch) || !ReferenceEquals(next, allowed)) pending.Push(next);
                    }
                    if (!visited.Contains(loadBlock)) return true;
                }
            }
        }
        return false;
    }

    // Native indexed loads explicitly extend W indices. Follow only conversions that preserve
    // every value of the proven source type; never erase a truncation of an unknown X register.
    internal static IEnumerable<LocalVariable> ValuePreservingIndices(LocalVariable index, MatchContext context)
    {
        var seen = new HashSet<LocalVariable>();
        while (seen.Add(index))
        {
            yield return index;
            if (context.Definition(index) is not { OpCode: OpCode.Convert,
                    Operands: [_, TypeAnalysisContext target, LocalVariable source, ..] }) yield break;
            var from = source.Type is { IsEnumType: true } enumeration ? enumeration.EnumUnderlyingType : source.Type;
            var fromName = from?.FullName;
            var toName = target.FullName;
            if (fromName is not ("System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64")) yield break;
            if (fromName != toName && !(fromName == "System.Int32" && toName == "System.Int64")
                && !(fromName == "System.UInt32" && toName is "System.Int64" or "System.UInt64")) yield break;
            index = source;
        }
    }

    // what the looked-up value is used as: the typed local it lands in or is compared with, else an integer of the entry size
    private static TypeAnalysisContext ElementTypeOf(Instruction anchor, int operandIndex, MatchContext context, int scale)
    {
        var types = context.Method.AppContext.SystemTypes;
        if (anchor.NativeMemoryAccess is { Floating: true, ByteCount: 4 } && scale == 4) return types.SystemSingleType;
        if (anchor.NativeMemoryAccess is { Floating: true, ByteCount: 8 } && scale == 8) return types.SystemDoubleType;
        TypeAnalysisContext? typed = null;
        if (anchor.OpCode == OpCode.Move && operandIndex == 1 && anchor.Operands[0] is LocalVariable { Type: { } destinationType })
            typed = destinationType;
        else if (anchor.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual && anchor.Operands.Count == 3)
            typed = context.TypeOf(anchor.Operands[operandIndex == 1 ? 2 : 1]);
        if (typed != null && (typed.IsEnumType || typed.FullName is "System.Boolean" or "System.Int32" or "System.UInt32" or "System.Single" or "System.Int64" or "System.Double" or "System.Byte" or "System.Int16"))
            return typed;
        return scale switch { 1 => types.SystemByteType, 2 => types.SystemInt16Type, 8 => types.SystemInt64Type, _ => types.SystemInt32Type };
    }
}
