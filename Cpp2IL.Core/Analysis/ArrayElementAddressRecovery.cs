using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Lift a checked native array interior address to an element reference, before destroying SSA.</summary>
internal static class ArrayElementAddressRecovery
{
    private readonly record struct Scalar(LocalVariable? Root, long Scale, long Offset);
    private readonly record struct Address(LocalVariable? Array, Scalar Bytes);

    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var candidates = cfg.Instructions.Where(i => i.OpCode == OpCode.Add).ToArray();
        if (candidates.Length == 0) return false;
        var changed = false;
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var context = new MatchContext(method);
        foreach (var add in candidates)
        {
            if (add.Destination is not LocalVariable result || context.MultiplyDefined.Contains(result)
                || AddressOf(result, context, pointerSize * 8, 0) is not { Array: { Type: SzArrayTypeAnalysisContext arrayType } array } address
                || arrayType.ElementType is not { IsValueType: true } element
                || element.HasAnyGenericParameters()
                || Size(element, pointerSize) is var size && (size <= 0 || size > int.MaxValue)
                || !ReferencePath(result, element, address.Bytes.Offset, size, pointerSize, context,
                    out var path, out var referent, out var displacement, out var aliases)
                || !CheckedIndex(add, address with { Bytes = address.Bytes with { Offset = address.Bytes.Offset - displacement } },
                    size, pointerSize, context, out var index))
                continue;

            // The dominating unsigned range proof makes this narrowing exact. Never narrow the producer or
            // its comparison: X-register high bits still decide whether the original exception edge is taken.
            IOperand managedIndex = index;
            if (index is not Immediate)
            {
                var narrowed = new LocalVariable("elementIndex", new Register(null, "ELEMENT_INDEX"), method.AppContext.SystemTypes.SystemInt32Type);
                var convert = new Instruction(-1, OpCode.Convert, narrowed, method.AppContext.SystemTypes.SystemInt32Type, index);
                context.InsertBefore(add, convert);
                method.Locals.Add(narrowed);
                managedIndex = narrowed;
            }
            IOperand reference = new AddressOf(new ArrayAccess(array, managedIndex));
            TypeAnalysisContext ownerType = element;
            foreach (var part in path)
            {
                var owner = new LocalVariable("elementFieldOwner" + method.Locals.Count,
                    new Register(null, "ELEMENT_FIELD_" + method.Locals.Count), new ByRefTypeAnalysisContext(ownerType));
                method.Locals.Add(owner);
                context.InsertBefore(add, new Instruction(-1, OpCode.Move, owner, reference) { Address = add.Address });
                reference = new AddressOf(new FieldReference(part.Field, owner, checked((int)part.Offset)));
                ownerType = part.Field.FieldType;
            }
            add.OpCode = OpCode.Move;
            add.SetOperands(result, reference);
            context.Rewrote(add);
            // A call prototype may already have given the address the scalar referent type. The native ADD,
            // exact layout, range proof and every actual consumer now establish that these locals hold refs.
            foreach (var alias in aliases) alias.Type = new ByRefTypeAnalysisContext(referent);
            changed = true;
        }
        return changed;
    }

    private static long Size(TypeAnalysisContext element, int pointerSize)
        => ArrayRecovery.ElementSize(element, pointerSize) is > 0 and var scalar ? scalar : TypeSizes.UnboxedSize(element, pointerSize);

    // A native address may fold the array header into the index itself. Reuse
    // the exact checked-index proof instead of assuming a positive displacement.
    internal static MemoryOperand? CheckedMemoryAccess(Instruction access, MemoryOperand memory, MatchContext context,
        bool allowGenericValueCopy = false)
    {
        var pointerSize = context.Method.AppContext.Binary.PointerSizeBytes;
        var native = access.NativeMemoryAccess;
        var lane = allowGenericValueCopy ? access.NativeMemoryLane : null;
        if (memory.Base is not LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array
            || !Stable(array, context) || arrayType.ElementType.HasAnyGenericParameters() && !allowGenericValueCopy
            || access.OpCode != OpCode.Move || access.MemoryAccessSize <= 0
            || native != null && (native.Ordered || native.ByteCount != access.MemoryAccessSize)
            || native == null && (lane is not { Ordered: false, Offset: >= 0, TransferByteCount: > 0 }
                || lane.ByteCount != access.MemoryAccessSize || lane.Offset > lane.TransferByteCount - lane.ByteCount)) return null;
        var generic = arrayType.ElementType.HasAnyGenericParameters();
        var size = generic ? NativeGenericValueSize.Get(context.Method, arrayType.ElementType, pointerSize)
            : arrayType.ElementType.IsValueType ? Size(arrayType.ElementType, pointerSize) : pointerSize;
        var valueElement = arrayType.ElementType.IsValueType || generic && size > 0;
        if (size is <= 0 or > 4096 || access.MemoryAccessSize > size
            || !valueElement && (native == null || native.ByteCount != pointerSize || native.RegisterWidth != pointerSize * 8
                || native.Signed || native.Floating)) return null;
        var scalar = memory.Index == null ? new Scalar(null, 0, 0) : ScalarOf(memory.Index, context, pointerSize * 8, 0);
        if (Sum(Scale(scalar, Math.Max(1, memory.Scale)), new Scalar(null, 0, memory.Addend)) is not { } bytes) return null;
        long fieldOffset;
        try { fieldOffset = ((checked(bytes.Offset - 4L * pointerSize) % size) + size) % size; }
        catch (OverflowException) { return null; }
        if (fieldOffset > size - access.MemoryAccessSize || !valueElement && fieldOffset != 0
            || lane != null && (lane.Ordered || lane.ByteCount != access.MemoryAccessSize || lane.Offset < 0
                || fieldOffset < lane.Offset || lane.TransferByteCount <= 0
                || lane.Offset > lane.TransferByteCount - lane.ByteCount
                || fieldOffset - lane.Offset > size - lane.TransferByteCount)
            || Sum(bytes, new Scalar(null, 0, -fieldOffset)) is not { } elementBytes
            || !CheckedIndex(access, new Address(array, elementBytes), size, pointerSize, context, out var index)) return null;
        return index is Immediate constant
            ? new MemoryOperand(array, null, checked(4L * pointerSize + constant.Value * size + fieldOffset))
            : new MemoryOperand(array, index, 4L * pointerSize + fieldOffset, (int)size);
    }

    // Recover inline fields only, using real managed metadata. A typed ref consumer selects between
    // a whole element and its first (possibly nested) field at the same native address.
    private static bool ReferencePath(LocalVariable result, TypeAnalysisContext element, long offset, long size,
        int pointerSize, MatchContext context, out List<(FieldAnalysisContext Field, long Offset)> path,
        out TypeAnalysisContext referent, out long displacement, out HashSet<LocalVariable> aliases)
    {
        path = []; referent = element; aliases = [];
        displacement = 0;
        // Folded checked indices can carry a negative constant bias. Preserve the existing exact
        // whole-element proof without imposing a positive-offset requirement on that affine form.
        if (ReferenceUses(result, element, context, out aliases)) return true;
        if (offset < 4L * pointerSize) return false;
        displacement = (offset - 4L * pointerSize) % size;
        var next = RecursiveFieldAccess.AddressPath(element, displacement, pointerSize);
        while (next != null && path.Count + next.Count <= 8)
        {
            path.AddRange(next);
            referent = path[^1].Field.FieldType;
            if (ReferenceUses(result, referent, context, out aliases)) return true;
            if (!referent.IsValueType) return false;
            next = RecursiveFieldAccess.AddressPath(referent, 0, pointerSize);
        }
        return false;
    }

    internal static bool ReferenceUses(LocalVariable result, TypeAnalysisContext element, MatchContext context, out HashSet<LocalVariable> aliases)
    {
        aliases = []; var pending = new Queue<LocalVariable>(); pending.Enqueue(result); var consumed = false;
        while (pending.Count != 0)
        {
            var local = pending.Dequeue();
            if (!aliases.Add(local)) continue;
            if (!Stable(local, context)) return false;
            foreach (var reader in context.DistinctReaders(local))
            {
                if (reader is { OpCode: OpCode.Move, Operands: [LocalVariable copy, LocalVariable source] } && ReferenceEquals(local, source))
                {
                    if (!WholeCopy(reader, context.Method.AppContext.Binary.PointerSizeBytes * 8)) return false;
                    pending.Enqueue(copy); continue;
                }
                if (!reader.HasSignatureArguments || reader.Operands[0] is not MethodAnalysisContext callee) return false;
                var first = reader.OpCode == OpCode.Call ? 2 : 1;
                var last = first + (callee.IsStatic ? 0 : 1) + callee.Parameters.Count;
                for (var i = first; i < Math.Min(last, reader.Operands.Count); i++)
                {
                    if (!ReferenceEquals(reader.Operands[i], local))
                    {
                        if (MatchContext.ReadLocals(new Instruction(-1, OpCode.Return, reader.Operands[i])).Contains(local)) return false;
                        continue;
                    }
                    TypeAnalysisContext? referent = !callee.IsStatic && i == first
                        ? callee.DeclaringType is { IsValueType: true } receiver ? receiver : null
                        : callee.Parameters[i - first - (callee.IsStatic ? 0 : 1)].ParameterType is ByRefTypeAnalysisContext byRef ? byRef.ElementType : null;
                    if (!Inference.ReferenceTypeConstraints.Same(referent, element)) return false;
                    consumed = true;
                }
            }
        }
        return consumed;
    }

    private static bool CheckedIndex(Instruction producer, Address address, long size, int pointerSize, MatchContext context, out IOperand index)
    {
        index = null!;
        // A successfully allocated fixed-length array is a range proof in its own
        // right. Optimized native code need not repeat a bounds check for an in-range
        // constant element address. Follow only stable, dominating SSA copies.
        var constantOffset = address.Bytes.Offset - 4L * pointerSize;
        if (address.Bytes.Root == null && constantOffset >= 0 && constantOffset % size == 0
            && constantOffset / size <= int.MaxValue && address.Array is { } allocationArray)
        {
            var current = allocationArray; var use = producer; var visited = new HashSet<LocalVariable>();
            while (visited.Add(current) && Stable(current, context)
                && context.Definitions.TryGetValue(current, out var allocation) && context.Dominates(allocation, use))
            {
                if (allocation is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }
                    && WholeCopy(allocation, pointerSize * 8))
                { current = copied; use = allocation; continue; }
                var allocatedType = allocation is { OpCode: OpCode.NewArr, Operands: [_, SzArrayTypeAnalysisContext typedArray, _] }
                    ? typedArray : NativeArrayAllocation.ResultType(allocation);
                IOperand? length = allocation.OpCode == OpCode.NewArr && allocation.Operands.Count == 3 ? allocation.Operands[2]
                    : allocation.Operands.Count >= 4 ? allocation.Operands[3] : null;
                if (Inference.ReferenceTypeConstraints.Same(allocatedType, current.Type)
                    && length is Immediate { Value: >= 0 and <= int.MaxValue } count && constantOffset / size < count.Value)
                { index = new Immediate(constantOffset / size); return true; }
                break;
            }
        }
        var home = context.HomeBlock[producer];
        // Address/operand rewrites keep CFG edges intact. Share the same topology snapshot
        // used by instruction dominance instead of rebuilding it for every array access.
        var dominators = context.BlockDominators;
        foreach (var guard in context.Cfg.Blocks)
        {
            if (guard.Successors.Count != 2 || guard.Instructions.LastOrDefault() is not
                { OpCode: OpCode.ConditionalJump, Operands: [Block taken, var condition] }) continue;
            foreach (var success in guard.Successors)
            {
                if (ReferenceEquals(success, guard) || success.Predecessors.Count != 1 || success.Predecessors[0] != guard
                    || !dominators.Dominates(success, home)) continue;
                var truth = ReferenceEquals(success, taken);
                var dynamicProof = Comparison(condition, truth, context, out var compare, out var candidate, out var length)
                    && (compare.IntegerComparisonWidth == pointerSize * 8
                        || pointerSize == 8 && compare.IntegerComparisonWidth == 32
                            && candidate is LocalVariable wordIndex
                            && CheckedElementStore(producer, address.Array!, wordIndex, context))
                    && ScalarOf(candidate, context, pointerSize * 8, 0) is { } checkedScalar
                    && Scale(checkedScalar, size) is { } checkedBytes
                    && Sum(checkedBytes, new(null, 0, 4L * pointerSize)) is { } expectedBytes
                    && (expectedBytes == address.Bytes
                        || compare.IntegerComparisonWidth == 32
                            && expectedBytes.Scale == address.Bytes.Scale && expectedBytes.Offset == address.Bytes.Offset
                            && expectedBytes.Root is { } checkedRoot && address.Bytes.Root is { } requestedRoot
                            && WordType(checkedRoot.Type)
                            && CheckedElementStore(producer, address.Array!, requestedRoot, context)
                            && IndexRoot(checkedRoot, true, context) is { } wordRoot
                            && ReferenceEquals(wordRoot, IndexRoot(requestedRoot, true, context)));
                if (!dynamicProof)
                {
                    var displacement = address.Bytes.Offset - 4L * pointerSize;
                    if (address.Bytes.Root != null || displacement < 0 || displacement % size != 0
                        || displacement / size > int.MaxValue
                        || !ConstantRange(condition, truth, displacement / size, context, out compare, out length)) continue;
                    candidate = new Immediate(displacement / size);
                }
                if (!context.Dominates(compare, producer)) continue;
                var grounded = false;
                if (!ArrayLengthValue(length, address.Array!, pointerSize, context, [], ref grounded) || !grounded) continue;
                index = candidate;
                return true;
            }
        }
        return false;
    }

    internal static bool CheckedConstantElement(Instruction access, LocalVariable array, long index, long size, MatchContext context)
    {
        if (index < 0 || index > int.MaxValue || size <= 0 || !Stable(array, context)) return false;
        var pointerSize = context.Method.AppContext.Binary.PointerSizeBytes;
        try
        {
            return CheckedIndex(access, new Address(array, new Scalar(null, 0, checked(index * size + 4L * pointerSize))),
                size, pointerSize, context, out _);
        }
        catch (OverflowException) { return false; }
    }

    // A complete element store already has its stride proved. Reuse the array identity, guard direction and
    // dominance rules while respecting the difference between a word comparison and a pointer-width index.
    internal static bool CheckedElementStore(Instruction store, LocalVariable array, LocalVariable index, MatchContext context)
    {
        if (!Stable(index, context) || !Stable(array, context)) return false;
        var home = context.HomeBlock[store]; var dominators = context.BlockDominators;
        HashSet<(Block Guard, Block Success)>? checkedEdges = null;
        foreach (var guard in context.Cfg.Blocks)
        {
            if (guard.Successors.Count != 2 || guard.Instructions.LastOrDefault() is not
                { OpCode: OpCode.ConditionalJump, Operands: [Block taken, var condition] }) continue;
            foreach (var success in guard.Successors)
            {
                if (ReferenceEquals(success, guard)
                    || !Comparison(condition, ReferenceEquals(success, taken), context, out var comparison, out var checkedIndex, out var length)
                    || comparison.IntegerComparisonWidth is not (32 or 64)
                    || !context.Dominates(comparison, guard.Instructions[^1])) continue;
                var word = comparison.IntegerComparisonWidth == 32;
                if (word && index.Type?.FullName is not ("System.Int32" or "System.UInt32")
                    && !WordExtension(index) && !NativeWordValue(index, []) && !FullWidthArrayBound()) continue;
                var checkedRoot = IndexRoot(checkedIndex, word, context);
                var requestedRoot = IndexRoot(index, word, context);
                if (checkedRoot == null || !ReferenceEquals(checkedRoot, requestedRoot)) continue;
                var grounded = false;
                if (!ArrayLengthValue(length, array, context.Method.AppContext.Binary.PointerSizeBytes, context, [], ref grounded) || !grounded) continue;
                if (success.Predecessors.Count == 1 && success.Predecessors[0] == guard
                    && dominators.Dominates(success, home) && context.Dominates(comparison, store)) return true;
                // At a join, no single successful check need dominate the access.
                // Initially accept only pointer-width checks for this path proof;
                // word checks still require the existing dominating width proof.
                if (!word) (checkedEdges ??= []).Add((guard, success));
            }
        }
        return checkedEdges != null && CheckedArrayIncomingPaths.Prove(context, home, checkedEdges,
            [array, index, IndexRoot(index, false, context)!]);

        // A prior X-register check against any managed array's length proves this same
        // SSA index fits in a word. A subsequent W check must still prove the exact
        // array snapshot used by the access; reloading a field never inherits its bound.
        bool FullWidthArrayBound()
        {
            foreach (var guard in context.Cfg.Blocks)
            {
                if (guard.Successors.Count != 2 || guard.Instructions.LastOrDefault() is not
                    { OpCode: OpCode.ConditionalJump, Operands: [Block taken, var condition] }) continue;
                foreach (var success in guard.Successors)
                {
                    if (success == guard || success.Predecessors.Count != 1 || success.Predecessors[0] != guard
                        || !dominators.Dominates(success, home)
                        || !Comparison(condition, ReferenceEquals(success, taken), context, out var comparison, out var checkedIndex, out var length)
                        || comparison.IntegerComparisonWidth != 64 || !context.Dominates(comparison, store)
                        || IndexRoot(checkedIndex, false, context) is not { } root || !ReferenceEquals(root, IndexRoot(index, false, context))) continue;
                    foreach (var candidate in LengthArrays(length, []))
                    {
                        var grounded = false;
                        if (ArrayLengthValue(length, candidate, context.Method.AppContext.Binary.PointerSizeBytes, context, [], ref grounded)
                            && grounded) return true;
                    }
                }
            }
            return false;
        }

        IEnumerable<LocalVariable> LengthArrays(IOperand value, HashSet<LocalVariable> seen)
        {
            if (value is ArrayLength length) { yield return length.Array; yield break; }
            if (value is MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext } source, Index: null, Scale: 0, Addend: 24 })
            { yield return source; yield break; }
            if (value is not LocalVariable local || !seen.Add(local) || Definition(local, context) is not { } definition) yield break;
            if (definition.OpCode is not (OpCode.Move or OpCode.Convert or OpCode.And or OpCode.Phi)) yield break;
            foreach (var operand in definition.Operands.Skip(1))
                foreach (var candidate in LengthArrays(operand, seen)) yield return candidate;
        }

        bool WordExtension(LocalVariable index)
        {
            var seen = new HashSet<LocalVariable>();
            while (Stable(index, context) && seen.Add(index))
            {
                var definition = Definition(index, context);
                if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }) { index = copied; continue; }
                return definition is { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext { FullName: "System.Int64" or "System.UInt64" }, var source, ..] }
                    && (definition.Operands.Count == 3 || definition.Operands is [_, _, _, TypeAnalysisContext contract] && WordType(contract))
                    && WordType(context.TypeOf(source));
            }
            return false;
        }

        // Native W writes zero the upper half regardless of the type later
        // inferred for a local. A phi is word-sized only when every incoming
        // definition proves that fact; an unknown back edge is not evidence.
        bool NativeWordValue(IOperand value, HashSet<LocalVariable> visiting)
        {
            if (value is Immediate immediate) return immediate.Value is >= 0 and <= uint.MaxValue;
            if (value is not LocalVariable local || !Stable(local, context) || !visiting.Add(local)) return false;
            var definition = Definition(local, context);
            var result = definition is { IntegerArithmeticWidth: 32,
                OpCode: OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.And or OpCode.Or or OpCode.Xor }
                || definition is { OpCode: OpCode.Phi, Operands.Count: > 1 }
                    && definition.Operands.Skip(1).All(input => NativeWordValue(input, visiting));
            visiting.Remove(local);
            return result;
        }
    }

    // Enums retain their managed identity, while their metadata-defined underlying
    // word has the same sign/zero extension and bounds semantics as Int32/UInt32.
    private static bool WordType(TypeAnalysisContext? type)
        => (type?.IsEnumType == true ? type.EnumUnderlyingType : type)?.FullName is "System.Int32" or "System.UInt32";

    // Extra type evidence must not turn a floating conversion into an identity
    // on the low word. Only integral source contracts support this bounds proof.
    private static LocalVariable? IndexRoot(IOperand value, bool lowWord, MatchContext context)
    {
        var seen = new HashSet<LocalVariable>();
        while (value is LocalVariable local && Stable(local, context) && seen.Add(local))
        {
            var definition = Definition(local, context);
            if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }) { value = copied; continue; }
            if (lowWord && definition is { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext { FullName: "System.Int32" or "System.UInt32" }, LocalVariable input, ..] }
                && IntegralSourceContract(definition)
                && input.Type?.FullName is null or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr") { value = input; continue; }
            if (lowWord && definition is { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext { FullName: "System.Int64" or "System.UInt64" }, LocalVariable { Type.FullName: "System.Int32" or "System.UInt32" } extended, ..] }
                && IntegralSourceContract(definition))
            { value = extended; continue; }
            return local;
        }
        return null;
    }


    private static bool IntegralSourceContract(Instruction conversion) => conversion.Operands.Count == 3
        || conversion.Operands is [_, _, _, TypeAnalysisContext { FullName: "System.Int32" or "System.UInt32"
            or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr" }];

    private static bool Comparison(IOperand condition, bool truth, MatchContext context, out Instruction comparison, out IOperand index, out IOperand length)
    {
        index = length = null!;
        if (!ComparisonValue(condition, ref truth, context, out comparison)) return false;
        var forward = comparison.OpCode == OpCode.CheckLessUnsigned && truth || comparison.OpCode == OpCode.CheckGreaterOrEqualUnsigned && !truth;
        var reverse = comparison.OpCode == OpCode.CheckGreaterUnsigned && truth || comparison.OpCode == OpCode.CheckLessOrEqualUnsigned && !truth;
        if (!forward && !reverse) return false;
        index = comparison.Operands[forward ? 1 : 2]; length = comparison.Operands[forward ? 2 : 1];
        return true;
    }

    private static bool ComparisonValue(IOperand condition, ref bool truth, MatchContext context, out Instruction comparison)
    {
        comparison = null!; var seen = new HashSet<LocalVariable>();
        while (condition is LocalVariable local && seen.Add(local) && Definition(local, context) is { } definition)
        {
            if (definition.OpCode == OpCode.Move) { condition = definition.Operands[1]; continue; }
            if (definition.OpCode == OpCode.Not) { truth = !truth; condition = definition.Operands[1]; continue; }
            if (definition.Operands.Count != 3) return false;
            if (definition.OpCode is < OpCode.CheckEqual or > OpCode.CheckLessOrEqual) return false;
            comparison = definition;
            return true;
        }
        return false;
    }

    private static bool ConstantRange(IOperand condition, bool truth, long index, MatchContext context, out Instruction comparison, out IOperand length)
    {
        length = null!;
        if (!ComparisonValue(condition, ref truth, context, out comparison)) return false;
        var op = comparison.OpCode;
        Immediate? constant = comparison.Operands[2] is Immediate immediate ? immediate : null;
        length = comparison.Operands[1];
        if (constant == null && comparison.Operands[1] is Immediate reversed)
        {
            constant = reversed; length = comparison.Operands[2];
            op = op switch
            {
                OpCode.CheckGreater => OpCode.CheckLess, OpCode.CheckLess => OpCode.CheckGreater,
                OpCode.CheckGreaterOrEqual => OpCode.CheckLessOrEqual, OpCode.CheckLessOrEqual => OpCode.CheckGreaterOrEqual,
                OpCode.CheckGreaterUnsigned => OpCode.CheckLessUnsigned, OpCode.CheckLessUnsigned => OpCode.CheckGreaterUnsigned,
                OpCode.CheckGreaterOrEqualUnsigned => OpCode.CheckLessOrEqualUnsigned, OpCode.CheckLessOrEqualUnsigned => OpCode.CheckGreaterOrEqualUnsigned,
                _ => op,
            };
        }
        // CLR array length and this constant are both within signed Int32. Their ordered comparison has the
        // same meaning at native word or pointer width; a != 0 check also proves element zero exists.
        if (constant is not { } bound || bound.Value is < 0 or > int.MaxValue) return false;
        var minimumLength = op switch
        {
            OpCode.CheckGreater or OpCode.CheckGreaterUnsigned when truth => bound.Value + 1,
            OpCode.CheckLessOrEqual or OpCode.CheckLessOrEqualUnsigned when !truth => bound.Value + 1,
            OpCode.CheckGreaterOrEqual or OpCode.CheckGreaterOrEqualUnsigned when truth => bound.Value,
            OpCode.CheckLess or OpCode.CheckLessUnsigned when !truth => bound.Value,
            OpCode.CheckEqual when truth => bound.Value,
            OpCode.CheckNotEqual when !truth => bound.Value,
            OpCode.CheckNotEqual when truth && bound.Value == 0 => 1,
            OpCode.CheckEqual when !truth && bound.Value == 0 => 1,
            _ => -1,
        };
        return minimumLength > index;
    }

    private static bool ArrayLengthValue(IOperand value, LocalVariable array, int pointerSize, MatchContext context, HashSet<LocalVariable> seen, ref bool grounded)
    {
        if (value is ArrayLength length && SameArray(length.Array, array, context)
            || value is MemoryOperand { Base: LocalVariable source, Index: null, Scale: 0 } memory
                && memory.Addend == 3L * pointerSize && SameArray(source, array, context))
        { grounded = true; return true; }
        if (value is not LocalVariable local || !Stable(local, context)) return false;
        if (!seen.Add(local)) return true; // a phi cycle is accepted only with at least one real array-length source
        if (Definition(local, context) is not { } definition) return false;
        if (definition.OpCode == OpCode.Move) return ArrayLengthValue(definition.Operands[1], array, pointerSize, context, seen, ref grounded);
        if (definition.OpCode == OpCode.Convert && definition.Operands is [_, TypeAnalysisContext { FullName: "System.UInt64" or "System.Int64" or "System.UInt32" or "System.Int32" }, var converted, ..])
            return ArrayLengthValue(converted, array, pointerSize, context, seen, ref grounded);
        // A native low-word length mask still supplies a safe upper bound on this array.
        // Keep the mask in the graph: proving the bound must not change its numeric semantics.
        if (definition is { OpCode: OpCode.And, IntegerArithmeticWidth: 64,
                Operands: [_, var lengthSource, Immediate { Value: 4294967295 }] })
            return ArrayLengthValue(lengthSource, array, pointerSize, context, seen, ref grounded);
        if (definition.OpCode != OpCode.Phi || definition.Operands.Count < 2) return false;
        foreach (var sourceValue in definition.Operands.Skip(1))
            if (!ArrayLengthValue(sourceValue, array, pointerSize, context, seen, ref grounded)) return false;
        return true;
    }

    private static bool SameArray(LocalVariable a, LocalVariable b, MatchContext context)
        => Stable(a, context) && Stable(b, context) && CopyRoot(a, context) is { } root && ReferenceEquals(root, CopyRoot(b, context));

    private static bool WholeCopy(Instruction instruction, int width)
        => (instruction.IntegerMoveWidth == 0 || instruction.IntegerMoveWidth == width)
            && instruction.FloatingMoveWidth == 0 && instruction.IntegerToFloatBitMoveWidth == 0
            && instruction.MemoryAccessSize == 0 && instruction.NativeMemoryAccess == null
            && instruction.NativeMemoryLane == null && instruction.NativeSimdOperation == null;

    private static LocalVariable? CopyRoot(LocalVariable local, MatchContext context)
    {
        var seen = new HashSet<LocalVariable>();
        while (seen.Add(local) && Definition(local, context) is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] } copy && Stable(source, context))
        {
            if (!WholeCopy(copy, context.Method.AppContext.Binary.PointerSizeBytes * 8)
                && !FrameReferenceCopy(copy, context)) return null;
            local = source;
        }
        return local;
    }

    private static bool FrameReferenceCopy(Instruction copy, MatchContext context)
    {
        var size = context.Method.AppContext.Binary.PointerSizeBytes;
        return copy is { Operands: [LocalVariable { Type: SzArrayTypeAnalysisContext } target,
                LocalVariable { Type: SzArrayTypeAnalysisContext } source],
                NativeMemoryAccess: { Signed: false, Floating: false, Ordered: false } native,
                NativeMemoryLane: null, FloatingMoveWidth: 0, IntegerToFloatBitMoveWidth: 0 }
            && copy.MemoryAccessSize == size && native.ByteCount == size && native.RegisterWidth == size * 8
            && (copy.IntegerMoveWidth == 0 || copy.IntegerMoveWidth == size * 8)
            && (FrameSlots.OffsetOf(target) != null || FrameSlots.OffsetOf(source) != null)
            && Stable(target, context) && Stable(source, context)
            && Inference.ReferenceTypeConstraints.Same(target.Type, source.Type);
    }

    private static Instruction? Definition(LocalVariable local, MatchContext context)
        => Stable(local, context) && context.Definitions.TryGetValue(local, out var definition) ? definition : null;

    internal static bool Stable(LocalVariable local, MatchContext context)
    {
        const string key = "array-address-escaped-slots";
        if (!context.Scratch.TryGetValue(key, out var value))
        {
            var slots = new HashSet<LocalVariable>();
            foreach (var instruction in context.Cfg.Instructions)
            {
                foreach (var operand in instruction.Operands)
                    if (operand is AddressOf { Target: LocalVariable addressed }) slots.Add(addressed);
                    else if (operand is AddressOf { Target: FieldReference { Local: { } owner } }) slots.Add(owner);
                if (instruction is { OpCode: OpCode.Move, Operands: [FieldReference { Local: { Type.IsValueType: true } stored }, _] }) slots.Add(stored);
            }
            value = slots; context.Scratch[key] = slots;
        }
        // A parameter already has its entry definition. One later assignment
        // must not be mistaken for an immutable SSA value used by an older guard.
        return !context.MultiplyDefined.Contains(local)
            && !(local.ParameterIndex >= 0 && context.Definitions.ContainsKey(local))
            && !((HashSet<LocalVariable>)value).Contains(local);
    }

    private static Address? AddressOf(IOperand value, MatchContext context, int width, int depth)
    {
        if (depth > 12) return null;
        if (value is LocalVariable local)
        {
            if (!Stable(local, context)) return null;
            if (local.Type is SzArrayTypeAnalysisContext) return CopyRoot(local, context) is { } root ? new(root, new(null, 0, 0)) : null;
            if (Definition(local, context) is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] } copy)
                return WholeCopy(copy, width) ? AddressOf(source, context, width, depth + 1) : null;
            if (Definition(local, context) is { OpCode: OpCode.Add, Operands: [_, var left, var right] } add && add.IntegerArithmeticWidth == width
                && AddressOf(left, context, width, depth + 1) is { } a && AddressOf(right, context, width, depth + 1) is { } b)
            {
                if (a.Array != null && b.Array != null || Sum(a.Bytes, b.Bytes) is not { } bytes) return null;
                return new(a.Array ?? b.Array, bytes);
            }
        }
        return ScalarOf(value, context, width, depth + 1) is { } scalar ? new(null, scalar) : null;
    }

    private static Scalar? ScalarOf(IOperand value, MatchContext context, int width, int depth)
    {
        if (depth > 12) return null;
        if (value is Immediate immediate) return new(null, 0, immediate.Value);
        if (value is not LocalVariable local || !Stable(local, context)) return null;
        if (local.Type != null && local.Type.FullName is not ("System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr")) return null;
        var definition = Definition(local, context);
        if (definition is { OpCode: OpCode.Move, Operands: [_, var source] })
            return WholeCopy(definition, width) ? ScalarOf(source, context, width, depth + 1) : null;
        // An identical word conversion is a snapshot of the same mathematical
        // index. Keep the snapshot instruction; normalize only this proof's root.
        // A wide-to-word conversion, or a signedness change, is not an identity.
        if (definition is { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext target, LocalVariable same, ..] }
            && target.FullName is "System.Int32" or "System.UInt32"
            && same.Type?.FullName == target.FullName
            && (definition.Operands.Count == 3 || definition.Operands is [_, _, _, TypeAnalysisContext contract]
                && contract.FullName == target.FullName))
            return ScalarOf(same, context, width, depth + 1);
        if (definition is { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, var a, var b] } && definition.IntegerArithmeticWidth == width
            && ScalarOf(a, context, width, depth + 1) is { } lhs && ScalarOf(b, context, width, depth + 1) is { } rhs)
            return Sum(lhs, definition.OpCode == OpCode.Subtract ? Scale(rhs, -1) : rhs);
        if (definition is { OpCode: OpCode.ShiftLeft, Operands: [_, var shifted, Immediate { Value: >= 0 and <= 30 } shift] } && definition.IntegerShiftWidth == width)
            return Scale(ScalarOf(shifted, context, width, depth + 1), 1L << (int)shift.Value);
        if (definition is { OpCode: OpCode.Multiply, Operands: [_, var multiplied, Immediate factor] } && definition.IntegerArithmeticWidth == width)
            return Scale(ScalarOf(multiplied, context, width, depth + 1), factor.Value);
        return new(local, 1, 0);
    }

    private static Scalar? Sum(Scalar? a, Scalar? b)
    {
        if (a is not { } left || b is not { } right || left.Root != null && right.Root != null && !ReferenceEquals(left.Root, right.Root)) return null;
        try { return new(left.Root ?? right.Root, checked(left.Scale + right.Scale), checked(left.Offset + right.Offset)); }
        catch (OverflowException) { return null; }
    }

    private static Scalar? Scale(Scalar? value, long factor)
    {
        if (value is not { } scalar) return null;
        try { return new(scalar.Root, checked(scalar.Scale * factor), checked(scalar.Offset * factor)); }
        catch (OverflowException) { return null; }
    }
}
