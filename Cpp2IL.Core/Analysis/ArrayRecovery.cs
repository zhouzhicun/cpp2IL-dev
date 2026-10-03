using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Turns the raw Il2CppArray layout (header, then length, then inline elements) back into array ops
public static class ArrayRecovery
{
    // Il2CppArray is {Il2CppObject obj; void* bounds; il2cpp_array_size_t max_length;} then the elements, on all versions(?)
    private static long LengthOffset(int pointerSize) => 3L * pointerSize;
    private static long ElementsOffset(int pointerSize) => 4L * pointerSize;

    public static void Run(MethodAnalysisContext method)
    {
        RecoverAccesses(method);
        CompositeArrayAccessRecovery.Run(method);
        ArrayFieldStoreRecovery.RecoverScalarElements(method);
        RecoverStructElementAddresses(method);
        PackedFloatSnapshotRecovery.Run(method);
        ArrayElementCheckRecovery.Run(method);
        GroupInitialisers(method.ControlFlowGraph!);
    }

    private static void RecoverAccesses(MethodAnalysisContext method)
    {
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;

        // The compiler often hoists "array + elements offset" into its own local and indexes off that. Fold such
        // bases back onto the array so the access is recognisable as an element.
        var elementBases = new Dictionary<LocalVariable, (LocalVariable Array, long Offset)>();
        var scaledBases = new Dictionary<LocalVariable, (LocalVariable Array, IOperand Index, int Scale)>();
        var shifts = new Dictionary<LocalVariable, (LocalVariable Value, int Amount)>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction is { OpCode: OpCode.ShiftLeft, Operands: [LocalVariable shifted, LocalVariable shiftedValue, Immediate { Value: var amount }] } && amount is >= 0 and <= 4)
                shifts[shifted] = (shiftedValue, (int)amount);
        }

        // an array that copy propagation left as the field it was loaded from: back into a local, so the element
        // access has an array local to name
        var materialised = new List<(Instruction Before, Instruction Inserted)>();
        var structArrayScales = new HashSet<(LocalVariable Scaled, long Stride)>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.Add,
                    Operands: [LocalVariable, LocalVariable { Type: SzArrayTypeAnalysisContext arrayType }, LocalVariable factor] }
                && arrayType.ElementType.IsValueType)
                structArrayScales.Add((factor, MetadataElementSize(arrayType.ElementType, pointerSize)));
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction is { OpCode: OpCode.Add, Operands: [LocalVariable, FieldReference { Field.FieldType: SzArrayTypeAnalysisContext fieldArrayType } arrayField, LocalVariable or Immediate] })
            {
                var arrayLocal = new LocalVariable("array", new Register(null, "ARRAY"), fieldArrayType);
                materialised.Add((instruction, new Instruction(-1, OpCode.Move, arrayLocal, arrayField)));
                instruction.SetOperand(1, arrayLocal);
            }
            // A prior array pass can turn the source index into an ArrayAccess. Preserve that
            // value at the multiply: the address expression must use this index snapshot,
            // not a later read of an array that may change on another path.
            if (instruction is { OpCode: OpCode.Multiply, IntegerArithmeticWidth: 64,
                    Operands: [LocalVariable scaled, ArrayAccess source, Immediate { Value: var stride }] }
                && structArrayScales.Contains((scaled, stride)))
            {
                var snapshot = new LocalVariable("arrayIndex", new Register(null, "ARRAYINDEX"),
                    (source.Array.Type as SzArrayTypeAnalysisContext)?.ElementType);
                materialised.Add((instruction, new Instruction(-1, OpCode.Move, snapshot, source)));
                instruction.SetOperand(1, snapshot);
            }
        }
        if (materialised.Count > 0)
        {
            var homes = new Dictionary<Instruction, Block>();
            foreach (var block in method.ControlFlowGraph!.Blocks)
                foreach (var instruction in block.Instructions)
                    homes[instruction] = block;
            foreach (var (before, inserted) in materialised)
                if (homes.TryGetValue(before, out var block))
                    block.Instructions.Insert(block.Instructions.IndexOf(before), inserted);
        }

        // (a hoisted base is only the sum it was defined as when that is its single definition: out of SSA a loop's
        // element pointer p = arr + k; p = p + size shares one local, and [p - m] is not [arr + k - m])
        var definitionCounts = new Dictionary<LocalVariable, int>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction.Destination is LocalVariable defined)
                definitionCounts[defined] = definitionCounts.GetValueOrDefault(defined) + 1;

        var adjustments = new List<(Instruction Before, Instruction Inserted)>();

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.Destination is LocalVariable multiplyDefined && definitionCounts.GetValueOrDefault(multiplyDefined) > 1)
                continue;

            // the array read straight off a field into the sum (this.buffer + this.position): give it a local so the
            // access can be an element of it
            if (instruction is { OpCode: OpCode.Add, Operands: [LocalVariable fieldArrayHoisted, FieldReference { Field.FieldType: SzArrayTypeAnalysisContext fieldArrayType } arrayField, var fieldArrayIndex] }
                && fieldArrayIndex is LocalVariable or FieldReference { Field.FieldType.FullName: "System.Int32" or "System.UInt32" or "System.Int64" or "System.IntPtr" })
            {
                var arrayHolder = new LocalVariable("array", new Register(null, "ARRAY")) { Type = fieldArrayType };
                adjustments.Add((instruction, new Instruction(-1, OpCode.Move, arrayHolder, arrayField)));
                instruction.SetOperand(1, arrayHolder);
            }

            if (instruction is { OpCode: OpCode.Add, Operands: [LocalVariable hoisted, LocalVariable { Type: SzArrayTypeAnalysisContext } arrayLocal, Immediate { Value: var elementsOffset }] }
                && elementsOffset >= ElementsOffset(pointerSize))
                elementBases[hoisted] = (arrayLocal, elementsOffset);

            // array + (index << k): the element's address before the header offset is applied
            if (instruction is { OpCode: OpCode.Add, Operands: [LocalVariable scaledHoisted, LocalVariable { Type: SzArrayTypeAnalysisContext } scaledArray, LocalVariable scaledIndex] })
            {
                // Struct normalization validates the reaching expression at the access. Keep its
                // snapshot local here: the global shift table can describe a different definition.
                if (!HasStructElements(scaledArray) && shifts.TryGetValue(scaledIndex, out var shift))
                    scaledBases[scaledHoisted] = (scaledArray, shift.Value, 1 << shift.Amount);
                else
                    scaledBases[scaledHoisted] = (scaledArray, scaledIndex, 1);
            }
            // array + field (a byte[] indexed by a position field, the load forwarded into the add): scale 1
            else if (instruction is { OpCode: OpCode.Add, Operands: [LocalVariable fieldHoisted, LocalVariable { Type: SzArrayTypeAnalysisContext } fieldArray, FieldReference { Field.FieldType.FullName: "System.Int32" or "System.UInt32" or "System.Int64" or "System.IntPtr" } fieldIndex] })
                scaledBases[fieldHoisted] = (fieldArray, fieldIndex, 1);
        }

        var affineDefinitions = SingleDefinitions(method.ControlFlowGraph!);

        // out of SSA a lifter temporary (the shifted index) is written in several blocks; for an access, the
        // definition that reaches it is the nearest one above it in its own block
        var blockOf = new Dictionary<Instruction, Block>();
        foreach (var block in method.ControlFlowGraph!.Blocks)
            foreach (var instruction in block.Instructions)
                blockOf[instruction] = block;

        ArrayAddressDetector? addresses = null;
        var scalarReads = new Dictionary<MemoryOperand, (Instruction Read, LocalVariable Value)>();

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            RecoverAllocation(instruction);

            var localDefinitions = affineDefinitions;
            if (instruction.Operands.Any(o => o is MemoryOperand { Index: LocalVariable multi } && affineDefinitions.TryGetValue(multi, out var single) && single == null)
                && blockOf.TryGetValue(instruction, out var home))
            {
                localDefinitions = new Dictionary<LocalVariable, Instruction?>(affineDefinitions);
                var at = home.Instructions.IndexOf(instruction);
                for (var back = at - 1; back >= 0; back--)
                    if (home.Instructions[back].Destination is LocalVariable defined && localDefinitions.TryGetValue(defined, out var existing) && existing == null)
                        localDefinitions[defined] = home.Instructions[back];
            }

            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                if (instruction.Operands[i] is MemoryOperand { Base: LocalVariable hoistedBase } hoistedAccess
                    && elementBases.TryGetValue(hoistedBase, out var origin)
                    && (!HasStructElements(origin.Array) || (addresses ??= new ArrayAddressDetector(method.ControlFlowGraph, pointerSize)).CanReuseHoistedBase(hoistedBase, instruction)))
                {
                    instruction.SetOperand(i, new MemoryOperand(origin.Array, hoistedAccess.Index, origin.Offset + hoistedAccess.Addend, hoistedAccess.Scale));
                }
                else if (instruction.Operands[i] is MemoryOperand { Base: LocalVariable scaledBase, Index: null } scaledAccess
                    && scaledBases.TryGetValue(scaledBase, out var scaledOrigin)
                    && (!HasStructElements(scaledOrigin.Array) || (addresses ??= new ArrayAddressDetector(method.ControlFlowGraph, pointerSize)).CanReuseHoistedBase(scaledBase, instruction)))
                {
                    instruction.SetOperand(i, new MemoryOperand(scaledOrigin.Array, scaledOrigin.Index, scaledAccess.Addend, scaledOrigin.Scale));
                }
                // a register reused for several element addresses (x12 = arr + i; ...; w12 = [x10 + 0x20]) is
                // multiply defined out of SSA; for this access it is whatever its nearest definition above in the
                // same block says, provided the array and index it was formed from are not rewritten in between
                else if (instruction.Operands[i] is MemoryOperand { Base: LocalVariable reusedBase, Index: null } reusedAccess
                    && definitionCounts.GetValueOrDefault(reusedBase) > 1 && blockOf.TryGetValue(instruction, out var reuseHome)
                    && NearestHoistedDefinition(reuseHome, instruction, reusedBase, shifts) is var (reusedArray, reusedIndex, reusedScale)
                    && (!HasStructElements(reusedArray) || (addresses ??= new ArrayAddressDetector(method.ControlFlowGraph, pointerSize)).CanReuseHoistedBase(reusedBase, instruction)))
                {
                    instruction.SetOperand(i, new MemoryOperand(reusedArray, reusedIndex, reusedAccess.Addend, reusedScale));
                }

                if (instruction.Operands[i] is MemoryOperand { Base: LocalVariable { Type: not SzArrayTypeAnalysisContext } } indirect
                    && (addresses ??= new ArrayAddressDetector(method.ControlFlowGraph, pointerSize)).ResolveBase(indirect, instruction) is { } resolved)
                    instruction.SetOperand(i, resolved);

                if (instruction.Operands[i] is not MemoryOperand memory
                    || memory.Base is not LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array)
                    continue;

                // A comparison made from an already loaded register has no native memory width.
                // Copy propagation can reinsert its original address as a second apparent read.
                // Reuse the exact preceding scalar load only within one basic block with no
                // intervening operation; this also preserves the native index snapshot.
                if (instruction.OpCode is >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual
                    && instruction.MemoryAccessSize == 0 && instruction.NativeMemoryAccess == null
                    && scalarReads.TryGetValue(memory, out var scalar)
                    && NopsBetween(blockOf, scalar.Read, instruction))
                {
                    instruction.SetOperand(i, scalar.Value);
                    continue;
                }

                // Newly proved full-value stores have their own SSA range/stride proof. If it did not succeed,
                // the legacy scalar access heuristics must not silently turn that unresolved region into an element.
                if (i == 0 && instruction.OpCode == OpCode.Move && instruction.AggregateStoreSize > 16) continue;

                if (memory.Index == null && memory.Scale == 0 && memory.Addend == LengthOffset(pointerSize))
                {
                    instruction.SetOperand(i, new ArrayLength(array));
                    continue;
                }

                var evidence = (addresses ??= new ArrayAddressDetector(method.ControlFlowGraph, pointerSize)).Probe(memory, instruction);
                if (RecoverWholeStructRead(method, instruction, i, evidence, adjustments))
                    continue;

                var fieldAccess = StructElementField(evidence, pointerSize, instruction, i);
                var selectsField = fieldAccess != null && !WiderThan(instruction, i, fieldAccess.Value.Field.FieldType, pointerSize);
                if (!selectsField && ElementIndex(memory, arrayType, pointerSize) is { } index)
                    instruction.SetOperand(i, new ArrayAccess(array, index));
                else if (!selectsField && AffineElementIndex(memory, arrayType, pointerSize, localDefinitions) is { } affineIndex)
                    instruction.SetOperand(i, new ArrayAccess(array, affineIndex));
                else if (!selectsField && OffsetElementIndex(memory, arrayType, pointerSize) is var (indexLocal, elementDelta))
                {
                    // [array + idx*size + addend]: the header offset is folded into the index register, so the element
                    // index is idx adjusted by the constant difference, computed just before the access
                    var adjusted = new LocalVariable("index", new Register(null, "INDEX"), method.AppContext.SystemTypes.SystemInt32Type);
                    adjustments.Add((instruction, new Instruction(-1, elementDelta > 0 ? OpCode.Add : OpCode.Subtract, adjusted, indexLocal, new Immediate(Math.Abs(elementDelta)))));
                    instruction.SetOperand(i, new ArrayAccess(array, adjusted));
                }
                else if (selectsField && fieldAccess is var (elementIndex, delta, field, subOffset, elementType, nested))
                {
                    // points[i].y: the element's address through a by-ref temporary, then the field on it
                    IOperand indexOperand = elementIndex;
                    if (delta != 0 && elementIndex is LocalVariable deltaIndex)
                    {
                        var shifted = new LocalVariable("index", new Register(null, "INDEX"), pointerSize == 8
                            ? method.AppContext.SystemTypes.SystemInt64Type : method.AppContext.SystemTypes.SystemInt32Type);
                        adjustments.Add((instruction, new Instruction(-1, delta > 0 ? OpCode.Add : OpCode.Subtract, shifted, deltaIndex, new Immediate(Math.Abs(delta)))));
                        indexOperand = shifted;
                    }

                    var holder = new LocalVariable("element", new Register(null, "ELEMENT")) { Type = new ByRefTypeAnalysisContext(elementType) };
                    adjustments.Add((instruction, new Instruction(-1, OpCode.Move, holder, new AddressOf(new ArrayAccess(array, indexOperand)))));
                    instruction.SetOperand(i, nested
                        ? RecursiveFieldAccess.Resolve(elementType, holder, subOffset, instruction, pointerSize, adjustments)!
                        : new FieldReference(field, holder, (int)subOffset));
                    if (i == 1 && NativeWordFieldRead(instruction, field.FieldType))
                        instruction.IntegerMoveWidth = 32;
                    if (i == 1 && instruction is { OpCode: OpCode.Move, Destination: LocalVariable loaded })
                        scalarReads[memory] = (instruction, loaded);
                }
            }
        }

        if (adjustments.Count > 0)
        {
            var homeBlock = new Dictionary<Instruction, Block>();
            foreach (var block in method.ControlFlowGraph!.Blocks)
                foreach (var instruction in block.Instructions)
                    homeBlock[instruction] = block;

            foreach (var (before, inserted) in adjustments)
                if (homeBlock.TryGetValue(before, out var block))
                    block.Instructions.Insert(block.Instructions.IndexOf(before), inserted);
        }
    }

    // A complete native load must use the same CFG/definition-aware byte-index proof as a
    // field load. The old scalar affine path deliberately excludes value-type elements.
    private static bool RecoverWholeStructRead(MethodAnalysisContext method, Instruction instruction, int operandIndex,
        ArrayAddressDetector.Evidence? evidence, List<(Instruction Before, Instruction Inserted)> insertions)
    {
        if (evidence == null || !HasStructElements(evidence.Array)) return false;
        var managedValue = ArrayAddressDetector.IsWholeValueRead(evidence, operandIndex);
        // An integral consumer can keep the native bits of an entire small struct.
        // Recover the array read without changing that consumer into a struct value.
        // TryCapture below proves that every byte is covered by integral fields.
        var packedValue = !managedValue && method.AppContext.Binary.PointerSizeBytes == 8
            && method.AppContext.Binary.IsLittleEndian && operandIndex == 1 && evidence.FieldOffset == 0
            && instruction is { OpCode: OpCode.Move, Operands: [LocalVariable word, _],
                NativeMemoryLane: null, NativeSimdOperation: null,
                NativeMemoryAccess: { ByteCount: 4 or 8, Signed: false, Floating: false, Ordered: false } native }
            && instruction.MemoryAccessSize == native.ByteCount && native.ByteCount == evidence.ElementSize
            && native.RegisterWidth == native.ByteCount * 8
            && (native.ByteCount == 4 && word.Type?.FullName is "System.Int32" or "System.UInt32"
                || native.ByteCount == 8 && word.Type?.FullName is "System.Int64" or "System.UInt64");
        if (!managedValue && !packedValue) return false;
        LocalVariable? snapshot = null;
        IOperand? combined = null;
        List<Instruction> packedSteps = [];
        if (packedValue)
        {
            snapshot = new LocalVariable("arrayValue", new Register(null, "ARRAY_VALUE_BITS_" + method.Locals.Count), evidence.ElementType);
            if (!PackedIntegralLoadRecovery.TryCapture(method, snapshot, 0, checked((int)evidence.ElementSize),
                    instruction.Address, out combined, out packedSteps, allowWhole: true)) return false;
        }
        var result = (LocalVariable)instruction.Operands[0];
        IOperand selected = evidence.Index;
        var delta = evidence.ElementDelta;
        var index = evidence.Index;
        if (delta != 0)
        {
            // The adjustment belongs to the address expression. Keep it wide, even if the
            // source loop counter is a W register, so i + 1 cannot wrap as a 32-bit add.
            var wide = new LocalVariable("arrayIndex", new Register(null, "WHOLE_INDEX"), method.AppContext.SystemTypes.SystemInt64Type);
            var adjusted = new LocalVariable("arrayIndex", new Register(null, "WHOLE_ADJUSTED"), wide.Type);
            method.Locals.Add(wide); method.Locals.Add(adjusted);
            insertions.Add((instruction, new(-1, OpCode.Convert, wide, wide.Type!, index, (index as LocalVariable)?.Type ?? method.AppContext.SystemTypes.SystemInt64Type) { Address = instruction.Address }));
            insertions.Add((instruction, new(-1, OpCode.Add, adjusted, wide, new Immediate(delta)) { Address = instruction.Address, IntegerArithmeticWidth = 64 }));
            selected = adjusted;
        }
        var access = new ArrayAccess(evidence.Array, selected);
        if (packedValue)
        {
            method.Locals.Add(snapshot!);
            insertions.Add((instruction, new(-1, OpCode.Move, snapshot!, access)
                { Address = instruction.Address, AggregateStoreSize = evidence.ElementSize }));
            foreach (var step in packedSteps) insertions.Add((instruction, step));
            // The packed helper produces U8 bits. An explicit conversion is needed
            // for a W load, and also preserves the original signedness contract.
            instruction.OpCode = OpCode.Convert;
            instruction.SetOperands(result, result.Type!, combined!, method.AppContext.SystemTypes.SystemUInt64Type);
        }
        else
        {
            instruction.SetOperand(1, access);
            result.Type = evidence.ElementType;
        }
        return true;
    }

    private static bool NopsBetween(Dictionary<Instruction, Block> blocks, Instruction read, Instruction use)
    {
        if (!blocks.TryGetValue(read, out var block) || !blocks.TryGetValue(use, out var useBlock)
            || !ReferenceEquals(block, useBlock)) return false;
        var start = block.Instructions.IndexOf(read);
        var end = block.Instructions.IndexOf(use);
        if (start < 0 || end <= start) return false;
        for (var i = start + 1; i < end; i++)
            if (block.Instructions[i].OpCode != OpCode.Nop) return false;
        return true;
    }

    // Group initializers after an array allocation together so ILSpy decompiles them better
    private static void GroupInitialisers(ISILControlFlowGraph cfg)
    {
        var movedAny = false;

        foreach (var block in cfg.Blocks.ToList())
        {
            foreach (var allocation in block.Instructions.ToList())
            {
                if (allocation.OpCode != OpCode.NewArr || allocation.Operands[0] is not LocalVariable array)
                    continue;

                var stores = new List<(Block Block, Instruction Instruction)>();
                var current = block;
                var index = current.Instructions.IndexOf(allocation) + 1;

                while (true)
                {
                    if (index >= current.Instructions.Count)
                    {
                        // only a straight-line run can be regrouped without changing what runs when
                        if (current.Successors.Count != 1 || current.Successors[0].Predecessors.Count != 1)
                            break;

                        current = current.Successors[0];
                        index = 0;
                        continue;
                    }

                    var instruction = current.Instructions[index];

                    if (IsElementStore(instruction, array))
                    {
                        stores.Add((current, instruction));
                        index++;
                        continue;
                    }

                    if (!ReadsArray(instruction, array))
                    {
                        index++;
                        continue;
                    }

                    // Found the first read. Move the allocation and its stores immediately in front, so the whole array is built in one chain with the elements already computed.
                    if (stores.Count > 1)
                    {
                        foreach (var (storeBlock, store) in stores)
                            storeBlock.Instructions.Remove(store);

                        block.Instructions.Remove(allocation);

                        var moved = new List<Instruction> { allocation };
                        moved.AddRange(stores.Select(s => s.Instruction));

                        current.Instructions.InsertRange(current.Instructions.IndexOf(instruction), moved);
                        movedAny = true;
                    }

                    break;
                }
            }
        }

        // Emptying a block out entirely leaves branches pointing at nothing to jump to
        if (movedAny)
            cfg.RemoveEmptyBlocks();
    }

    private static bool IsElementStore(Instruction instruction, LocalVariable array) =>
        instruction.OpCode == OpCode.Move && instruction.Operands[0] is ArrayAccess { Index: Immediate } stored
                                          && ReferenceEquals(stored.Array, array)
                                          && !ReadsArray(instruction, array);

    private static bool ReadsArray(Instruction instruction, LocalVariable array)
    {
        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            if (i == 0 && instruction.OpCode == OpCode.Move)
                continue;

            var reads = instruction.Operands[i] switch
            {
                LocalVariable local => ReferenceEquals(local, array),
                ArrayAccess access => ReferenceEquals(access.Array, array),
                ArrayLength length => ReferenceEquals(length.Array, array),
                MemoryOperand memory => ReferenceEquals(memory.Base, array) || ReferenceEquals(memory.Index, array),
                AddressOf { Target: LocalVariable addressed } => ReferenceEquals(addressed, array),
                _ => false
            };

            if (reads)
                return true;
        }

        return false;
    }

    private static void RecoverAllocation(Instruction instruction)
    {
        // Call "SzArrayNew", result, typeof(T[]), length, ... - the class may still sit in a local typed as it
        if (NativeArrayAllocation.ResultType(instruction) is not { } type
            || instruction.Operands is not [_, LocalVariable result, _, { } length, ..]) return;

        instruction.OpCode = OpCode.NewArr;
        instruction.SetOperands(result, type, length);

        if (result.Type is not SzArrayTypeAnalysisContext)
            result.Type = type;
    }

    // [array + 0x20 + k*size + f] (or + idx*size): element k (or idx + k) of a struct array, field at offset f within it
    private static (IOperand Index, long Delta, FieldAnalysisContext Field, long SubOffset, TypeAnalysisContext ElementType, bool Nested)? StructElementField(
        ArrayAddressDetector.Evidence? evidence, int pointerSize, Instruction access, int operandIndex)
    {
        if (evidence == null) return null;
        var elementType = evidence.ElementType;
        if (!elementType.IsValueType || elementType.IsEnumType || IsPrimitiveName(elementType.FullName))
            return null;
        var normalized = evidence.ExpandedByteIndex;
        var subOffset = evidence.FieldOffset;
        var elementDelta = evidence.ElementDelta;
        var nestedPath = access.OpCode == OpCode.Move && access.MemoryAccessSize > 0
            && access.NativeMemoryAccess is { Ordered: false } nativeAccess && nativeAccess.ByteCount == access.MemoryAccessSize
                ? RecursiveFieldAccess.Path(elementType, subOffset, access.MemoryAccessSize, pointerSize, 0)
                : null;
        var nested = nestedPath is { Count: > 1 };
        FieldAnalysisContext? field = null;
        if (nestedPath is { Count: > 0 }) field = nestedPath[^1].Field;
        else if ((elementType.Attributes & System.Reflection.TypeAttributes.LayoutMask) == System.Reflection.TypeAttributes.ExplicitLayout)
            return null; // Known union extent does not authorize choosing an ambiguous view.
        else foreach (var (fieldOffset, candidate, _) in GenericInstanceFieldLayout.Layout(elementType, pointerSize))
        {
            if (fieldOffset == subOffset)
            {
                field = candidate;
                break;
            }
        }

        if (field == null)
            return null;

        if (subOffset == 0)
        {
            var fieldSize = TypeSizes.SizeAndAlignment(field.FieldType, pointerSize)?.Size;
            // An element's first field shares its address with the whole element. Only a scalar
            // transfer or the exact scalar lane of an HFA pack disambiguates that address.
            if (normalized && elementDelta != 0) return null;
            var scalarTransfer = fieldSize is > 0 && access.OpCode == OpCode.Move && access.MemoryAccessSize == fieldSize
                && access.NativeMemoryAccess is { Ordered: false, Signed: false } native && native.ByteCount == fieldSize
                && native.RegisterWidth == (fieldSize < 4 ? 32 : fieldSize * 8)
                && native.Floating == (field.FieldType.FullName is "System.Single" or "System.Double");
            var packedLane = access.OpCode == OpCode.PackFloatAggregate && operandIndex >= 2
                && access.Operands[1] is TypeAnalysisContext packedType && Arm64HfaLayout.Get(packedType) is { } hfa
                && operandIndex - 2 < hfa.Count && hfa[operandIndex - 2].Type.FullName == field.FieldType.FullName;
            if (!scalarTransfer && !packedLane) return null;
        }

        if (normalized)
        {
            var fieldSize = TypeSizes.SizeAndAlignment(field.FieldType, pointerSize)?.Size;
            if (fieldSize is not > 0 || access.MemoryAccessSize > 0 && access.MemoryAccessSize != fieldSize
                || access.NativeMemoryAccess is { } native && (native.Ordered || native.ByteCount != fieldSize))
                return null;
        }

        return (evidence.Index, elementDelta, field, subOffset, elementType, nested);
    }

    private static bool HasStructElements(LocalVariable array)
        => array.Type is SzArrayTypeAnalysisContext { ElementType: { IsValueType: true, IsEnumType: false } element }
           && !IsPrimitiveName(element.FullName);

    private static bool IsPrimitiveName(string fullName) =>
        fullName is "System.Boolean" or "System.Char" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
            or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr" or "System.Single" or "System.Double";

    // a vector load of the whole element (or more) must not become a single field
    private static bool WiderThan(Instruction instruction, int operandIndex, TypeAnalysisContext fieldType, int pointerSize)
    {
        if (instruction.OpCode != OpCode.Move)
            return false;

        // Native write width survives even when the source register is still untyped.
        // Never shrink an eight-byte store into its first four-byte field. Reads can
        // still carry lane provenance for PackedFloatSnapshotRecovery below; changing
        // that pipeline requires a separate proof of every packed consumer.
        var fieldSize = TypeSizes.SizeAndAlignment(fieldType, pointerSize)?.Size;
        if (operandIndex == 0 && instruction.MemoryAccessSize > 0
            && (fieldSize == null || instruction.MemoryAccessSize > fieldSize)) return true;

        var other = instruction.Operands[1 - operandIndex];
        // LDR/LDP W reads exactly one 32-bit cell even when X consumers caused
        // the destination local to be inferred as Int64. The explicit W move
        // on the recovered field preserves zero-extension for those consumers.
        if (operandIndex == 1 && NativeWordFieldRead(instruction, fieldType)) return false;
        // STR Wn writes four low bytes even when the SSA register also has Xn
        // consumers and therefore carries a 64-bit managed integer type. Native
        // width wins over that container type; emission narrows to the field type.
        if (operandIndex == 0 && fieldSize == instruction.MemoryAccessSize
            && instruction.NativeMemoryAccess is { ByteCount: 1 or 2 or 4 or 8, Floating: false, Signed: false, Ordered: false } native
            && native.ByteCount == fieldSize && native.RegisterWidth == Math.Max(32, native.ByteCount * 8)
            && fieldType.FullName is "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"
            && other is LocalVariable { Type.FullName: "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" }) return false;
        if (other is not LocalVariable { Type: { IsValueType: true } otherType })
            return false;

        return fieldSize == null || TypeSizes.UnboxedSize(otherType, pointerSize) > fieldSize;
    }

    internal static bool NativeWordFieldRead(Instruction instruction, TypeAnalysisContext fieldType)
        => instruction is { OpCode: OpCode.Move, MemoryAccessSize: 4, NativeMemoryLane: null,
            NativeMemoryAccess: { ByteCount: 4, RegisterWidth: 32, Floating: false, Signed: false, Ordered: false },
            Operands: [LocalVariable { Type: null } or LocalVariable { Type.FullName: "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" }, _] }
            && fieldType.FullName is "System.Int32" or "System.UInt32";

    private static IOperand? ElementIndex(MemoryOperand memory, SzArrayTypeAnalysisContext arrayType, int pointerSize)
    {
        // a struct element read whole (a Vector2 in a d register) is an element access like any other
        var elementSize = ElementSize(arrayType.ElementType, pointerSize);
        if (elementSize == 0)
            elementSize = MetadataElementSize(arrayType.ElementType, pointerSize);
        var offset = memory.Addend - ElementsOffset(pointerSize);

        if (offset < 0 || elementSize == 0 || offset % elementSize != 0)
            return null;

        if (memory.Index == null)
            return memory.Scale == 0 ? new Immediate(offset / elementSize) : null;

        return memory.Scale == elementSize && offset == 0 ? memory.Index : null;
    }

    // [array + idx*size + addend] with the header offset absorbed into the index: element = idx + (addend - 0x20)/size
    private static (LocalVariable Index, long Delta)? OffsetElementIndex(MemoryOperand memory, SzArrayTypeAnalysisContext arrayType, int pointerSize)
    {
        var elementSize = ElementSize(arrayType.ElementType, pointerSize);
        if (elementSize == 0 || memory.Index is not LocalVariable indexLocal || memory.Scale != elementSize)
            return null;

        var difference = memory.Addend - ElementsOffset(pointerSize);
        if (difference % elementSize != 0 || difference == 0)
            return null;

        return (indexLocal, difference / elementSize);
    }

    // [array + index*size] where the compiler folded the elements offset into the index register (i + 4 for
    // 8-byte elements): the element index is the register minus that constant
    private static IOperand? AffineElementIndex(MemoryOperand memory, SzArrayTypeAnalysisContext arrayType, int pointerSize, Dictionary<LocalVariable, Instruction?> definitions)
    {
        var elementSize = ElementSize(arrayType.ElementType, pointerSize);
        if (elementSize == 0 || memory.Index is not LocalVariable indexLocal)
            return null;

        // the operand's scale applies the element size, or the index was shifted/multiplied by it already
        var scale = Math.Max(memory.Scale, 1);
        if (elementSize % scale != 0)
            return null;
        var remaining = elementSize / scale;

        if (Evaluate(indexLocal, definitions, 0) is not { Root: { } root, Multiplier: var multiplier, Offset: var offset } || multiplier != remaining)
            return null;

        // offset is in index units times the multiplier: the bytes it adds must complete the elements offset
        return memory.Addend + offset * scale == ElementsOffset(pointerSize) ? root : null;
    }

    internal static long ElementSize(TypeAnalysisContext elementType, int pointerSize)
    {
        if (!elementType.IsValueType)
            return pointerSize;

        return elementType.FullName switch
        {
            "System.Boolean" or "System.Byte" or "System.SByte" => 1,
            "System.Int16" or "System.UInt16" or "System.Char" => 2,
            "System.Int32" or "System.UInt32" or "System.Single" => 4,
            "System.Int64" or "System.UInt64" or "System.Double" => 8,
            "System.IntPtr" or "System.UIntPtr" => pointerSize,
            _ => 0 // struct arrays are handled by the element-address path, which sizes them from metadata
        };
    }

    // Recovers &array[i] over struct arrays. Native loads can use the identical address expression;
    // their transfer evidence must take precedence over the historical use-based LEA heuristic.
    private static void RecoverStructElementAddresses(MethodAnalysisContext method)
    {
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var cfg = method.ControlFlowGraph!;

        var definitions = SingleDefinitions(cfg);
        var uses = CollectUses(cfg);

        foreach (var instruction in cfg.Instructions)
        {
            if (instruction.IsCall)
            {
                for (var i = 1; i < instruction.Operands.Count; i++)
                {
                    if (MatchElementAddress(instruction.Operands[i], pointerSize, definitions) is { } inlined)
                        instruction.SetOperand(i, inlined);
                }

                continue;
            }

            if (instruction is not { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                NativeMemoryLane: null, Operands: [LocalVariable destination, MemoryOperand] })
                continue;

            if (definitions.TryGetValue(destination, out var single) && single == null)
                continue;

            if (!uses.TryGetValue(destination, out var destinationUses) || destinationUses.Count == 0
                || !destinationUses.All(u => u.Instruction.IsCall || IsMemoryBase(u.Instruction.Operands[u.OperandIndex], destination)))
                continue;

            if (MatchElementAddress(instruction.Operands[1], pointerSize, definitions) is { } address)
                instruction.SetOperand(1, address);
        }
    }

    private static AddressOf? MatchElementAddress(IOperand operand, int pointerSize, Dictionary<LocalVariable, Instruction?> definitions)
    {
        if (operand is not MemoryOperand memory
            || memory.Base is not LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array)
            return null;

        var elementType = arrayType.ElementType;
        if (!elementType.IsValueType || ElementSize(elementType, pointerSize) != 0)
            return null;

        var elementSize = MetadataElementSize(elementType, pointerSize);
        if (elementSize <= 0)
            return null;

        return StructElementIndex(memory, array, elementSize, pointerSize, definitions) is { } index
            ? new AddressOf(new ArrayAccess(array, index))
            : null;
    }

    private static bool IsMemoryBase(IOperand operand, LocalVariable local)
        => operand is MemoryOperand { Base: LocalVariable baseLocal } && ReferenceEquals(baseLocal, local);

    internal static long MetadataElementSize(TypeAnalysisContext elementType, int pointerSize)
        => TypeSizes.UnboxedSize(elementType, pointerSize);

    private static IOperand? StructElementIndex(MemoryOperand memory, LocalVariable array, long elementSize, int pointerSize,
        Dictionary<LocalVariable, Instruction?> definitions)
    {
        var indexAffine = memory.Index is LocalVariable indexLocal
            ? ScaleBy(Evaluate(indexLocal, definitions, 0), Math.Max(memory.Scale, 1))
            : new Affine(null, 0, 0);

        if (Sum(indexAffine, new Affine(null, 0, memory.Addend)) is not { } address)
            return null;

        if (ReferenceEquals(address.Root, array))
            return null;

        var offset = address.Offset - ElementsOffset(pointerSize);

        if (address.Root != null)
            return address.Multiplier == elementSize && offset == 0 ? address.Root : null;

        return offset >= 0 && offset % elementSize == 0 ? new Immediate(offset / elementSize) : null;
    }

    // value = Multiplier * Root + Offset (a null Root means it's just a constant)
    private readonly record struct Affine(LocalVariable? Root, long Multiplier, long Offset);

    private static Affine? Evaluate(IOperand operand, Dictionary<LocalVariable, Instruction?> definitions, int depth)
    {
        if (depth > 8)
            return null;

        switch (operand)
        {
            case Immediate { Value: var value }:
                return new Affine(null, 0, value);

            case LocalVariable local:
            {
                if (!definitions.TryGetValue(local, out var definition) || definition == null)
                    return new Affine(local, 1, 0);

                return definition switch
                {
                    { OpCode: OpCode.Move, Operands: [_, MemoryOperand lea] } => EvaluateLea(lea, definitions, depth + 1),
                    { OpCode: OpCode.Move, Operands: [_, var source] } => Evaluate(source, definitions, depth + 1),
                    // Sign extension preserves a signed narrow index exactly. Keep that index as an atom:
                    // expanding its defining arithmetic could lose the word truncation before extension.
                    { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext { FullName: "System.Int64" }, LocalVariable { Type.FullName: "System.SByte" or "System.Int16" or "System.Int32" } narrow] }
                        => new Affine(narrow, 1, 0),
                    { OpCode: OpCode.Add, Operands: [_, var left, var right] } => Sum(Evaluate(left, definitions, depth + 1), Evaluate(right, definitions, depth + 1)),
                    { OpCode: OpCode.ShiftLeft, Operands: [_, var left, Immediate { Value: >= 0 and < 32 } shift] } => ScaleBy(Evaluate(left, definitions, depth + 1), 1L << (int)shift.Value),
                    { OpCode: OpCode.Multiply, Operands: [_, var left, Immediate factor] } => ScaleBy(Evaluate(left, definitions, depth + 1), factor.Value),
                    _ => new Affine(local, 1, 0)
                };
            }

            default:
                return null;
        }
    }

    private static Affine? EvaluateLea(MemoryOperand lea, Dictionary<LocalVariable, Instruction?> definitions, int depth)
    {
        var result = (Affine?)new Affine(null, 0, lea.Addend);

        if (lea.Base != null)
            result = Sum(result, Evaluate(lea.Base, definitions, depth));

        if (lea.Index != null)
            result = Sum(result, ScaleBy(Evaluate(lea.Index, definitions, depth), Math.Max(lea.Scale, 1)));

        return result;
    }

    private static Affine? Sum(Affine? left, Affine? right)
    {
        if (left is not { } l || right is not { } r)
            return null;

        if (l.Root != null && r.Root != null && !ReferenceEquals(l.Root, r.Root))
            return null;

        return new Affine(l.Root ?? r.Root, l.Multiplier + r.Multiplier, l.Offset + r.Offset);
    }

    private static Affine? ScaleBy(Affine? value, long factor)
        => value is { } affine ? new Affine(affine.Root, affine.Multiplier * factor, affine.Offset * factor) : null;

    // null means the local has more than one definition
    // the nearest definition of <paramref name="base"/> above <paramref name="access"/> in its block, when it is
    // array + index (the index possibly pre-shifted) and neither operand is redefined before the access
    private static (LocalVariable Array, IOperand Index, int Scale)? NearestHoistedDefinition(Block home, Instruction access, LocalVariable @base, Dictionary<LocalVariable, (LocalVariable Value, int Amount)> shifts)
    {
        var at = home.Instructions.IndexOf(access);
        for (var back = at - 1; back >= 0; back--)
        {
            var candidate = home.Instructions[back];
            if (!ReferenceEquals(candidate.Destination, @base))
                continue;

            // the index is a local (possibly pre-shifted) or an integer field read forwarded into the sum
            if (candidate is not { OpCode: OpCode.Add, Operands: [_, LocalVariable { Type: SzArrayTypeAnalysisContext } array, var indexOperand] }
                || indexOperand is not (LocalVariable or FieldReference { Field.FieldType.FullName: "System.Int32" or "System.UInt32" or "System.Int64" or "System.IntPtr" }))
                return null;

            for (var between = back + 1; between < at; between++)
            {
                var written = home.Instructions[between].Destination;
                if (written is LocalVariable redefined && (ReferenceEquals(redefined, array) || ReferenceEquals(redefined, indexOperand) || (indexOperand is FieldReference { Local: { } owner } && ReferenceEquals(redefined, owner))))
                    return null;
                if (written is FieldReference storedField && indexOperand is FieldReference indexField && ReferenceEquals(storedField.Field, indexField.Field))
                    return null;
            }

            return !HasStructElements(array) && indexOperand is LocalVariable index && shifts.TryGetValue(index, out var shift) ? (array, shift.Value, 1 << shift.Amount) : (array, indexOperand, 1);
        }

        return null;
    }

    private static Dictionary<LocalVariable, Instruction?> SingleDefinitions(ISILControlFlowGraph cfg)
    {
        var definitions = new Dictionary<LocalVariable, Instruction?>();

        foreach (var instruction in cfg.Instructions)
            if (instruction.Destination is LocalVariable destination)
                definitions[destination] = definitions.ContainsKey(destination) ? null : instruction;

        return definitions;
    }

    private static Dictionary<LocalVariable, List<(Instruction Instruction, int OperandIndex)>> CollectUses(ISILControlFlowGraph cfg)
    {
        var uses = new Dictionary<LocalVariable, List<(Instruction, int)>>();

        foreach (var instruction in cfg.Instructions)
        {
            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                var operand = instruction.Operands[i];

                if (ReferenceEquals(operand, instruction.Destination))
                    continue;

                foreach (var local in OperandLocals(operand))
                {
                    if (!uses.TryGetValue(local, out var sites))
                        uses[local] = sites = [];
                    sites.Add((instruction, i));
                }
            }
        }

        return uses;
    }

    private static IEnumerable<LocalVariable> OperandLocals(IOperand operand)
    {
        switch (operand)
        {
            case LocalVariable direct:
                yield return direct;
                break;
            case MemoryOperand memory:
                if (memory.Base is LocalVariable baseLocal)
                    yield return baseLocal;
                if (memory.Index is LocalVariable indexLocal)
                    yield return indexLocal;
                break;
            case AddressOf { Target: LocalVariable addressed }:
                yield return addressed;
                break;
        }
    }
}
