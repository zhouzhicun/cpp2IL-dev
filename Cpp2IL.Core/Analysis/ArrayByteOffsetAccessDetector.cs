using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Read-only probe. The caller proves the two loop recurrences share incoming edges;
// this probe proves their uses address checked elements of the exact array snapshot.
internal static class ArrayByteOffsetAccessDetector
{
    internal sealed record Access(Instruction Instruction, int Operand, MemoryOperand Memory);
    internal sealed record ElementReference(Instruction Instruction, LocalVariable Array,
        TypeAnalysisContext Element, HashSet<LocalVariable> Aliases);
    internal sealed record Plan(List<Access> Accesses, List<ElementReference> References);

    internal static Plan? Detect(MatchContext context, Instruction offsetPhi,
        Instruction byteStep, long initial, long stride, LocalVariable index,
        Instruction indexProducer, long elementStart, long indexStep)
    {
        var offset = (LocalVariable)offsetPhi.Operands[0];
        var plan = new List<Access>();
        var references = new List<ElementReference>();
        foreach (var reader in context.DistinctReaders(offset))
        {
            if (ReferenceEquals(reader, byteStep)) continue;
            if (reader is { OpCode: OpCode.Add, IntegerArithmeticWidth: 64,
                    Operands: [LocalVariable pointer, LocalVariable { Type: SzArrayTypeAnalysisContext } array, var displacement] }
                && ReferenceEquals(displacement, offset))
            {
                if (!ArrayElementAddressRecovery.Stable(pointer, context)
                    || !context.Dominates(offsetPhi, reader) || !context.Dominates(indexProducer, reader)) return null;
                if (!ScanPointer(pointer, array, reader, 0, [])) return null;
            }
            else
            {
                if (reader.OpCode != OpCode.Move) return null;
                for (var n = 0; n < reader.Operands.Count; n++)
                {
                    var operand = reader.Operands[n];
                    if (operand is MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext } basis,
                            Index: LocalVariable rawIndex, Scale: 0 or 1 } && ReferenceEquals(rawIndex, offset))
                    {
                        if (!ScanOperand(reader, n, basis, offsetPhi, 0)) return null;
                    }
                    else if (Reads(operand, offset)) return null;
                }
            }
        }
        return plan.Count + references.Count == 0 ? null : new(plan, references);

        bool ScanPointer(LocalVariable pointer, LocalVariable array, Instruction producer, long displacement,
            HashSet<LocalVariable> seen)
        {
            if (!seen.Add(pointer) || seen.Count > 16 || !ArrayElementAddressRecovery.Stable(pointer, context)) return false;
            var type = ((SzArrayTypeAnalysisContext)array.Type!).ElementType;
            var size = type.IsValueType ? TypeSizes.UnboxedSize(type, 8) : 8;
            if (type.HasAnyGenericParameters() || size is not (> 0 and <= 4096) || stride != indexStep * size) return false;
            long fieldOffset;
            try { fieldOffset = checked(initial - 32 - elementStart * size + displacement); }
            catch (OverflowException) { return false; }
            if (fieldOffset == 0
                && ArrayElementAddressRecovery.ReferenceUses(pointer, type, context, out var aliases)
                && context.Dominates(indexProducer, producer)
                && ArrayElementAddressRecovery.CheckedElementStore(producer, array, index, context))
            {
                references.Add(new(producer, array, type, aliases));
                return true;
            }
            foreach (var use in context.DistinctReaders(pointer))
            {
                if (use is { OpCode: OpCode.Add or OpCode.Subtract, IntegerArithmeticWidth: 64,
                        Operands: [LocalVariable next, var basis, Immediate amount] } && ReferenceEquals(basis, pointer))
                {
                    long nextDisplacement;
                    try { nextDisplacement = use.OpCode == OpCode.Add ? checked(displacement + amount.Value) : checked(displacement - amount.Value); }
                    catch (OverflowException) { return false; }
                    if (!context.Dominates(producer, use) || !ScanPointer(next, array, use, nextDisplacement, seen)) return false;
                    continue;
                }
                for (var n = 0; n < use.Operands.Count; n++)
                {
                    var operand = use.Operands[n];
                    if (operand is MemoryOperand { Base: LocalVariable memoryBase, Index: null, Scale: 0 }
                        && ReferenceEquals(memoryBase, pointer))
                    {
                        if (!ScanOperand(use, n, array, producer, displacement)) return false;
                    }
                    else if (Reads(operand, pointer)) return false;
                }
            }
            return true;
        }

        bool ScanOperand(Instruction use, int operand, LocalVariable array, Instruction producer, long displacement)
        {
            var type = ((SzArrayTypeAnalysisContext)array.Type!).ElementType;
            var size = type.IsValueType ? TypeSizes.UnboxedSize(type, 8) : 8;
            if (type.HasAnyGenericParameters() || size is not (> 0 and <= 4096) || stride != indexStep * size) return false;
            var memory = (MemoryOperand)use.Operands[operand];
            long fieldOffset;
            try { fieldOffset = checked(initial - 32 - elementStart * size + displacement + memory.Addend); }
            catch (OverflowException) { return false; }
            if (use.OpCode != OpCode.Move || use.MemoryAccessSize is not (> 0 and <= 16)
                || use.NativeMemoryAccess is { Ordered: true }
                || use.NativeMemoryAccess is { } native && native.ByteCount != use.MemoryAccessSize
                || !type.IsValueType && (fieldOffset != 0 || use.MemoryAccessSize != 8
                    || use.NativeMemoryAccess is not { ByteCount: 8, RegisterWidth: 64, Signed: false, Floating: false, Ordered: false })
                || fieldOffset < 0 || fieldOffset > size - use.MemoryAccessSize
                || !context.Dominates(producer, use) || !context.Dominates(indexProducer, use)
                || !ArrayElementAddressRecovery.CheckedElementStore(use, array, index, context)) return false;
            plan.Add(new(use, operand, new MemoryOperand(array, index, 32 + fieldOffset, (int)size)));
            return true;
        }
    }

    private static bool Reads(IOperand operand, LocalVariable local) =>
        MatchContext.ReadLocals(new(-1, OpCode.Return, operand)).Contains(local);
}
