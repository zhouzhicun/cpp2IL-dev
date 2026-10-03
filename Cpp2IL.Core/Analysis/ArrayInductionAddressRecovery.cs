using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Relate a bounded index recurrence to an array interior-pointer recurrence before removing SSA.</summary>
internal static class ArrayInductionAddressRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!; var width = method.AppContext.Binary.PointerSizeBytes * 8;
        if (width != 64) return false;
        var changed = CheckedArrayAccessRecovery.Run(method);
        changed |= ArrayByteOffsetInductionRecovery.Run(method);
        changed |= ArrayAlignedOffsetRecovery.Run(method);
        MatchContext? cachedContext = null;
        DominatorInfo? dominators = null;
        foreach (var phi in cfg.Instructions.Where(i => i.OpCode == OpCode.Phi).ToArray())
        {
            if (phi.Operands is not [LocalVariable pointer, _, _]) continue;
            var context = cachedContext ??= new MatchContext(method, dominators);
            if (!ArrayElementAddressRecovery.Stable(pointer, context)) continue;
            var header = context.HomeBlock[phi];
            if (header.Predecessors.Count != 2) continue;
            dominators ??= context.BlockDominators;
            for (var incoming = 1; incoming <= 2; incoming++)
            {
                var entry = header.Predecessors[incoming - 1]; var latch = header.Predecessors[2 - incoming];
                if (dominators.Dominates(header, entry) || !dominators.Dominates(header, latch)
                    || phi.Operands[3 - incoming] is not LocalVariable next
                    || Step(next, pointer, context, width) is not { } pointerStep
                    || !dominators.Dominates(context.HomeBlock[pointerStep.Instruction], latch)
                    || !context.Dominates(phi, pointerStep.Instruction)
                    || context.DistinctReaders(next).Any(i => !ReferenceEquals(i, phi))
                    || InitialAddress(phi.Operands[incoming], entry, header, context, dominators, width, 0) is not { } initial
                    || initial.Array.Type is not SzArrayTypeAnalysisContext { ElementType.IsValueType: true } arrayType
                    || TypeSizes.UnboxedSize(arrayType.ElementType, width / 8) is not (> 0 and <= 4096 and var size)
                    || arrayType.ElementType.HasAnyGenericParameters()) continue;
                foreach (var indexPhi in header.Instructions.Where(i => i.OpCode == OpCode.Phi && !ReferenceEquals(i, phi)))
                {
                    if (indexPhi.Operands is not [LocalVariable index, _, _]
                        || index.Type?.FullName is not (null or "System.Int64" or "System.UInt64")
                        || !ArrayElementAddressRecovery.Stable(index, context)
                        || Constant(indexPhi.Operands[incoming], entry, context, dominators, []) is not (>= 0 and <= int.MaxValue and var start)
                        || indexPhi.Operands[3 - incoming] is not LocalVariable indexNext
                        || Step(indexNext, index, context, width) is not { Step: -1 or 1 } counterStep
                        || pointerStep.Step != counterStep.Step * size
                        || !dominators.Dominates(context.HomeBlock[counterStep.Instruction], latch)
                        || !context.Dominates(indexPhi, counterStep.Instruction)
                        || !ArrayElementAddressRecovery.CheckedElementStore(counterStep.Instruction, initial.Array, index, context)) continue;
                    // The same incoming edges establish the affine equality. Every feedback increment is
                    // dominated by 0 <= index < array.Length, so +/-1 cannot overflow Int64 on a taken iteration.
                    var bias = initial.Offset - 4L * (width / 8) - start * size;
                    if (bias < 0 || bias >= size) continue;
                    var accesses = new List<(Instruction Instruction, int Operand, MemoryOperand Memory)>(); var valid = true;
                    foreach (var reader in context.DistinctReaders(pointer))
                    {
                        if (ReferenceEquals(reader, pointerStep.Instruction)) continue;
                        for (var operand = 0; operand < reader.Operands.Count; operand++)
                        {
                            if (reader.Operands[operand] is MemoryOperand { Base: LocalVariable basis, Index: null, Scale: 0 } memory
                                && ReferenceEquals(basis, pointer))
                            {
                                if (reader.OpCode != OpCode.Move || reader.MemoryAccessSize is not (> 0 and <= 16)
                                    || reader.NativeMemoryAccess is { Ordered: true }
                                    || reader.NativeMemoryAccess is { } access && access.ByteCount != reader.MemoryAccessSize
                                    || memory.Addend < -bias || memory.Addend > size - bias - reader.MemoryAccessSize
                                    || !context.Dominates(phi, reader) || !context.Dominates(indexPhi, reader)
                                    || !ArrayElementAddressRecovery.CheckedElementStore(reader, initial.Array, index, context)) valid = false;
                                accesses.Add((reader, operand, memory));
                            }
                            else if (MatchContext.ReadLocals(new(-1, OpCode.Return, reader.Operands[operand])).Contains(pointer)) valid = false;
                        }
                    }
                    if (!valid || accesses.Count == 0) continue;
                    // Keep the original index SSA value even if its increment precedes a store in the same block.
                    index.Type ??= method.AppContext.SystemTypes.SystemInt64Type;
                    indexNext.Type = index.Type;
                    foreach (var (instruction, operand, memory) in accesses)
                        instruction.SetOperand(operand, new MemoryOperand(initial.Array, index,
                            4L * (width / 8) + bias + memory.Addend, (int)size));
                    cachedContext = null;
                    changed = true;
                    break;
                }
            }
        }
        return changed;
    }

    internal static (Instruction Instruction, long Step)? Step(LocalVariable next, LocalVariable basis, MatchContext context, int width)
    {
        if (!ArrayElementAddressRecovery.Stable(next, context) || !context.Definitions.TryGetValue(next, out var definition)
            || definition.IntegerArithmeticWidth != width || definition.Operands.Count != 3) return null;
        if (definition.OpCode == OpCode.Add)
        {
            if (ReferenceEquals(definition.Operands[1], basis) && definition.Operands[2] is Immediate amount) return (definition, amount.Value);
            if (ReferenceEquals(definition.Operands[2], basis) && definition.Operands[1] is Immediate reversed) return (definition, reversed.Value);
        }
        if (definition.OpCode == OpCode.Subtract && ReferenceEquals(definition.Operands[1], basis)
            && definition.Operands[2] is Immediate { Value: > long.MinValue } subtracted) return (definition, -subtracted.Value);
        return null;
    }

    internal static long? Constant(IOperand value, Block entry, MatchContext context, DominatorInfo dominators, HashSet<LocalVariable> seen)
    {
        if (value is Immediate immediate) return immediate.Value;
        if (value is LocalVariable local && seen.Add(local) && ArrayElementAddressRecovery.Stable(local, context)
            && context.Definitions.TryGetValue(local, out var definition) && definition is { OpCode: OpCode.Move, Operands: [_, var source] }
            && dominators.Dominates(context.HomeBlock[definition], entry))
            return Constant(source, entry, context, dominators, seen);
        return null;
    }

    private static (LocalVariable Array, long Offset)? InitialAddress(IOperand value, Block entry, Block header,
        MatchContext context, DominatorInfo dominators, int width, int depth)
    {
        if (depth > 12 || value is not LocalVariable local || !ArrayElementAddressRecovery.Stable(local, context)) return null;
        if (context.Definitions.TryGetValue(local, out var definition)
            && (!dominators.Dominates(context.HomeBlock[definition], entry) || dominators.Dominates(header, context.HomeBlock[definition]))) return null;
        if (local.Type is SzArrayTypeAnalysisContext) return (local, 0);
        if (definition is { OpCode: OpCode.Move, Operands: [_, var copied] })
            return InitialAddress(copied, entry, header, context, dominators, width, depth + 1);
        if (definition is not { OpCode: OpCode.Add or OpCode.Subtract, Operands: [_, var left, var right] }
            || definition.IntegerArithmeticWidth != width) return null;
        if (left is Immediate && definition.OpCode == OpCode.Add) (left, right) = (right, left);
        if (right is not Immediate constant || InitialAddress(left, entry, header, context, dominators, width, depth + 1) is not { } address) return null;
        try { return (address.Array, definition.OpCode == OpCode.Add ? checked(address.Offset + constant.Value) : checked(address.Offset - constant.Value)); }
        catch (OverflowException) { return null; }
    }
}
