using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Some loops keep an element byte offset (header + i * stride) separately from the array.
// Prove its relationship to the checked index recurrence before removing SSA; no division or
// arithmetic guessing is needed in the output, and a reloaded array remains its own snapshot.
internal static class ArrayByteOffsetInductionRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8) return false;
        var cfg = method.ControlFlowGraph!; var changed = false;
        MatchContext? cachedContext = null;
        DominatorInfo? dom = null;
        foreach (var phi in cfg.Instructions.Where(i => i.OpCode == OpCode.Phi).ToArray())
        {
            if (phi.Operands is not [LocalVariable offset, _, _]) continue;
            var context = cachedContext ??= new MatchContext(method, dom);
            if (!ArrayElementAddressRecovery.Stable(offset, context)) continue;
            var header = context.HomeBlock[phi];
            if (header.Predecessors.Count != 2) continue;
            dom ??= context.BlockDominators;
            for (var incoming = 1; incoming <= 2; incoming++)
            {
                var entry = header.Predecessors[incoming - 1]; var latch = header.Predecessors[2 - incoming];
                if (dom.Dominates(header, entry) || !dom.Dominates(header, latch)
                    || ArrayInductionAddressRecovery.Constant(phi.Operands[incoming], entry, context, dom, []) is not (>= 0 and var initial)
                    || phi.Operands[3 - incoming] is not LocalVariable next
                    || ArrayInductionAddressRecovery.Step(next, offset, context, 64) is not { } byteStep
                    || !dom.Dominates(context.HomeBlock[byteStep.Instruction], latch) || !context.Dominates(phi, byteStep.Instruction)) continue;
                foreach (var indexPhi in header.Instructions.Where(i => i.OpCode == OpCode.Phi && !ReferenceEquals(i, phi)))
                {
                    if (indexPhi.Operands is not [LocalVariable counter, _, _] || !ArrayElementAddressRecovery.Stable(counter, context)
                        || ArrayInductionAddressRecovery.Constant(indexPhi.Operands[incoming], entry, context, dom, []) is not { } start
                        || indexPhi.Operands[3 - incoming] is not LocalVariable indexNext
                        || (ArrayInductionAddressRecovery.Step(indexNext, counter, context, 64)
                            ?? ArrayInductionAddressRecovery.Step(indexNext, counter, context, 32)) is not { Step: -1 or 1 } step
                        || !dom.Dominates(context.HomeBlock[step.Instruction], latch) || !context.Dominates(indexPhi, step.Instruction)) continue;
                    var recovered = false;
                    foreach (var (index, bias, producer) in IndexCandidates(counter, indexPhi, context))
                    {
                        long elementStart;
                        try { elementStart = checked(start + bias); }
                        catch (System.OverflowException) { continue; }
                        // The raw counter may start negative (e.g. -4 with an
                        // independently checked counter+4). Bounds apply to the
                        // element index, not to the compiler's biased recurrence.
                        if (elementStart is < 0 or > int.MaxValue) continue;
                        // The byte recurrence remains intact, including its loop-condition users.
                        // Only proven memory operands are replaced by a checked element index.
                        var accesses = ArrayByteOffsetAccessDetector.Detect(context, phi, byteStep.Instruction,
                            initial, byteStep.Step, index, producer, elementStart, step.Step);
                        if (accesses == null) continue;
                        // Relate W and X recurrences only when the W increment
                        // cannot wrap: the unchanged counter itself is checked
                        // below an Int32 array length before every +1 back edge.
                        // A bound after the update, or merely on another path,
                        // cannot establish the same affine address recurrence.
                        if (step.Instruction.IntegerArithmeticWidth == 32
                            && (step.Step != 1 || bias != 0 || !ReferenceEquals(index, counter)
                                || !accesses.Accesses.Select(a => (LocalVariable)a.Memory.Base!)
                                    .Concat(accesses.References.Select(r => r.Array)).Distinct()
                                    .Any(array => ArrayElementAddressRecovery.CheckedElementStore(step.Instruction, array, counter, context)))) continue;
                        // Width is proved by both native recurrences. A W-register constant initializer
                        // may previously have narrowed their inferred type; it does not narrow ADD Xn.
                        index.Type = counter.Type = indexNext.Type = method.AppContext.SystemTypes.SystemInt64Type;
                        foreach (var (instruction, operand, memory) in accesses.Accesses) instruction.SetOperand(operand, memory);
                        foreach (var reference in accesses.References)
                        {
                            var instruction = reference.Instruction;
                            instruction.OpCode = OpCode.Move;
                            instruction.SetOperands(instruction.Operands[0], new AddressOf(new ArrayAccess(reference.Array, index)));
                            foreach (var alias in reference.Aliases) alias.Type = new ByRefTypeAnalysisContext(reference.Element);
                        }
                        // Operand rewrites invalidate readers/storage, but never change CFG edges.
                        cachedContext = null;
                        changed = recovered = true; break;
                    }
                    if (recovered) break;
                }
            }
        }
        return changed;
    }

    private static IEnumerable<(LocalVariable Index, long Bias, Instruction Producer)> IndexCandidates(
        LocalVariable counter, Instruction phi, MatchContext context)
    {
        yield return (counter, 0, phi);
        foreach (var reader in context.DistinctReaders(counter))
        {
            if (reader is not { IntegerArithmeticWidth: 64, Operands: [LocalVariable index, var left, Immediate amount] }
                || !ReferenceEquals(left, counter) || !ArrayElementAddressRecovery.Stable(index, context)
                || !context.Dominates(phi, reader)) continue;
            if (reader.OpCode == OpCode.Add) yield return (index, amount.Value, reader);
            else if (reader.OpCode == OpCode.Subtract && amount.Value != long.MinValue)
                yield return (index, -amount.Value, reader);
        }
    }
}
