using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Prove the fully-shared ABI's value-pointer/reference-slot selection as one managed parameter address.</summary>
internal static class FullySharedParameterAddressRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        if (method.Parameters.Count == 0 || method.AppContext.Binary.PointerSizeBytes != 8 || !method.AppContext.Binary.IsLittleEndian
            || RuntimeLayoutContract.Get(method.AppContext) is not { } layout
            || !layout.Offsets.TryGetValue("Il2CppClass.byval_arg", out var byval)
            || layout.FindBitField("Il2CppType.valuetype") is not { FirstBit: 7, LastBit: 7, Offset: >= 3 } bit
            || !layout.Offsets.TryGetValue("Il2CppClass.size", out var classSize)
            || !layout.Offsets.TryGetValue("Il2CppType.size", out var typeSize)
            || byval < 0 || bit.Offset >= typeSize || (long)byval + bit.Offset + 1 > classSize
            || Arm64FullySharedBody.Find(method) is not { } shared
            || !cfg.Instructions.Any(i => i is { OpCode: OpCode.Phi, Operands.Count: 3 })) return false;
        MatchContext? context = null; var changed = false; var folded = false;
        foreach (var phi in cfg.Instructions.Where(i => i is { OpCode: OpCode.Phi, Operands.Count: 3 }).ToArray())
        {
            context ??= new MatchContext(method);
            var join = context.HomeBlock[phi];
            if (join.Predecessors.Count != 2 || phi.Operands[0] is not LocalVariable output) continue;
            var left = join.Predecessors[0]; var right = join.Predecessors[1];
            if (left == right || left.Predecessors.Count != 1 || right.Predecessors.Count != 1
                || left.Predecessors[0] != right.Predecessors[0]
                || left.Successors.Count != 1 || left.Successors[0] != join
                || right.Successors.Count != 1 || right.Successors[0] != join) continue;
            var branch = left.Predecessors[0];
            if (branch.Successors.Count != 2 || !branch.Successors.Contains(left) || !branch.Successors.Contains(right)
                || branch.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Block target, var condition] } jump
                || target != left && target != right
                || Predicate(condition, jump, context, byval + bit.Offset - 3) is not { } predicate) continue;
            var valueEdge = predicate.TakenIsValue ? target : target == left ? right : left;
            var referenceEdge = valueEdge == left ? right : left;
            var valueIndex = valueEdge == left ? 1 : 2;
            if (valueEdge.Instructions.LastOrDefault() is not { } valueEnd || referenceEdge.Instructions.LastOrDefault() is not { } referenceEnd
                || Follow(phi.Operands[valueIndex], valueEnd, context) is not LocalVariable parameter
                || !method.ParameterLocals.Contains(parameter) || context.Definitions.ContainsKey(parameter)
                || context.MultiplyDefined.Contains(parameter) || parameter.ParameterIndex is not (>= 0 and var p)
                || p >= method.Parameters.Count || p >= shared.Parameters.Count
                || !Arm64FullySharedBody.VariableSize(shared.Parameters[p].ParameterType)
                || !ReferenceTypeConstraints.Same(method.Parameters[p].ParameterType, predicate.Type)
                || !ReferenceTypeConstraints.Same(parameter.Type, predicate.Type)
                || Follow(phi.Operands[3 - valueIndex], referenceEnd, context) is not AddressOf { Target: LocalVariable slot }
                || FrameSlots.OffsetOf(slot) is not { } offset
                || context.FrameMemory.ReachingStoreAtExit(offset, 8, referenceEdge) is not
                    { OpCode: OpCode.Move, MemoryAccessSize: 8, NativeMemoryAccess: { ByteCount: 8, RegisterWidth: 64, Floating: false, Ordered: false },
                        NativeMemoryLane: null, Operands: [LocalVariable written, var saved] } store
                || FrameSlots.OffsetOf(written) != offset || !ReferenceEquals(Follow(saved, store, context), parameter)) continue;
            // The branch is removable only when the entire diamond merely constructs this
            // address. Other live phis, stores, calls or arm values keep their original control flow.
            var pureSelection = join.Instructions.Count(i => i.OpCode == OpCode.Phi) == 1
                && PrivateMoves(left, right, phi, context) && PrivateMoves(right, left, phi, context);
            phi.OpCode = OpCode.Move;
            phi.SetOperands(output, new AddressOf(parameter));
            output.Type = new ByRefTypeAnalysisContext(predicate.Type);
            if (pureSelection) { jump.SetOperand(1, new Immediate(0)); folded = true; }
            phi.EvidenceArchive?.RecordRecognition("FullySharedParameterAddress", [store, jump, .. left.Instructions, .. right.Instructions, phi], phi, cfg);
            changed = true; context = null;
        }
        if (folded) ConstantBranchFolder.RunSsa(method);
        return changed;
    }

    private static bool PrivateMoves(Block block, Block other, Instruction phi, MatchContext context)
        => block.Instructions.All(i => i.OpCode is OpCode.Nop or OpCode.Jump
            || RuntimeInvokerRecovery.PlainPointerMove(i) && i.Operands is [LocalVariable local, LocalVariable or Immediate or AddressOf { Target: LocalVariable }]
                && FrameSlots.OffsetOf(local) == null && !context.MultiplyDefined.Contains(local)
                && context.DistinctReaders(local).All(use => ReferenceEquals(use, phi)
                    || context.HomeBlock[use] == block || context.HomeBlock[use] == other));

    private sealed record TypePredicate(TypeAnalysisContext Type, bool TakenIsValue);

    private static TypePredicate? Predicate(IOperand value, Instruction at, MatchContext context, long flagOffset)
    {
        value = Follow(value, at, context);
        var inverse = false;
        for (var depth = 0; depth < 4; depth++)
        {
            if (value is not LocalVariable local || context.MultiplyDefined.Contains(local)
                || !context.Definitions.TryGetValue(local, out var test) || !context.Dominates(test, at)) return null;
            if (test is { OpCode: OpCode.Not, Operands: [_, var negated] })
            { inverse = !inverse; at = test; value = Follow(negated, test, context); continue; }
            if (test is not { OpCode: OpCode.CheckLess or OpCode.CheckGreaterOrEqual, IntegerComparisonWidth: 32,
                    Operands: [_, var flags, Immediate { Value: 0 }] }) return null;
            flags = Follow(flags, test, context);
            if (flags is not LocalVariable flag || context.MultiplyDefined.Contains(flag)
                || !context.Definitions.TryGetValue(flag, out var load) || !context.Dominates(load, test)
                || load is not { OpCode: OpCode.Move, MemoryAccessSize: 4,
                    NativeMemoryAccess: { ByteCount: 4, RegisterWidth: 32, Signed: false, Floating: false, Ordered: false },
                    NativeMemoryLane: null, FloatingMoveWidth: 0, SimdMoveWidth: 0, IntegerToFloatBitMoveWidth: 0,
                    Operands: [_, MemoryOperand { Index: null, Scale: 0, Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext klass } } memory] }
                || memory.Addend != flagOffset) return null;
            return new(klass.RepresentedType, (test.OpCode == OpCode.CheckLess) != inverse);
        }
        return null;
    }

    // Phi inputs are read at the predecessor exit. A final Move on that edge may be its own use anchor.
    private static IOperand Follow(IOperand value, Instruction at, MatchContext context)
    {
        var seen = new HashSet<LocalVariable>();
        while (value is LocalVariable local && seen.Add(local) && !context.MultiplyDefined.Contains(local)
            && context.Definitions.TryGetValue(local, out var definition)
            && (ReferenceEquals(definition, at) || context.Dominates(definition, at))
            && RuntimeInvokerRecovery.PlainPointerMove(definition))
        { value = definition.Operands[1]; at = definition; }
        return value;
    }
}
