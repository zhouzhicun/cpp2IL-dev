using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>A proved managed address copied from a register or frame cell remains an address.</summary>
internal static class ExplicitAddressCopyRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var instructions = method.ControlFlowGraph!.Instructions.ToArray();
        var candidates = instructions.Where(i => i is { OpCode: OpCode.Move, AggregateStoreSize: 0,
            NativeSimdOperation: null, NativeMemoryLane: null,
            Operands: [LocalVariable { Type: { } current } destination, LocalVariable { Type: ByRefTypeAnalysisContext reference }] }
            && ReferenceTypeConstraints.Same(current, reference.ElementType)
            && !method.ParameterLocals.Contains(destination) && FrameSlots.OffsetOf(destination) == null
            && (i.MemoryAccessSize == 0 && i.NativeMemoryAccess == null && i.IntegerMoveWidth == 64
                || i.MemoryAccessSize == 8 && FrameSlots.OffsetOf((LocalVariable)i.Operands[1]) != null
                    && i.NativeMemoryAccess is { ByteCount: 8, RegisterWidth: 64, Floating: false, Signed: false, Ordered: false })).ToArray();
        if (candidates.Length == 0 || method.AppContext.Binary.PointerSizeBytes != 8) return false;
        var context = new MatchContext(method);
        var changed = false;
        foreach (var copy in candidates)
        {
            var target = (LocalVariable)copy.Operands[0];
            var source = (LocalVariable)copy.Operands[1];
            if (context.MultiplyDefined.Contains(target) || context.MultiplyDefined.Contains(source)
                || (context.Definition(source) is { } origin ? !context.Dominates(origin, copy)
                    : !method.ParameterLocals.Contains(source))) continue;
            if (context.Readers.GetValueOrDefault(target, []).Any(use => use.OpCode == OpCode.Phi
                || !context.Dominates(copy, use)
                || use.Operands.Any(o => o is AddressOf { Target: LocalVariable l } && ReferenceEquals(l, target)))) continue;
            // The prototype supplied the referent, but the source definition proves
            // this operation transports its address. There is no native dereference.
            target.Type = source.Type;
            changed = true;
        }
        return changed;
    }
}
