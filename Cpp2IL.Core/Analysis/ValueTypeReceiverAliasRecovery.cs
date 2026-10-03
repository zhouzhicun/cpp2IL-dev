using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Make proved native copies of implicitly addressed value storage explicit managed references.</summary>
internal static class ValueTypeReceiverAliasRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph is not { } cfg) return false;
        var copies = cfg.Instructions.Where(i => i is
            { OpCode: OpCode.Move, AggregateStoreSize: 0, MemoryAccessSize: 0, NativeMemoryAccess: null,
              Operands: [LocalVariable destination, LocalVariable { Type.IsValueType: true } source] }
            && (destination.Type == null || Inference.ReferenceTypeConstraints.Same(destination.Type, source.Type))
            && i.IntegerMoveWidth == method.AppContext.Binary.PointerSizeBytes * 8
            && IsImplicitAddress(method, source)).ToArray();
        if (copies.Length == 0) return false;
        var instructions = cfg.Instructions.ToArray();
        var definitions = instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToArray());
        var sites = cfg.Blocks.SelectMany(b => b.Instructions.Select(i => (i, b))).ToDictionary(p => p.i, p => p.b);
        var dominance = new DominatorInfo(cfg);
        var changed = false;
        foreach (var copy in copies)
        {
            var alias = (LocalVariable)copy.Operands[0];
            var receiver = (LocalVariable)copy.Operands[1];
            if (!method.ParameterLocals.Contains(receiver) || definitions.ContainsKey(receiver)
                || definitions[alias].Length != 1) continue;
            var readers = instructions.Where(i => Patterns.MatchContext.ReadLocals(i).Contains(alias)).ToArray();
            var origin = sites[copy];
            // After SSA removal a register can have several incoming definitions. Do not propagate
            // a receiver address into another path, or turn an address-of-local into a ref-to-ref.
            if (readers.Any(i => i.OpCode == OpCode.Phi || i.Operands.Any(o => o is AddressOf { Target: LocalVariable l } && l == alias)
                || !dominance.Dominates(origin, sites[i])
                || sites[i] == origin && origin.Instructions.IndexOf(i) <= origin.Instructions.IndexOf(copy))) continue;
            // Earlier prototype propagation may already have copied the struct type here.
            // The complete native register copy still transports the incoming storage address;
            // no load or aggregate snapshot occurred. Keep conflicting types conservative.
            alias.Type = new ByRefTypeAnalysisContext(receiver.Type!);
            copy.SetOperand(1, new AddressOf(receiver));
            changed = true;
        }
        return changed;
    }

    private static bool IsImplicitAddress(MethodAnalysisContext method, LocalVariable source)
    {
        if (source.IsThis) return !method.IsStatic;
        // AAPCS64 passes non-HFA aggregates larger than sixteen bytes indirectly. The
        // managed parameter still represents the value: its native register copies alias
        // that value's storage, not an independent snapshot of the struct.
        if (source.IsMethodInfo || source.ParameterIndex < 0 || source.ParameterIndex >= method.Parameters.Count
            || method.AppContext.Binary.PointerSizeBytes != 8
            || method.AppContext.InstructionSet.CallingConventionResolver is not Arm64CallingConventionResolver
            || source.Type is not { IsValueType: true } type || type is WrappedTypeAnalysisContext
            || type.HasAnyGenericParameters() || Arm64HfaLayout.Get(type) != null
            || TypeSizes.UnboxedSize(type, 8) <= 16) return false;
        return Inference.ReferenceTypeConstraints.Same(type, method.Parameters[source.ParameterIndex].ParameterType);
    }
}
