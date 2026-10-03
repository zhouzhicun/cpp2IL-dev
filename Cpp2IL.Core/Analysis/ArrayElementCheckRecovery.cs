using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Discharge a proved native array guard only when its normal path is certain at this call site.</summary>
internal static class ArrayElementCheckRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8) return false;
        var calls = method.ControlFlowGraph!.Instructions.Where(i => i.IsCall
            && i.NativeHelperSummary?.Kind == NativeHelperKind.ArrayElementTypeGuard).ToArray();
        if (calls.Length == 0) return false;
        var context = new MatchContext(method); var changed = false;
        foreach (var call in calls)
        {
            var summary = call.NativeHelperSummary!;
            var first = call.OpCode == OpCode.Call ? 2 : 1;
            if (!call.HasSignatureArguments || call.Operands.Count != first + 2
                || call.Operands[0] is not Immediate target || summary.EvidenceAddresses.Count == 0
                || summary.EvidenceAddresses[0] != target.UnsignedValue
                || !ReferenceEquals(call.NativePrototype, summary.Prototype)
                || call.OpCode == OpCode.Call && (call.Destination is not LocalVariable result
                    || context.MultiplyDefined.Contains(result) || context.DistinctReaders(result).Count != 0)
                || context.Cfg.Instructions.Any(i => i.Operands.Any(o => ReferenceEquals(o, call)))) continue;

            // Reading a folded field/array operand can throw or observe memory. Do not erase its
            // evaluation along with the call. Plain locals/literals already have captured values.
            if (call.Operands[first] is not LocalVariable array
                || ExactArray(array, call, context, []) is not { } arrayType
                || call.Operands[first + 1] is not (LocalVariable or StringLiteral or Immediate)) continue;
            var value = call.Operands[first + 1];
            if (!Null(value, call, context, [])
                && (SourceType(value, call, context, []) is not { } source
                    || !ReferenceTypeConstraints.IsReference(source) || source.HasAnyGenericParameters()
                    || !ReferenceTypeConstraints.Assignable(source, arrayType.ElementType))) continue;
            // Allocation proves non-null and the runtime element type, not merely a covariant
            // array signature. The unused native result may differ on the null path, so never
            // replace a live result with either argument as a guessed alias.
            call.OpCode = OpCode.Nop; call.SetOperands(); context.Rewrote(call); changed = true;
        }
        return changed;
    }

    internal static SzArrayTypeAnalysisContext? ExactArray(LocalVariable local, Instruction use,
        MatchContext context, HashSet<LocalVariable> seen)
    {
        if (Definition(local, use, context, seen) is not { } definition) return null;
        if (Copy(definition) is LocalVariable copied) return ExactArray(copied, definition, context, seen);
        var array = definition is { OpCode: OpCode.NewArr, Operands: [_, SzArrayTypeAnalysisContext allocated, ..] }
            ? allocated : NativeArrayAllocation.ResultType(definition);
        return array != null && ReferenceTypeConstraints.IsReference(array.ElementType) && !array.HasAnyGenericParameters() ? array : null;
    }

    private static bool Null(IOperand value, Instruction use, MatchContext context, HashSet<LocalVariable> seen)
    {
        if (value is Immediate { Value: 0 }) return true;
        return value is LocalVariable local && Definition(local, use, context, seen) is { } definition
            && Copy(definition) is { } copied && Null(copied, definition, context, seen);
    }

    private static TypeAnalysisContext? SourceType(IOperand value, Instruction use,
        MatchContext context, HashSet<LocalVariable> seen)
    {
        if (value is StringLiteral) return context.Method.AppContext.SystemTypes.SystemStringType;
        if (value is not LocalVariable local || !ArrayElementAddressRecovery.Stable(local, context)) return null;
        if (!context.Definitions.ContainsKey(local))
        {
            var method = context.Method;
            if (!method.ParameterLocals.Contains(local)) return null;
            if (local.IsThis && !method.IsStatic) return method.DeclaringType;
            return local.ParameterIndex >= 0 && local.ParameterIndex < method.Parameters.Count
                ? method.Parameters[local.ParameterIndex].ParameterType : null;
        }
        if (Definition(local, use, context, seen) is not { } definition) return null;
        if (Copy(definition) is { } copied) return SourceType(copied, definition, context, seen);
        if (definition.OpCode == OpCode.Call && definition.Operands[0] is MethodAnalysisContext callee
            && !LocalVariables.IsInjectedHelper(callee)) return CallSiteSignature.Read(definition)?.ResultType;
        if (definition is { OpCode: OpCode.Newobj or OpCode.NewArr, Operands: [_, TypeAnalysisContext allocated, ..] }) return allocated;
        return null; // a local's inferred consumer type is not evidence about its producer
    }

    private static Instruction? Definition(LocalVariable local, Instruction use,
        MatchContext context, HashSet<LocalVariable> seen)
        => seen.Count < 32 && seen.Add(local) && ArrayElementAddressRecovery.Stable(local, context)
            && context.Definitions.TryGetValue(local, out var definition) && context.Dominates(definition, use) ? definition : null;

    private static IOperand? Copy(Instruction instruction)
        => instruction is { OpCode: OpCode.Move, IntegerMoveWidth: 0 or 64, MemoryAccessSize: 0,
            NativeMemoryAccess: null, NativeMemoryLane: null, FloatingMoveWidth: 0, IntegerToFloatBitMoveWidth: 0,
            Operands: [_, LocalVariable or StringLiteral or Immediate] } ? instruction.Operands[1] : null;
}
