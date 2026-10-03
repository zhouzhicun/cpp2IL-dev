using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Remove native dead receiver dependencies before signature typing can disguise their scalar/phi origins.</summary>
internal static class UnusedReceiverRecovery
{
    internal static bool Run(MethodAnalysisContext method) => Run(method,
        target => Arm64UnusedReceiver.IsUnused(target, loadRaw: true));

    internal static bool Run(MethodAnalysisContext method, Func<MethodAnalysisContext, bool> unused)
    {
        var changed = false;
        var proofs = new Dictionary<MethodAnalysisContext, bool>();
        var context = new MatchContext(method);
        foreach (var call in method.ControlFlowGraph!.Instructions)
        {
            if (!call.HasSignatureArguments
                || call.Operands[0] is not MethodAnalysisContext target || target.IsStatic || target.IsVirtual && !target.IsFinal
                || target.Name == ".ctor" || target.DeclaringType is not { IsValueType: false, IsInterface: false } owner) continue;
            var receiver = call.OpCode == OpCode.Call ? 2 : 1;
            if (call.Operands.Count <= receiver) continue;
            // A null receiver works for a native/direct IL call, but C# recompilation can add
            // callvirt's null check. Reuse a compatible existing this; never invent that null.
            if (method.IsStatic || method.DeclaringType is not { IsValueType: false } here
                || !(DerivesFrom(here, owner) || SameOpenGenericOwner(method, target))
                || method.ParameterLocals.FirstOrDefault(p => p.IsThis) is not { } replacement) continue;
            if (Equals(call.Operands[receiver], replacement) || !Discardable(call.Operands[receiver], context, [], call)) continue;
            if (!proofs.TryGetValue(target, out var proved)) proofs[target] = proved = unused(target);
            if (!proved) continue;
            call.SetOperand(receiver, replacement);
            changed = true;
        }
        return changed;
    }

    private static bool SameOpenGenericOwner(MethodAnalysisContext caller, MethodAnalysisContext target)
        => caller.DeclaringType is { GenericParameters.Count: > 0 } owner
           && target is ConcreteGenericMethodAnalysisContext { IsVirtual: true, IsFinal: true } concrete
           && ReferenceEquals(concrete.BaseMethodContext.DeclaringType, owner);

    // Keep receiver loads which can fault. Calls remain as independent effectful instructions even if
    // their result becomes dead; pure copies/phis of those results need not impose a fictitious receiver.
    internal static bool Discardable(IOperand value, MatchContext context, HashSet<LocalVariable> seen, Instruction? ignoredCall = null)
    {
        if (value is Immediate or TypeAnalysisContext) return true;
        if (value is AddressOf { Target: LocalVariable slot } && FrameSlots.OffsetOf(slot) != null) return true;
        if (value is not LocalVariable local || context.MultiplyDefined.Contains(local) || seen.Count > 64) return false;
        // This load remains necessary for an independent store or managed argument.
        // Other receivers and raw ABI arguments may themselves disappear later.
        if (ignoredCall != null && context.DistinctReaders(local).Any(reader => !ReferenceEquals(reader, ignoredCall)
            && KeepsEvaluation(reader, local, context, []))) return true;
        if (!seen.Add(local)) return true;
        if (!context.Definitions.TryGetValue(local, out var definition)) return context.Method.ParameterLocals.Contains(local);
        if (definition.IsCall || definition.OpCode == OpCode.ReadCallResult) return true;
        // A native add/sub only forms a byte address; it does not dereference that address.
        // Write-back stores can leave precisely this value in an ABI-dead receiver register.
        if (definition.OpCode is not (OpCode.Move or OpCode.Phi)
            && !(definition.OpCode is OpCode.Add or OpCode.Subtract && definition.IntegerArithmeticWidth is 32 or 64)
            && !(definition.OpCode == OpCode.ShiftLeft && definition.IntegerShiftWidth is 32 or 64)) return false;
        return definition.NativeMemoryAccess is not { Ordered: true }
            && definition.Operands.Skip(1).All(source => Discardable(source, context, seen, ignoredCall));
    }

    private static bool KeepsEvaluation(Instruction reader, LocalVariable value, MatchContext context, HashSet<Instruction> seen)
    {
        if (!seen.Add(reader) || seen.Count > 64) return false;
        if (reader is { OpCode: OpCode.Move, Operands: [MemoryOperand or FieldReference or ArrayAccess, _] }) return true;
        // An ABI lane may reach a real argument through an aggregate pack. Keep
        // the independent load in that dataflow; a dead pack alone proves nothing.
        if (reader.OpCode is OpCode.PackIntegerPair or OpCode.PackFloatAggregate or OpCode.Move
            && reader.Destination is LocalVariable packed)
            return context.DistinctReaders(packed).Any(next => KeepsEvaluation(next, packed, context, new(seen)));
        if (!reader.HasSignatureArguments || reader.Operands[0] is not MethodAnalysisContext target) return false;
        var first = (reader.OpCode == OpCode.Call ? 2 : 1) + (target.IsStatic ? 0 : 1);
        return reader.Operands.Skip(first).Take(target.Parameters.Count)
            .Any(operand => MatchContext.ReadLocals(new(-1, OpCode.Return, operand)).Contains(value));
    }

    private static bool DerivesFrom(TypeAnalysisContext type, TypeAnalysisContext ancestor)
    {
        var seen = new HashSet<TypeAnalysisContext>();
        while (seen.Add(type))
        {
            if (ReferenceEquals(type.DeclaringAssembly, ancestor.DeclaringAssembly) && type.FullName == ancestor.FullName) return true;
            if (type.BaseType is not { } parent) break;
            type = parent;
        }
        return false;
    }
}
