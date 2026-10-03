using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Recovers generic interface dispatch through a runtime helper's stack VirtualInvokeData pair.
/// A tail merge can select several instantiations of the same method. Preserve that selection as
/// an integer phi tree and emit one managed call per instantiation, rather than trusting a Phi's type.
/// </summary>
internal static class GenericVirtualMethodDispatch
{
    public static InterfaceDispatchRecovery.Match? TryMatch(MethodAnalysisContext method, Instruction dispatch, Block dispatchBlock,
        Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homeBlock)
    {
        if (dispatch.OpCode != OpCode.IndirectCall || dispatch.Operands[0] is not LocalVariable target
            || InterfaceDispatchRecovery.Definition(definitions, target) is not { OpCode: OpCode.Move, Operands: [_, LocalVariable slot] } targetLoad
            || FrameSlots.OffsetOf(slot) is not { } slotOffset)
            return null;

        // Both reads must belong to this invocation. Looking for a matching stack offset anywhere
        // in the method would also accept an old helper whose output has since been overwritten.
        var infoLoads = dispatch.Operands.Skip(2).OfType<LocalVariable>()
            .Select(l => InterfaceDispatchRecovery.Definition(definitions, l))
            .Where(i => i is { OpCode: OpCode.Move, Operands: [_, LocalVariable read] }
                && FrameSlots.OffsetOf(read) == slotOffset + 8).Distinct().ToList();
        foreach (var helper in dispatchBlock.Instructions.ToList())
        {
            if (helper.OpCode is not (OpCode.Call or OpCode.CallVoid) || helper.Operands[0] is not Immediate)
                continue;
            var firstArg = helper.OpCode == OpCode.CallVoid ? 1 : 2;
            if (helper.Operands.Count < firstArg + 3
                || helper.Operands[firstArg + 2] is not AddressOf { Target: LocalVariable outSlot }
                || FrameSlots.OffsetOf(outSlot) != slotOffset)
                continue;
            // Raw ABI banks can still contain an older read of the same stack offset. Only
            // this helper's reaching reload is its MethodInfo; the other bank lanes are stale.
            var reachingInfoLoads = infoLoads.Where(i => HasReachingOutputPair(dispatchBlock, helper, targetLoad, i!, dispatch, slotOffset)).ToList();
            if (reachingInfoLoads.Count != 1)
                continue;
            var infoLoad = reachingInfoLoads[0]!;

            // The native helper ABI is (entry MethodInfo, closed generic MethodInfo, &out).
            // Extra raw register operands are stale ABI snapshots, not alternative arguments.
            var genericSource = helper.Operands[firstArg + 1];
            var entry = helper.Operands[firstArg];
            var entryLoad = entry is LocalVariable entryLocal
                ? InterfaceDispatchRecovery.ChaseCopies(definitions, entryLocal) : null;
            var entryMemory = (entry is MemoryOperand directMemory ? (MemoryOperand?)directMemory : null)
                ?? (entryLoad is { OpCode: OpCode.Move, Operands: [_, MemoryOperand memory] } ? memory : null);
            if (entryMemory is not { Index: null, Scale: 0, Addend: 8, Base: LocalVariable invokeData }
                || InterfaceDispatchRecovery.ChaseCopies(definitions, invokeData) is not { OpCode: OpCode.Phi, Operands: [_, LocalVariable first, LocalVariable second] } phi
                || !homeBlock.TryGetValue(phi, out var merge))
                continue;

            var firstDefinition = InterfaceDispatchRecovery.ChaseCopies(definitions, first);
            var secondDefinition = InterfaceDispatchRecovery.ChaseCopies(definitions, second);
            var slowCall = firstDefinition is { OpCode: OpCode.Call, Operands: [Immediate, ..] } ? firstDefinition
                : secondDefinition is { OpCode: OpCode.Call, Operands: [Immediate, ..] } ? secondDefinition : null;
            var fastSum = ReferenceEquals(slowCall, firstDefinition) ? secondDefinition : firstDefinition;
            if (slowCall == null || fastSum is not { OpCode: OpCode.Add } sum
                || InterfaceDispatchRecovery.ExtractVTableChain(definitions, sum) is not var (klass, methodSlot)
                || InterfaceDispatchRecovery.SlotOfMethodInfo(definitions, genericSource) != methodSlot
                || slowCall.Operands.Count < 5
                || InterfaceDispatchRecovery.ImmediateOperand(definitions, slowCall.Operands[4]) != methodSlot)
                continue;

            if (!GenericMethodSelector.TryCreate(method, genericSource, definitions, homeBlock, out var selector, out var targets))
                continue;
            // Removing earlier helpers runs DCE, which may erase this lookup's now-unused
            // class Phi before excision. Preserve its proven entry blocks, not the dead SSA value.
            var lookupHeads = InterfaceDispatchRecovery.KlassLoadHeads(definitions, homeBlock, klass, []);
            InterfaceDispatchRecovery.Match MatchFor(MethodAnalysisContext resolved) => new(resolved, phi, merge, slowCall, klass, LookupHeads: lookupHeads);
            void PrepareCall(Instruction call, MethodAnalysisContext resolved)
            {
                var assembly = resolved.DeclaringType!.DeclaringAssembly;
                for (var i = 2; i < call.Operands.Count; i++)
                    if (ReferenceEquals(call.Operands[i], infoLoad.Destination))
                        call.SetOperand(i, new RuntimeMethodInfoAnalysisContext(resolved, assembly));
            }

            var match = MatchFor(targets.Values.First());
            if (targets.Count == 1)
            {
                PrepareCall(dispatch, match.Resolved);
                InterfaceDispatchRecovery.RewriteDispatch(method, dispatch, dispatchBlock, match, definitions);
            }
            else if (!DispatchSplitter.SplitWithSelector(method, dispatch, dispatchBlock, selector, targets, MatchFor,
                         definitions, homeBlock, PrepareCall))
                return null;

            while (slowCall.Operands.Count > 5)
                slowCall.RemoveOperandAt(slowCall.Operands.Count - 1);
            slowCall.CallArgumentLayout = CallArgumentLayout.Signature;
            while (helper.Operands.Count > firstArg + 3)
                helper.RemoveOperandAt(helper.Operands.Count - 1);
            helper.CallArgumentLayout = CallArgumentLayout.Signature;
            var removed = RemoveHelperIfUnused(method.ControlFlowGraph!, helper, slotOffset);
            Logging.Logger.VerboseNewline($"generic virtual dispatch in {method.FullName}: {targets.Count} closed target(s)", "IfaceDispatch");
            // A retained helper still needs the native lookup feeding its entry MethodInfo.
            return match with { FastPathOnly = !removed, GenericHelper = helper, GenericOutputOffset = slotOffset };
        }
        return null;
    }

    // Later dispatches can reuse the same buffer. Once all calls have been rewritten, removing
    // their helpers can make an earlier helper dead too. Never excise a retained helper's lookup.
    internal static void FinishRewrites(ISILControlFlowGraph cfg, List<InterfaceDispatchRecovery.Match> matches)
    {
        bool changed;
        do
        {
            changed = false;
            for (var i = 0; i < matches.Count; i++)
            {
                var match = matches[i];
                if (match.GenericHelper is not { OpCode: not OpCode.Nop } helper
                    || !RemoveHelperIfUnused(cfg, helper, match.GenericOutputOffset))
                    continue;
                matches[i] = match with { FastPathOnly = false };
                changed = true;
            }
        } while (changed);
    }

    // The pair may feed a second indirect call or escape to another block. Rewriting one
    // consumer does not authorize deleting its producer. Keep the helper if any output survives.
    internal static bool RemoveHelperIfUnused(ISILControlFlowGraph cfg, Instruction helper, long slotOffset)
    {
        DeadCodeEliminator.Run(cfg);
        var result = helper.Destination;
        var afterHelper = new HashSet<Instruction>();
        var helperBlock = cfg.Blocks.FirstOrDefault(b => b.Instructions.Contains(helper));
        if (helperBlock == null)
            return false;
        var pending = new Queue<(Block Block, int Start)>();
        var visited = new HashSet<(Block, int)>();
        pending.Enqueue((helperBlock, helperBlock.Instructions.IndexOf(helper) + 1));
        while (pending.Count > 0)
        {
            var (block, start) = pending.Dequeue();
            if (!visited.Add((block, start))) continue;
            var overwritten = false;
            foreach (var instruction in block.Instructions.Skip(start))
            {
                // On a loop back, this invocation replaces the previous iteration's output.
                if (ReferenceEquals(instruction, helper)) { overwritten = true; break; }
                afterHelper.Add(instruction);
            }
            if (!overwritten)
                foreach (var successor in block.Successors) pending.Enqueue((successor, 0));
        }
        foreach (var instruction in cfg.Instructions)
        {
            if (ReferenceEquals(instruction, helper))
                continue;
            // An alias established before the helper can still observe the new output. Only
            // another invocation of this same proven out-buffer helper is a nonescaping use.
            var mayEscape = instruction.Operands.Any(o => o is AddressOf)
                && !(instruction.IsCall && instruction.Operands[0] is Immediate previous
                    && helper.Operands[0] is Immediate current && previous.Value == current.Value);
            foreach (var operand in instruction.Operands)
                if (UsesOutput(operand, mayEscape || afterHelper.Contains(instruction)))
                    return false;
        }
        helper.OpCode = OpCode.Nop;
        helper.SetOperands();
        return true;

        bool UsesOutput(IOperand operand, bool includeStack) => ReferenceEquals(operand, helper)
            || result != null && ReferenceEquals(operand, result)
            || operand switch
            {
                LocalVariable local => includeStack && FrameSlots.OffsetOf(local) is { } offset && offset >= slotOffset && offset < slotOffset + 16,
                MemoryOperand memory => memory.Base != null && UsesOutput(memory.Base, includeStack) || memory.Index != null && UsesOutput(memory.Index, includeStack),
                AddressOf address => UsesOutput(address.Target, includeStack),
                FieldReference field => UsesOutput(field.Local, includeStack),
                ArrayAccess array => UsesOutput(array.Array, includeStack) || UsesOutput(array.Index, includeStack),
                ArrayLength length => UsesOutput(length.Array, includeStack),
                _ => false
            };
    }

    internal static bool HasReachingOutputPair(Block block, Instruction helper, Instruction targetLoad,
        Instruction infoLoad, Instruction dispatch, long slotOffset)
    {
        var start = block.Instructions.IndexOf(helper);
        var end = block.Instructions.IndexOf(dispatch);
        var targetAt = block.Instructions.IndexOf(targetLoad);
        var infoAt = block.Instructions.IndexOf(infoLoad);
        if (start < 0 || targetAt <= start || infoAt <= start || targetAt >= end || infoAt >= end)
            return false;
        for (var i = start + 1; i < end; i++)
        {
            var instruction = block.Instructions[i];
            if (instruction.OpCode is OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall or OpCode.IndirectJump
                or OpCode.WriteMemory or OpCode.WriteLocal or OpCode.Invalid or OpCode.NotImplemented
                || instruction.Destination is MemoryOperand
                || instruction.OpCode == OpCode.Move && instruction.Operands[0] is not LocalVariable
                || instruction.Operands.Any(o => o is AddressOf))
                return false;
            if (instruction.Destination is LocalVariable written && FrameSlots.OffsetOf(written) is { } offset)
            {
                var width = instruction.MemoryAccessSize > 0 ? instruction.MemoryAccessSize : 8;
                if (offset < slotOffset + 16 && offset + width > slotOffset)
                    return false;
            }
        }
        return true;
    }
}
