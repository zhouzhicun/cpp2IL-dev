using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Recovers interface calls from GetInterfaceInvokeData which is usually inlined. that method scans klass->interfaceOffsets
// for the declaring interface, indexes the vtable with (entryOffset + slot), or falls back to a slow path
// helper when the scan fails.
public static class InterfaceDispatchRecovery
{
    public static void Run(MethodAnalysisContext method)
    {
        // offsets below are the 64-bit Il2CppClass layout
        if (method.AppContext.Binary.PointerSizeBytes != 8)
            return;

        var cfg = method.ControlFlowGraph!;

        var definitions = new Dictionary<LocalVariable, Instruction>();
        var homeBlock = new Dictionary<Instruction, Block>();

        foreach (var block in cfg.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                homeBlock[instruction] = block;
                if (instruction.Destination is LocalVariable destination)
                    definitions[destination] = instruction;
            }
        }

        var changed = false;

        var pending = new List<Match>();
        var deferred = new List<Match>();
        foreach (var block in cfg.Blocks.ToList())
        {
            foreach (var instruction in block.Instructions.ToList())
            {
                if (instruction.OpCode is not (OpCode.IndirectCall or OpCode.IndirectJump))
                    continue;

                if (MatchDispatch(method, instruction, definitions, homeBlock) is not { } match)
                {
                    // The compiler may merge the methodPtr itself after several independent interface
                    // lookups. Each incoming target has its own invoke-data phi, so the ordinary matcher
                    // cannot see one phi immediately below the final indirect call.
                    if (MatchMergedSameMethodTargets(method, instruction, definitions, homeBlock) is { Count: > 0 } merged)
                    {
                        RewriteDispatch(method, instruction, block, merged[0], definitions);
                        pending.AddRange(merged);
                        changed = true;
                        continue;
                    }
                    // a generic interface method: the lookup's entry goes through a runtime helper into a stack slot
                    if (GenericVirtualMethodDispatch.TryMatch(method, instruction, block, definitions, homeBlock) is { } genericMatch)
                    {
                        pending.Add(genericMatch);
                        changed = true;
                        continue;
                    }

                    // one call site shared by several interface methods (tail-merged scans): duplicate it per slot
                    if (MultiSlotInterfaceDispatch.TrySplit(method, instruction, block, definitions, homeBlock) is { Count: > 0 } split)
                    {
                        pending.AddRange(split);
                        changed = true;
                    }
                    continue;
                }

                TrimSlowCalls(cfg, method, definitions, homeBlock);
                RewriteDispatch(method, instruction, block, match, definitions);
                pending.Add(match);
                changed = true;
            }
        }

        // Excise only once every dispatch is rewritten: one lookup's invoke data may reach a second dispatch through
        // a loop phi, and that second dispatch has to be a direct call before the first lookup's values look dead
        GenericVirtualMethodDispatch.FinishRewrites(cfg, pending);
        foreach (var match in pending)
        {
            if (match.FastPathOnly)
                continue; // the scan stays as dead code for now; the call itself is what matters

            if (ReferenceEquals(match.InvokeDataPhi, match.SlowCall))
            {
                // the helper's result now has no consumer: drop the lookup call itself
                if (!cfg.Instructions.Any(i => !ReferenceEquals(i, match.SlowCall) && i.Operands.Any(o => o is LocalVariable l && ReferenceEquals(l, match.KlassLocal)
                    || o is MemoryOperand { Base: LocalVariable mb } && ReferenceEquals(mb, match.KlassLocal))))
                {
                    match.SlowCall.OpCode = OpCode.Nop;
                    match.SlowCall.SetOperands();
                }
            }
            else if (!TryExciseLookup(cfg, match, definitions, homeBlock))
            {
                // The lookup stays behind as dead code for now; once every other call in the method has resolved
                // and lost its stale argument registers, the lookup's values may be dead and the excision is retried
                deferred.Add(match);
            }
        }

        if (deferred.Count > 0)
            method.PutExtraData(DeferredKey, deferred);

        if (changed)
            DeadCodeEliminator.Run(method);
    }

    // The slow-path helper takes (obj/klass, interface, slot); the lifter kept every argument register on the
    // call, and those stale reads of another dispatch's temporaries would keep that dispatch's lookup alive
    private static void TrimSlowCalls(ISILControlFlowGraph cfg, MethodAnalysisContext method, Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homeBlock)
    {
        foreach (var dispatch in cfg.Instructions)
        {
            if (dispatch.OpCode is not (OpCode.IndirectCall or OpCode.IndirectJump) || MatchDispatch(method, dispatch, definitions, homeBlock) is not { SlowCall: { } slowCall })
                continue;

            var keep = (slowCall.OpCode == OpCode.CallVoid ? 1 : 2) + 3;
            while (slowCall.Operands.Count > keep)
                slowCall.RemoveOperandAt(slowCall.Operands.Count - 1);
            slowCall.CallArgumentLayout = CallArgumentLayout.Signature;
        }
    }

    private const string DeferredKey = "InterfaceDispatchDeferredExcisions";

    /// <summary>Retries the lookup excisions that failed earlier, after the remaining calls resolved and shed their raw arguments.</summary>
    public static void RetryExcisions(MethodAnalysisContext method)
    {
        if (method.GetExtraData<List<Match>>(DeferredKey) is not { Count: > 0 } deferred)
            return;

        var cfg = method.ControlFlowGraph!;
        var definitions = new Dictionary<LocalVariable, Instruction>();
        var homeBlock = new Dictionary<Instruction, Block>();
        foreach (var block in cfg.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                homeBlock[instruction] = block;
                if (instruction.Destination is LocalVariable destination)
                    definitions[destination] = instruction;
            }
        }

        var changed = false;
        foreach (var match in deferred)
        {
            if (!cfg.Blocks.Contains(match.Merge) || !homeBlock.ContainsKey(match.SlowCall))
                continue;

            Logging.Logger.VerboseNewline($"retry excision in {method.FullName}: merge {match.Merge.ID}", "IfaceDispatch");
            if (TryExciseLookup(cfg, match, definitions, homeBlock))
                changed = true;
            else
            {
                // the slow-path helper is pure and its result has no consumer: at least the call need not survive
                match.SlowCall.OpCode = OpCode.Nop;
                match.SlowCall.SetOperands();
            }
        }

        method.PutExtraData(DeferredKey, new List<Match>());
        if (changed)
            DeadCodeEliminator.Run(method);
    }

    private static long VTableOffsetFor(Dictionary<LocalVariable, Instruction> definitions) => RuntimeLayoutContract.Offset(LayoutApp(definitions), "Il2CppClass.vtable", 0x138);
    private static ApplicationAnalysisContext? LayoutApp(Dictionary<LocalVariable, Instruction> definitions) => definitions.Keys.Select(l => l.Type?.AppContext).FirstOrDefault(a => a != null);
    private const int InvokeDataShift = 4; // sizeof(VirtualInvokeData) == 16

    internal record struct Match(
        MethodAnalysisContext Resolved,
        Instruction InvokeDataPhi,
        Block Merge,
        Instruction SlowCall,
        LocalVariable KlassLocal,
        bool FastPathOnly = false, Instruction? GenericHelper = null, long GenericOutputOffset = 0,
        List<Block>? LookupHeads = null);

    private static List<Match>? MatchMergedSameMethodTargets(MethodAnalysisContext method, Instruction dispatch,
        Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homeBlock)
    {
        if (dispatch.OpCode != OpCode.IndirectCall || dispatch.Operands[0] is not LocalVariable target
            || Definition(definitions, target) is not { OpCode: OpCode.Phi } targetPhi
            || targetPhi.Operands.Count is < 3 or > 9)
            return null;

        var matches = new List<Match>();
        foreach (var input in targetPhi.Operands.Skip(1))
        {
            if (input is not LocalVariable alternative || ReferenceEquals(alternative, target)) return null;
            var probe = new Instruction(-1, OpCode.IndirectCall, alternative);
            if (MatchDispatch(method, probe, definitions, homeBlock) is not { FastPathOnly: false } match)
                return null;
            if (matches.Count != 0 && !MethodIdentity.Same(matches[0].Resolved, match.Resolved))
                return null;
            if (matches.Any(prior => ReferenceEquals(prior.InvokeDataPhi, match.InvokeDataPhi)))
                return null;
            matches.Add(match);
        }

        Logging.Logger.VerboseNewline($"merged interface targets in {method.FullName}: {matches.Count} lookups -> {matches[0].Resolved.FullName}", "IfaceDispatch");
        return matches;
    }

    internal static Match? MatchDispatch(MethodAnalysisContext method, Instruction dispatch, Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homeBlock)
    {
        // the call target loads VirtualInvokeData::methodPtr, separately or folded in
        var targetLoad = dispatch.Operands[0] switch
        {
            MemoryOperand folded => folded,
            LocalVariable target when Definition(definitions, target) is { OpCode: OpCode.Move, Operands: [_, MemoryOperand loaded] } => loaded,
            _ => default(MemoryOperand?)
        };

        if (targetLoad is not { Index: null, Scale: 0, Addend: 0, Base: LocalVariable invokeData })
        {
            if (dispatch.Operands[0] is LocalVariable unresolvedTarget)
            {
                var definition = Definition(definitions, unresolvedTarget);
                Logging.Logger.VerboseNewline($"interface dispatch in {method.FullName}: target {unresolvedTarget} defined by {definition}", "IfaceDispatch");
                if (definition is { OpCode: OpCode.Phi } targetPhi)
                    Logging.Logger.VerboseNewline($"interface dispatch in {method.FullName}: target alternatives [{string.Join(" | ", targetPhi.Operands.Skip(1).OfType<LocalVariable>().Select(l => $"{l} := {Definition(definitions, l)}"))}]", "IfaceDispatch");
            }
            return null;
        }

        var invokeDataDefinition = Definition(definitions, invokeData);

        // Some builds call GetInterfaceInvokeDataFromVTable outright (or the inline scan folded away), so the
        // invoke data comes straight from the helper: (obj, interface, slot) -> VirtualInvokeData*
        if (invokeDataDefinition is { OpCode: OpCode.Call, Operands: [Immediate, _, _, var directInterface, var directSlot, ..] } directCall)
        {
            if (TypeOperand(definitions, directInterface) is not { } directDeclaring || !IsInterfaceType(directDeclaring))
            {
                Logging.Logger.VerboseNewline($"direct interface helper in {method.FullName}: interface operand not resolved: {directInterface}", "IfaceDispatch");
                return null;
            }
            directDeclaring = Unwrap(directDeclaring);

            if (ImmediateOperand(definitions, directSlot) is not { } directSlotValue || directSlotValue is < 0 or > ushort.MaxValue)
            {
                Logging.Logger.VerboseNewline($"direct interface helper in {method.FullName}: slot operand not constant: {directSlot}", "IfaceDispatch");
                return null;
            }

            if (ResolveInterfaceSlot(directDeclaring, (int)directSlotValue) is not { } directResolved
                || !homeBlock.TryGetValue(directCall, out var callBlock))
            {
                Logging.Logger.VerboseNewline($"direct interface helper in {method.FullName}: slot {directSlotValue} of {directDeclaring.FullName} not found", "IfaceDispatch");
                return null;
            }

            return new Match(directResolved, directCall, callBlock, directCall, invokeData);
        }

        // The compiler may duplicate the dispatch onto the scan's found path (tail duplication), so the invoke data
        // is the vtable entry sum with no phi. The slot comes out of the sum; the interface is what the method's
        // slow-path helper calls (or scan comparisons) name for that slot.
        if (invokeDataDefinition is { OpCode: OpCode.Add } fastSum && ExtractVTableChain(definitions, fastSum) is var (fastKlass, fastSlot)
            && InterfaceForSlot(method, definitions, fastSlot) is { } fastInterface
            && ResolveInterfaceSlot(fastInterface, fastSlot) is { } fastResolved
            && homeBlock.TryGetValue(dispatch, out var fastBlock))
        {
            Logging.Logger.VerboseNewline($"interface dispatch in {method.FullName}: fast-path-only dispatch on {fastInterface.FullName} slot {fastSlot} -> {fastResolved.Name}", "IfaceDispatch");
            return new Match(fastResolved, fastSum, fastBlock, fastSum, fastKlass, true);
        }

        if (invokeDataDefinition is { OpCode: OpCode.Phi } anyPhi && anyPhi.Operands.Count != 3)
        {
            ClassifyPhiInputs(method, definitions, anyPhi);
            return null;
        }

        if (invokeDataDefinition is not { OpCode: OpCode.Phi, Operands: [_, LocalVariable first, LocalVariable second] } phi)
        {
            var home = homeBlock.TryGetValue(dispatch, out var dispatchBlock) ? dispatchBlock : null;
            Logging.Logger.VerboseNewline($"interface dispatch in {method.FullName}: invoke data {invokeData} defined by {invokeDataDefinition}; dispatch {dispatch} in block {home?.ID} preds [{(home == null ? "" : string.Join(",", home.Predecessors.Select(b => b.ID)))}] block head [{(home == null ? "" : string.Join(" | ", home.Instructions.Take(3)))}]", "IfaceDispatch");
            return null;
        }

        var firstDefinition = Definition(definitions, first);
        var secondDefinition = Definition(definitions, second);

        var slowCall = firstDefinition is { OpCode: OpCode.Call } 
            ? firstDefinition
            : secondDefinition is { OpCode: OpCode.Call } ? secondDefinition : null;
        var vtableEntry = ReferenceEquals(slowCall, firstDefinition) ? secondDefinition : firstDefinition;

        // slow path is GetInterfaceInvokeDataFromVTableSlowPath(obj, interface, slot), never resolved
        if (slowCall is not { Operands: [Immediate, _, _, var interfaceArg, var slotArg, ..] })
        {
            ClassifyPhiInputs(method, definitions, phi);
            return null;
        }

        if (TypeOperand(definitions, interfaceArg) is not { } declaringInterface || !IsInterfaceType(declaringInterface))
        {
            Logging.Logger.VerboseNewline($"interface dispatch in {method.FullName}: slow-path interface operand not resolved: {interfaceArg}", "IfaceDispatch");
            return null;
        }
        declaringInterface = Unwrap(declaringInterface);

        if (ImmediateOperand(definitions, slotArg) is not { } slotValue || slotValue is < 0 or > ushort.MaxValue)
        {
            ClassifyPhiInputs(method, definitions, phi);
            return null;
        }

        var slot = (int)slotValue;

        // fast path computes klass + vtableOffset + ((entryOffset + slot) << 4) (the +slot folds away for slot 0)
        if (MatchVTableEntryChain(definitions, vtableEntry, slot) is not { } klassLocal)
        {
            Logging.Logger.VerboseNewline($"interface dispatch in {method.FullName}: vtable chain not matched from {vtableEntry}", "IfaceDispatch");
            return null;
        }

        if (ResolveInterfaceSlot(declaringInterface, slot) is not { } resolved)
            return null;

        if (!homeBlock.TryGetValue(phi, out var merge))
            return null;

        return new Match(resolved, phi, merge, slowCall, klassLocal);
    }

    // Diagnostic census of a dispatch whose invoke data merges more than the two expected values (or whose slow
    // path has no constant slot): which heads feed it and with which slot, so the unmatched shapes can be counted
    private static void ClassifyPhiInputs(MethodAnalysisContext method, Dictionary<LocalVariable, Instruction> definitions, Instruction phi)
    {
        var parts = new List<string>();
        foreach (var input in phi.Operands.Skip(1))
        {
            if (input is not LocalVariable local)
            {
                parts.Add($"raw:{input}");
                continue;
            }

            var definition = ChaseCopies(definitions, local);
            switch (definition)
            {
                case { OpCode: OpCode.Call, Operands: [Immediate, _, _, var itf, var slotOperand, ..] }:
                    parts.Add($"slow:{Unwrap(TypeOperand(definitions, itf) ?? method.AppContext.SystemTypes.SystemObjectType).Name}#{SlotValues(definitions, slotOperand)}");
                    break;
                case { OpCode: OpCode.Add } sum when ExtractVTableChain(definitions, sum) is var (_, chainSlot):
                    parts.Add($"fast#{chainSlot}");
                    break;
                case { OpCode: OpCode.Phi }:
                    parts.Add("phi");
                    break;
                default:
                    parts.Add($"other:{definition?.OpCode.ToString() ?? "undefined"}");
                    break;
            }
        }

        Logging.Logger.VerboseNewline($"interface dispatch in {method.FullName}: invoke data phi inputs [{string.Join(", ", parts)}]", "IfaceDispatch");
    }

    // the constant(s) a slot operand can take: a constant, or a phi of constants
    internal static string SlotValues(Dictionary<LocalVariable, Instruction> definitions, IOperand operand)
    {
        if (ImmediateOperand(definitions, operand) is { } single)
            return single.ToString();

        if (operand is LocalVariable local && ChaseCopies(definitions, local) is { OpCode: OpCode.Phi } slotPhi)
            return "{" + string.Join("|", slotPhi.Operands.Skip(1).Select(o => ImmediateOperand(definitions, o)?.ToString() ?? "?")) + "}";

        return "?";
    }

    // the klass term: loaded from an object, or (two scan heads merging into one tail) a phi of such loads
    private static bool IsKlassLoad(Dictionary<LocalVariable, Instruction> definitions, LocalVariable local, HashSet<LocalVariable> visited)
    {
        if (!visited.Add(local))
            return true;

        return ChaseCopies(definitions, local) switch
        {
            { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable }] } => true,
            // (a garbage input - the register's value on a path that never reaches the klass use - does not count)
            { OpCode: OpCode.Phi } phi => phi.Operands.Skip(1).Where(o => !(o is LocalVariable garbage && IsGarbageForKlass(definitions, garbage))).ToList() is { Count: > 0 } real
                                          && real.All(o => o is LocalVariable input && IsKlassLoad(definitions, input, visited)),
            _ => false
        };
    }

    /// <summary>
    /// A phi input that cannot be a class pointer: a local typed as a managed object, a parameter or a stale incoming
    /// register value (no definition), or a call result. The compiler merges such a register with a klass only where
    /// the two paths never share the use, so for a klass-consuming use the input is noise.
    /// </summary>
    internal static bool IsGarbageForKlass(Dictionary<LocalVariable, Instruction> definitions, LocalVariable local)
    {
        if (local.Type is RuntimeClassTypeAnalysisContext)
            return false;
        if (local.Type != null && !IsClassLike(local.Type))
            return true;

        var definition = ChaseCopies(definitions, local);
        return definition == null || definition.IsCall;
    }

    // klass + vtableOffset + ((entry + slot) << 4), or with the slot folded into the constant: the klass local and the slot
    internal static (LocalVariable Klass, int Slot)? ExtractVTableChain(Dictionary<LocalVariable, Instruction> definitions, Instruction sum, long carried = 0)
    {
        if (FlattenSum(definitions, sum, 0) is not { } terms)
            return null;

        // carried: a constant added further up (after a phi of such sums), part of this sum's offset
        var constant = carried + terms.Where(t => t is Immediate).Sum(t => ((Immediate)t).Value);
        var locals = terms.OfType<LocalVariable>().ToList();
        if (locals.Count != 2 || constant < VTableOffsetFor(definitions) || (constant - VTableOffsetFor(definitions)) % (1L << InvokeDataShift) != 0)
            return null;

        foreach (var candidate in locals)
        {
            var other = locals.First(l => !ReferenceEquals(l, candidate));
            if (!IsKlassLoad(definitions, candidate, []))
                continue;

            if (ChaseCopies(definitions, other) is not { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable flatIndex, Immediate { Value: InvokeDataShift }] })
                continue;

            var slot = (int)((constant - VTableOffsetFor(definitions)) >> InvokeDataShift);
            var flatEntry = ChaseSlotIndex(definitions, flatIndex);
            switch (flatEntry)
            {
                case { OpCode: OpCode.Add, Operands: [_, LocalVariable flatBefore, Immediate flatSlot] }:
                    slot += (int)flatSlot.Value;
                    flatEntry = ChaseCopies(definitions, flatBefore);
                    break;
                case { OpCode: OpCode.Add, Operands: [_, MemoryOperand { Base: not null }, Immediate foldedSlot] }:
                    // the entry load folded into the add
                    return (candidate, slot + (int)foldedSlot.Value);
                case { OpCode: OpCode.Add, Operands: [_, MemoryOperand { Base: not null }, LocalVariable slotLocal] } when ImmediateOperand(definitions, slotLocal) is { } localSlot:
                    // a generic interface method: the slot comes from its MethodInfo rather than an immediate
                    return (candidate, slot + (int)localSlot);
                case { OpCode: OpCode.Add, Operands: [_, LocalVariable flatBeforeLocal, LocalVariable slotLocal2] } when ImmediateOperand(definitions, slotLocal2) is { } localSlot2:
                    slot += (int)localSlot2;
                    flatEntry = ChaseCopies(definitions, flatBeforeLocal);
                    break;
            }

            if (flatEntry is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: not null }] })
                return (candidate, slot);
        }

        return null;
    }

    // The interface a slot belongs to: the slow-path helper call in this method with that slot, else the single
    // interface the scan comparisons ([entry - 8] == typeof(I)) test against
    private static TypeAnalysisContext? InterfaceForSlot(MethodAnalysisContext method, Dictionary<LocalVariable, Instruction> definitions, int slot)
    {
        var lookup = Utils.Arm64RuntimeHelperCatalog.GetOrCreate(method.AppContext).InterfaceLookup;
        TypeAnalysisContext? fromScan = null;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction is { OpCode: OpCode.Call, Operands: [Immediate target, _, _, var itfOperand, var slotOperand, ..] } && lookup != 0 && target.UnsignedValue == lookup
                && ImmediateOperand(definitions, slotOperand) == slot && TypeOperand(definitions, itfOperand) is { } fromHelper && IsInterfaceType(fromHelper))
                return Unwrap(fromHelper);

            if (instruction is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, MemoryOperand { Addend: -8 }, var compared] }
                && TypeOperand(definitions, compared) is { } scanned && IsInterfaceType(scanned))
            {
                if (fromScan != null && fromScan.FullName != Unwrap(scanned).FullName)
                    fromScan = null; // ambiguous
                else
                    fromScan ??= Unwrap(scanned);
            }
        }

        return fromScan;
    }

    internal static bool IsInterfaceType(TypeAnalysisContext type)
    {
        if (type is RuntimeClassTypeAnalysisContext { RepresentedType: { } represented })
            type = represented;
        return type is not RuntimeMethodInfoAnalysisContext && (type is GenericInstanceTypeAnalysisContext { GenericType.IsInterface: true } || type.IsInterface);
    }

    internal static TypeAnalysisContext Unwrap(TypeAnalysisContext type) => type is RuntimeClassTypeAnalysisContext { RepresentedType: { } r } ? r : type;

    private static LocalVariable? MatchVTableEntryChain(Dictionary<LocalVariable, Instruction> definitions, Instruction? vtableEntry, int slot)
    {
        // The sum klass + vtableOffset + (entry << 4) can be associated either way round; flatten it into its terms.
        if (vtableEntry is { OpCode: OpCode.Add } && FlattenSum(definitions, vtableEntry, 0) is { } terms)
        {
            var constant = terms.Where(t => t is Immediate).Sum(t => ((Immediate)t).Value);
            var locals = terms.OfType<LocalVariable>().ToList();

            // the slot is either folded into the constant (vtableOffset + slot*16) or added to the entry offset
            var slotInConstant = constant == VTableOffsetFor(definitions) + slot * (1L << InvokeDataShift);
            if ((constant == VTableOffsetFor(definitions) || slotInConstant) && locals.Count == 2)
            {
                foreach (var candidate in locals)
                {
                    var other = locals.First(l => !ReferenceEquals(l, candidate));
                    if (!IsKlassLoad(definitions, candidate, []))
                        continue;

                    if (ChaseCopies(definitions, other) is not { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable flatIndex, Immediate { Value: InvokeDataShift }] })
                        continue;

                    var flatEntry = ChaseSlotIndex(definitions, flatIndex);
                    if (!slotInConstant && flatEntry is { OpCode: OpCode.Add, Operands: [_, LocalVariable flatBefore, Immediate flatSlot] })
                    {
                        if (flatSlot.Value != slot)
                            continue;
                        flatEntry = ChaseCopies(definitions, flatBefore);
                    }
                    else if (!slotInConstant && flatEntry is { OpCode: OpCode.Add, Operands: [_, MemoryOperand { Base: not null }, Immediate foldedSlot] })
                    {
                        if (foldedSlot.Value != slot)
                            continue;
                        return candidate; // the entry load folded into the add
                    }
                    else if (!slotInConstant && slot != 0)
                        continue;

                    if (flatEntry is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: not null }] })
                        return candidate;
                }
            }

            Logging.Logger.VerboseNewline($"vtable sum terms: constant=0x{constant:X} locals=[{string.Join("; ", locals.Select(l => $"{l} := {Definition(definitions, l)}"))}] slot={slot}", "IfaceDispatch");
        }

        if (vtableEntry is not { OpCode: OpCode.Add, Operands: [_, LocalVariable addLeft, LocalVariable addRight] })
            return null;

        var (klassCandidate, sum) = Definition(definitions, addRight) is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0 }] }
            ? (addRight, addLeft)
            : (addLeft, addRight);

        if (Definition(definitions, klassCandidate) is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable }] })
            return null;

        if (ChaseCopies(definitions, sum) is not { OpCode: OpCode.Add, Operands: [_, LocalVariable shifted, Immediate { Value: var vtable }] } || vtable != VTableOffsetFor(definitions))
            return null;

        if (ChaseCopies(definitions, shifted) is not { OpCode: OpCode.ShiftLeft, Operands: [_, LocalVariable index, Immediate { Value: InvokeDataShift }] })
            return null;

        var entryOffset = ChaseSlotIndex(definitions, index);

        if (entryOffset is { OpCode: OpCode.Add, Operands: [_, LocalVariable beforeSlot, Immediate slotAddend] })
        {
            if (slotAddend.Value != slot)
                return null;

            entryOffset = ChaseCopies(definitions, beforeSlot);
        }
        else if (slot != 0)
            return null;

        if (entryOffset is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Base: not null }] })
            return null;

        return klassCandidate;
    }

    // InterfaceOffsetPair.offset is a signed 32-bit field. ADD ...,Wn,SXTW #4
    // now retains its conversions; these identify the same slot load as LDRSW.
    // Do not strip arbitrary casts (especially byte truncation or unsigned widening).
    internal static Instruction? ChaseSlotIndex(Dictionary<LocalVariable, Instruction> definitions, LocalVariable index)
    {
        var definition = ChaseCopies(definitions, index);
        if (definition is not { OpCode: OpCode.Convert,
                Operands: [_, TypeAnalysisContext { FullName: "System.Int64" }, LocalVariable low, TypeAnalysisContext { FullName: "System.Int32" }] })
            return definition;
        var narrow = ChaseCopies(definitions, low);
        var loaded = narrow is { OpCode: OpCode.Convert,
            Operands: [_, TypeAnalysisContext { FullName: "System.Int32" }, LocalVariable source] }
            ? ChaseCopies(definitions, source) : narrow;
        bool WordLoad(Instruction? candidate) => candidate is { OpCode: OpCode.Move, MemoryAccessSize: 4,
            Operands: [_, MemoryOperand { Base: not null }] };
        if (WordLoad(loaded)) return loaded;
        if (loaded is { OpCode: OpCode.Add, IntegerArithmeticWidth: 32,
                Operands: [_, LocalVariable offset, Immediate { Value: >= 0 and <= ushort.MaxValue }] }
            && WordLoad(ChaseCopies(definitions, offset))) return loaded;
        // ARM64 may fold LDRSW of InterfaceOffsetPair.offset into the 32-bit ADD before the signed
        // extension. The fast vtable chain already understands this memory+slot sum, but it must
        // survive the extension chase to reach that matcher.
        if (loaded is { OpCode: OpCode.Add, IntegerArithmeticWidth: 32,
                Operands: [_, MemoryOperand { Base: not null, Index: null, Scale: 0 },
                    Immediate { Value: >= 0 and <= ushort.MaxValue }] }) return loaded;
        return definition;
    }

    // An operand that is a type, directly or through copies of a typeof load
    internal static TypeAnalysisContext? TypeOperand(Dictionary<LocalVariable, Instruction> definitions, IOperand operand) => TypeOperand(definitions, operand, []);

    private static TypeAnalysisContext? TypeOperand(Dictionary<LocalVariable, Instruction> definitions, IOperand operand, HashSet<LocalVariable> visited)
    {
        switch (operand)
        {
            case TypeAnalysisContext type:
                return type;
            case LocalVariable local when visited.Add(local):
                switch (ChaseCopies(definitions, local))
                {
                    case { OpCode: OpCode.Move, Operands: [_, TypeAnalysisContext loaded] }:
                        return loaded;
                    // the class pointer read through the local that holds its usage global's address
                    case { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext through } }] }:
                        return through;
                    case { OpCode: OpCode.Phi } phi:
                    {
                        // the same class arriving over several paths (tail-merged scans, rgctx loads on each). An input
                        // that is a plain object (typed, and not as a class handle) is a garbage merge of the register
                        // on a path that never reaches this klass use: a klass is never merged with an object on purpose
                        TypeAnalysisContext? agreed = null;
                        var sawClass = false;
                        foreach (var input in phi.Operands.Skip(1))
                        {
                            var candidate = TypeOperand(definitions, input, visited);
                            if (candidate == null && input is LocalVariable garbage && IsGarbageForKlass(definitions, garbage))
                                continue;
                            if (candidate == null || agreed != null && Unwrap(agreed).FullName != Unwrap(candidate).FullName)
                            {
                                agreed = null;
                                sawClass = false;
                                break;
                            }
                            agreed ??= candidate;
                            sawClass = true;
                        }
                        return sawClass ? agreed : (local.Type is RuntimeClassTypeAnalysisContext phiHandle ? phiHandle : null);
                    }
                }
                // a local the type propagation already named as a class handle (loaded through rgctx, say)
                return local.Type is RuntimeClassTypeAnalysisContext handle ? handle : null;
            default:
                return null;
        }
    }

    // a type that could still stand for a class pointer (untyped-ish integers/pointers), as opposed to a managed object
    private static bool IsClassLike(TypeAnalysisContext type) =>
        type is StaticFieldStorageTypeAnalysisContext || type.FullName is "System.IntPtr" or "System.UIntPtr" or "System.Int64" or "System.UInt64" or "System.Void*";

    // An operand that is a constant, directly or through copies
    private const long MethodInfoSlotOffset = 0x50; // MethodInfo::slot (uint16), read for a generic interface method's dispatch

    internal static long? ImmediateOperand(Dictionary<LocalVariable, Instruction> definitions, IOperand operand) =>
        EvaluateConstant(definitions, operand, false, []);

    // Different instantiations may share a slot without naming the same MethodInfo.
    internal static long? SlotOfMethodInfo(Dictionary<LocalVariable, Instruction> definitions, IOperand info) =>
        EvaluateConstant(definitions, info, true, []);

    private static long? EvaluateConstant(Dictionary<LocalVariable, Instruction> definitions, IOperand operand,
        bool methodInfoSlot, HashSet<LocalVariable> active)
    {
        if (methodInfoSlot && operand is RuntimeMethodInfoAnalysisContext { RepresentedMethod: var represented })
        {
            while (represented is ConcreteGenericMethodAnalysisContext concrete)
                represented = concrete.BaseMethodContext;
            return represented.Definition?.slot is { } slot && slot != ushort.MaxValue ? slot : null;
        }

        if (!methodInfoSlot)
        {
            if (operand is Immediate immediate)
                return immediate.Value;
            if (operand is MemoryOperand { Index: null, Scale: 0, Addend: var slotOffset, Base: { } info } && slotOffset == RuntimeLayoutContract.Offset(LayoutApp(definitions), "MethodInfo.slot", MethodInfoSlotOffset))
                return EvaluateConstant(definitions, info, true, active);
        }

        if (operand is not LocalVariable local || !active.Add(local))
            return null;

        try
        {
            if (!definitions.TryGetValue(local, out var definition))
                return methodInfoSlot && local.Type is RuntimeMethodInfoAnalysisContext handle
                    ? EvaluateConstant(definitions, handle, true, active) : null;

            // A definition is stronger evidence than a type chosen on an earlier pass.
            if (definition is { OpCode: OpCode.Move, Operands: [_, var source] })
                return EvaluateConstant(definitions, source, methodInfoSlot, active);
            if (definition.OpCode != OpCode.Phi || definition.Operands.Count < 2)
                return null;

            long? agreed = null;
            for (var i = 1; i < definition.Operands.Count; i++)
            {
                var candidate = EvaluateConstant(definitions, definition.Operands[i], methodInfoSlot, active);
                if (candidate == null || agreed != null && candidate != agreed)
                    return null;
                agreed = candidate;
            }
            return agreed;
        }
        finally
        {
            // Track the active path, so repeated leaves in an acyclic Phi remain valid.
            active.Remove(local);
        }
    }

    // The leaves of a tree of Adds: locals that are not themselves sums, and immediates
    internal static List<IOperand>? FlattenSum(Dictionary<LocalVariable, Instruction> definitions, Instruction sum, int depth)
    {
        if (depth > 4 || sum is not { OpCode: OpCode.Add, Operands: [_, var left, var right] })
            return null;

        var terms = new List<IOperand>();
        foreach (var side in new[] { left, right })
        {
            switch (side)
            {
                case Immediate immediate:
                    terms.Add(immediate);
                    break;
                case LocalVariable local:
                    if (ChaseCopies(definitions, local) is { OpCode: OpCode.Add } nested && FlattenSum(definitions, nested, depth + 1) is { } inner)
                        terms.AddRange(inner);
                    else
                        terms.Add(local);
                    break;
                default:
                    return null;
            }
        }

        return terms;
    }

    internal static Instruction? Definition(Dictionary<LocalVariable, Instruction> definitions, LocalVariable local)
        => definitions.TryGetValue(local, out var definition) ? definition : null;

    internal static Instruction? ChaseCopies(Dictionary<LocalVariable, Instruction> definitions, LocalVariable local)
    {
        var visited = new HashSet<LocalVariable>();

        while (visited.Add(local))
        {
            if (Definition(definitions, local) is not { } definition)
                return null;

            if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] })
            {
                local = source;
                continue;
            }

            // a tail-merged slow-path block receives the interface/slot through a phi whose inputs all carry the
            // same constant: that constant's definition is the answer
            if (definition.OpCode == OpCode.Phi && UniformPhiInput(definitions, definition, visited) is { } uniform)
                return uniform;

            return definition;
        }

        return null;
    }

    private static Instruction? UniformPhiInput(Dictionary<LocalVariable, Instruction> definitions, Instruction phi, HashSet<LocalVariable> visited)
    {
        Instruction? representative = null;
        for (var i = 1; i < phi.Operands.Count; i++)
        {
            if (phi.Operands[i] is not LocalVariable input || !visited.Add(input))
                continue; // a self-reference through a loop adds nothing

            var chased = ChaseCopies(definitions, input);
            if (chased is not { OpCode: OpCode.Move, Operands: [_, TypeAnalysisContext or Immediate] })
                return null;

            if (representative == null)
                representative = chased;
            else if (!SameConstant(representative.Operands[1], chased.Operands[1]))
                return null;
        }

        return representative;
    }

    private static bool SameConstant(IOperand a, IOperand b) =>
        (a, b) switch
        {
            (Immediate x, Immediate y) => x.Value == y.Value,
            (RuntimeMethodInfoAnalysisContext x, RuntimeMethodInfoAnalysisContext y) => x.RequiresVirtualDispatch == y.RequiresVirtualDispatch
                && (!x.RequiresVirtualDispatch || ReferenceEquals(x.VirtualDispatchReceiver, y.VirtualDispatchReceiver))
                && MethodIdentity.Same(x.RepresentedMethod, y.RepresentedMethod),
            (TypeAnalysisContext x, TypeAnalysisContext y) => x.FullName == y.FullName,
            _ => false
        };

    internal static MethodAnalysisContext? ResolveInterfaceSlot(TypeAnalysisContext declaringInterface, int slot)
    {
        if (declaringInterface is GenericInstanceTypeAnalysisContext genericInstance)
        {
            var baseMethod = genericInstance.GenericType.Methods.FirstOrDefault(m => m.Definition?.slot == slot);
            return baseMethod == null ? null : new ConcreteGenericMethodAnalysisContext(baseMethod, genericInstance.GenericArguments, []);
        }

        return declaringInterface.Methods.FirstOrDefault(m => m.Definition?.slot == slot);
    }

    internal static void RewriteDispatch(MethodAnalysisContext method, Instruction dispatch, Block block, Match match, Dictionary<LocalVariable, Instruction> definitions)
    {
        var resolved = match.Resolved;
        var callingConventions = resolved.AppContext.InstructionSet.CallingConventionResolver;
        var isTailCall = dispatch.OpCode == OpCode.IndirectJump;

        // an IndirectJump's return register operand is a stale use rather than a return slot, so rebuild from scratch
        if (isTailCall)
        {
            var operands = new List<IOperand> { resolved };

            if (!resolved.IsVoid)
                operands.Add(new LocalVariable("interfaceTailCallResult", callingConventions?.ReturnRegister(resolved) ?? new Register(null, "rax")));

            operands.AddRange(dispatch.Operands.Skip(2));
            dispatch.SetOperands(operands);
        }
        else
        {
            if (resolved.IsVoid)
                dispatch.RemoveOperandAt(1);

            dispatch.SetOperand(0, resolved);
        }

        dispatch.OpCode = resolved.IsVoid ? OpCode.CallVoid : OpCode.Call;
        RawHfaArgumentRecovery.Remap(method, dispatch, resolved);

        // name [phi+8] as the hidden MethodInfo param, like ResolveVirtualCalls. A tail call's target
        // register doubles as an argument slot, so a stale [phi] load can turn up as an argument too,
        // and gets a placeholder so the VirtualInvokeData pointer still dies.
        var assembly = resolved.DeclaringType?.DeclaringAssembly ?? method.DeclaringType?.DeclaringAssembly;
        for (var i = 1; i < dispatch.Operands.Count; i++)
        {
            if (dispatch.Operands[i] is not LocalVariable argument
                || Definition(definitions, argument) is not { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Base: LocalVariable loadBase } load] }
                || !ReferenceEquals(Definition(definitions, loadBase), match.InvokeDataPhi))
                continue;

            if (load.Addend == 8 && assembly != null)
                dispatch.SetOperand(i, new RuntimeMethodInfoAnalysisContext(resolved, assembly));
            else if (load.Addend == 0)
                dispatch.SetOperand(i, new Immediate(0));
        }

        if (isTailCall)
        {
            var returnOperands = !method.IsVoid && !resolved.IsVoid
                ? new List<IOperand> { dispatch.Operands[1] }
                : [];

            block.AddInstruction(new Instruction(-1, OpCode.Return, returnOperands));
            block.CalculateBlockType();
        }
    }

    // Bailing here is fine, it just leaves the (already resolved) call with dead lookup around it
    private static bool TryExciseLookup(ISILControlFlowGraph cfg, Match match, Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homeBlock)
    {
        var merge = match.Merge;

        if (!homeBlock.TryGetValue(match.SlowCall, out var slowBlock))
            return false;

        // one scan per klass load: tail-merged code has several scans (heads) sharing one slow path and one merge
        var heads = match.LookupHeads ?? KlassLoadHeads(definitions, homeBlock, match.KlassLocal, []);
        if (heads.Count == 0 || heads.Contains(merge) || heads.Any(h => !cfg.Blocks.Contains(h)))
        {
            Logging.Logger.VerboseNewline($"interface lookup excision: no head block for klass {match.KlassLocal}", "IfaceDispatch");
            return false;
        }

        // A value merging at the dispatch may be decided between the klass load and the scans (which interface
        // method a tail-merged multi-slot dispatch calls, say): then the klass-load block is not a head that
        // determines it. Pushing the heads one block forward keeps that decision and retries.
        // The same goes for a klass load shared by two scans (helper.A(); helper.B(); or one on each arm of a
        // branch): the head then also branches to the other scan, and only the block that starts this scan can be
        // the head. Refining keeps just the successors on the way to this merge.
        for (var attempt = 0; ; attempt++)
        {
            var outcome = TryExciseFromHeads(cfg, match, heads, slowBlock, definitions, homeBlock);
            if (outcome == ExciseOutcome.Done)
                return true;
            if (attempt >= 1)
                return false;

            var towardsMerge = BlocksReaching(cfg, merge, heads);
            var refined = heads.SelectMany(h => h.Successors).Where(towardsMerge.Contains).Distinct().ToList();
            if (refined.Count == 0 || refined.Any(b => ReferenceEquals(b, merge) || ReferenceEquals(b, slowBlock) || ReferenceEquals(b, cfg.ExitBlock)))
                return false;
            heads = refined;
            Logging.Logger.VerboseNewline($"interface lookup excision: retrying with heads [{string.Join(",", heads.Select(h => h.ID))}]", "IfaceDispatch");
        }
    }

    // the blocks from which the merge is reached without passing a head (the merge's own predecessors backwards)
    private static HashSet<Block> BlocksReaching(ISILControlFlowGraph cfg, Block merge, List<Block> heads)
    {
        var reaching = new HashSet<Block>();
        var queue = new Queue<Block>(merge.Predecessors);
        while (queue.Count > 0 && reaching.Count <= 64)
        {
            var block = queue.Dequeue();
            if (heads.Contains(block) || ReferenceEquals(block, merge) || ReferenceEquals(block, cfg.EntryBlock) || !reaching.Add(block))
                continue;
            foreach (var predecessor in block.Predecessors)
                queue.Enqueue(predecessor);
        }
        return reaching;
    }

    private enum ExciseOutcome { Done, Failed, PhiRepairFailed }

    private static ExciseOutcome TryExciseFromHeads(ISILControlFlowGraph cfg, Match match, List<Block> heads, Block slowBlock, Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homeBlock)
    {
        var merge = match.Merge;

        if (!TryCollectRegion(cfg, heads, merge, out var region) || !region.Contains(slowBlock))
        {
            Logging.Logger.VerboseNewline($"interface lookup excision: region not closed (heads [{string.Join(",", heads.Select(h => h.ID))}], merge {merge.ID}, slow {slowBlock.ID}, region [{string.Join(",", region.Select(b => b.ID))}])", "IfaceDispatch");
            return ExciseOutcome.Failed;
        }

        if (!RegionIsSideEffectFree(region, match.SlowCall) || AnyValueEscapes(cfg, region, merge))
        {
            Logging.Logger.VerboseNewline($"interface lookup excision: region has side effects or escaping values (heads [{string.Join(",", heads.Select(h => h.ID))}])", "IfaceDispatch");
            return ExciseOutcome.Failed;
        }

        if (!RepairMergePhis(cfg, merge, region, heads, homeBlock, match.InvokeDataPhi, slowBlock, out var removable, out var headValues))
        {
            Logging.Logger.VerboseNewline($"interface lookup excision: merge phis not repairable (merge {merge.ID}, heads [{string.Join(",", heads.Select(h => h.ID))}])", "IfaceDispatch");
            return ExciseOutcome.PhiRepairFailed;
        }

        // every live phi must be rebuildable before anything is touched: one input per surviving predecessor
        foreach (var (phi, values) in headValues)
        {
            if (phi.Operands.Count != 1 + merge.Predecessors.Count
                || heads.Any(head => !values.ContainsKey(head) && !merge.Predecessors.Contains(head)))
            {
                Logging.Logger.VerboseNewline($"interface lookup excision: phi {phi} cannot be rebuilt for every head (merge {merge.ID})", "IfaceDispatch");
                return ExciseOutcome.PhiRepairFailed;
            }
        }

        foreach (var instruction in removable)
        {
            if (headValues.ContainsKey(instruction))
                continue; // live at the merge: rebuilt below instead of dropped

            instruction.OpCode = OpCode.Nop;
            instruction.SetOperands();
        }

        // the merge's predecessors become: the ones outside the region, then every head
        var keptPredecessors = merge.Predecessors.Where(p => !region.Contains(p) && !heads.Contains(p)).ToList();
        var keptIndices = keptPredecessors.Select(p => merge.Predecessors.IndexOf(p)).ToList();
        var newPredecessors = keptPredecessors.Concat(heads).ToList();

        foreach (var (phi, values) in headValues)
        {
            if (phi.OpCode != OpCode.Phi || phi.Operands.Count != 1 + merge.Predecessors.Count)
                continue; // already dropped as a dead phi chain

            var operands = new List<IOperand> { phi.Operands[0] };
            operands.AddRange(keptIndices.Select(i => phi.Operands[1 + i]));
            foreach (var head in heads)
                operands.Add(values.TryGetValue(head, out var value) ? value : phi.Operands[1 + merge.Predecessors.IndexOf(head)]);
            phi.SetOperands(operands);
        }

        foreach (var head in heads)
        {
            foreach (var successor in head.Successors)
                successor.Predecessors.Remove(head);
            head.Successors.Clear();
            head.Successors.Add(merge);

            var terminator = head.Instructions[^1];
            if (terminator.OpCode is OpCode.Jump or OpCode.ConditionalJump)
            {
                terminator.OpCode = OpCode.Jump;
                terminator.SetOperands(merge);
            }
            else
                head.AddInstruction(new Instruction(-1, OpCode.Jump, merge));

            head.CalculateBlockType();
        }

        merge.Predecessors.Clear();
        merge.Predecessors.AddRange(newPredecessors);

        foreach (var block in region)
        {
            foreach (var successor in block.Successors)
                successor.Predecessors.Remove(block);
            foreach (var predecessor in block.Predecessors)
                predecessor.Successors.Remove(block);

            block.Successors.Clear();
            block.Predecessors.Clear();
            cfg.Blocks.Remove(block);
        }

        return ExciseOutcome.Done;
    }

    // The blocks where the klass was loaded from the object: one, or one per scan when the loads merge in a phi
    internal static List<Block> KlassLoadHeads(Dictionary<LocalVariable, Instruction> definitions, Dictionary<Instruction, Block> homeBlock, LocalVariable klass, HashSet<LocalVariable> visited)
    {
        var heads = new List<Block>();
        if (!visited.Add(klass))
            return heads;

        switch (ChaseCopies(definitions, klass))
        {
            case { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable }] } load when homeBlock.TryGetValue(load, out var home):
                heads.Add(home);
                break;
            case { OpCode: OpCode.Phi } phi:
                for (var i = 1; i < phi.Operands.Count; i++)
                {
                    if (phi.Operands[i] is not LocalVariable input)
                        return [];
                    foreach (var head in KlassLoadHeads(definitions, homeBlock, input, visited))
                        if (!heads.Contains(head))
                            heads.Add(head);
                }
                break;
        }

        return heads;
    }

    // A merge phi is dead (only the lookup read it) or live; a live one needs, per head, the single value that
    // reaches the merge from that head through the region's copies and phis. Loop back-edges inside the region are
    // ignored: a value that depends on the scan's own iteration cannot be expressed and makes the repair fail.
    private static bool RepairMergePhis(ISILControlFlowGraph cfg, Block merge, HashSet<Block> region, List<Block> heads, Dictionary<Instruction, Block> homeBlock,
        Instruction invokeDataPhi, Block slowBlock, out List<Instruction> removable, out Dictionary<Instruction, Dictionary<Block, IOperand>> headValues)
    {
        headValues = new Dictionary<Instruction, Dictionary<Block, IOperand>>();
        if (!MergePhisAreDead(cfg, merge, region, homeBlock, invokeDataPhi, out removable, out var live))
            return false;

        if (live.Count == 0)
            return true;

        var regionDefs = new HashSet<LocalVariable>();
        foreach (var block in region)
            foreach (var instruction in block.Instructions)
                if (instruction.Destination is LocalVariable destination)
                    regionDefs.Add(destination);

        foreach (var head in heads)
        {
            // forward evaluation from this head over the region blocks it reaches, in an order that sees a block's
            // forward predecessors first
            var reachable = new HashSet<Block>();
            var stack = new Stack<Block>(head.Successors.Where(region.Contains));
            while (stack.Count > 0)
            {
                var block = stack.Pop();
                if (!reachable.Add(block))
                    continue;
                foreach (var successor in block.Successors.Where(region.Contains))
                    stack.Push(successor);
            }

            var environment = new Dictionary<Block, Dictionary<LocalVariable, IOperand>>();
            var pending = new List<Block>(reachable);
            var progress = true;
            while (pending.Count > 0 && progress)
            {
                progress = false;
                foreach (var block in pending.ToList())
                {
                    var forwardPredecessors = block.Predecessors.Where(p => ReferenceEquals(p, head) || reachable.Contains(p) && !ReachesBack(p, block, reachable)).ToList();
                    if (forwardPredecessors.Any(p => !ReferenceEquals(p, head) && !environment.ContainsKey(p)))
                        continue;

                    var values = new Dictionary<LocalVariable, IOperand>();
                    foreach (var p in forwardPredecessors.Where(p => !ReferenceEquals(p, head)))
                        foreach (var (local, value) in environment[p])
                            values.TryAdd(local, value);

                    foreach (var instruction in block.Instructions)
                    {
                        switch (instruction)
                        {
                            case { OpCode: OpCode.Move, Operands: [LocalVariable moved, var source] }:
                                values[moved] = ResolveValue(source, values, regionDefs) ?? moved;
                                break;
                            case { OpCode: OpCode.Phi, Operands: [LocalVariable phiDest, ..] } phi:
                                IOperand? chosen = null;
                                foreach (var p in forwardPredecessors)
                                {
                                    var index = block.Predecessors.IndexOf(p);
                                    if (index < 0 || 1 + index >= phi.Operands.Count)
                                        continue;
                                    var candidate = ResolveValue(phi.Operands[1 + index], ReferenceEquals(p, head) ? [] : environment[p], regionDefs);
                                    if (candidate == null || chosen != null && !SameOperand(chosen, candidate))
                                    {
                                        chosen = null;
                                        goto phiDone;
                                    }
                                    chosen = candidate;
                                }
                            phiDone:
                                values[phiDest] = chosen ?? phiDest;
                                break;
                        }
                    }

                    environment[block] = values;
                    pending.Remove(block);
                    progress = true;
                }
            }

            if (pending.Count > 0)
            {
                Logging.Logger.VerboseNewline($"phi repair: head {head.ID} left blocks unevaluated [{string.Join(",", pending.Select(b => b.ID))}] reachable [{string.Join(",", reachable.Select(b => b.ID))}]", "IfaceDispatch");
                return false;
            }

            foreach (var phi in live)
            {
                // The slow-path helper clobbers every caller-saved register, so a value merging in from the slow
                // block is what the helper call left behind (its slot argument, say), never something the program
                // reads: when the found path supplies a value, that is the one that survives.
                var foundPathPredecessors = merge.Predecessors.Where(p => (ReferenceEquals(p, head) || reachable.Contains(p)) && !ReferenceEquals(p, slowBlock)).ToList();
                IOperand? value = null;
                for (var i = 0; i < merge.Predecessors.Count; i++)
                {
                    var p = merge.Predecessors[i];
                    if (!(ReferenceEquals(p, head) || reachable.Contains(p)) || 1 + i >= phi.Operands.Count)
                        continue;
                    if (ReferenceEquals(p, slowBlock) && foundPathPredecessors.Count > 0
                        && phi.Destination is not LocalVariable { Register.Name: "GMKEY" })
                        continue;

                    var candidate = ResolveValue(phi.Operands[1 + i], ReferenceEquals(p, head) ? [] : environment[p], regionDefs);
                    if (candidate == null || value != null && !SameOperand(value, candidate))
                    {
                        Logging.Logger.VerboseNewline($"phi repair: head {head.ID} phi {phi}: input from {p.ID} = {phi.Operands[1 + i]} resolves to {candidate?.ToString() ?? "null"} (previous {value})", "IfaceDispatch");
                        return false;
                    }
                    value = candidate;
                }

                if (value == null)
                {
                    Logging.Logger.VerboseNewline($"phi repair: head {head.ID} phi {phi}: no region predecessor reachable", "IfaceDispatch");
                    return false;
                }

                if (!headValues.TryGetValue(phi, out var perHead))
                    headValues[phi] = perHead = new Dictionary<Block, IOperand>();
                perHead[head] = value;
            }
        }

        return true;
    }

    private static bool ReachesBack(Block from, Block to, HashSet<Block> within)
    {
        // a back edge: 'to' reaches 'from' inside the region (the scan loop)
        var seen = new HashSet<Block>();
        var stack = new Stack<Block>(to.Successors.Where(within.Contains));
        while (stack.Count > 0)
        {
            var block = stack.Pop();
            if (ReferenceEquals(block, from))
                return true;
            if (!seen.Add(block))
                continue;
            foreach (var successor in block.Successors.Where(within.Contains))
                stack.Push(successor);
        }
        return false;
    }

    // the value an operand stands for outside the region: itself when defined outside, else what the region computed it as
    private static IOperand? ResolveValue(IOperand operand, Dictionary<LocalVariable, IOperand> values, HashSet<LocalVariable> regionDefs)
    {
        if (operand is not LocalVariable local || !regionDefs.Contains(local))
            return operand;
        return values.TryGetValue(local, out var value) && !(value is LocalVariable resolved && regionDefs.Contains(resolved)) ? value : null;
    }

    private static bool SameOperand(IOperand a, IOperand b) => ReferenceEquals(a, b) || SameConstant(a, b);

    // The region has to be closed, so nothing else may enter or leave it
    private static bool TryCollectRegion(ISILControlFlowGraph cfg, List<Block> heads, Block merge, out HashSet<Block> region)
    {
        region = [];

        var queue = new Queue<Block>(merge.Predecessors);

        while (queue.Count > 0)
        {
            var block = queue.Dequeue();

            if (heads.Contains(block))
                continue;

            if (block == merge || block == cfg.EntryBlock || block == cfg.ExitBlock || region.Count > 64)
                return false;

            if (!region.Add(block))
                continue;

            foreach (var predecessor in block.Predecessors)
                queue.Enqueue(predecessor);
        }

        if (region.Count == 0)
            return false;

        var collected = region;
        foreach (var block in collected)
        {
            if (block.Predecessors.FirstOrDefault(p => !heads.Contains(p) && !collected.Contains(p)) is { } outsidePredecessor)
            {
                Logging.Logger.VerboseNewline($"interface lookup excision: block {block.ID} is entered from {outsidePredecessor.ID} outside the region", "IfaceDispatch");
                return false;
            }
            if (block.Successors.FirstOrDefault(s => s != merge && !collected.Contains(s)) is { } outsideSuccessor)
            {
                Logging.Logger.VerboseNewline($"interface lookup excision: block {block.ID} leaves the region for {outsideSuccessor.ID}", "IfaceDispatch");
                return false;
            }
        }

        // we rewrite the heads' terminators, so they can't branch anywhere else
        foreach (var head in heads)
            if (head.Successors.FirstOrDefault(s => s != merge && !collected.Contains(s)) is { } elsewhere)
                Logging.Logger.VerboseNewline($"interface lookup excision: head {head.ID} also branches to {elsewhere.ID}", "IfaceDispatch");
        return heads.All(head => head.Successors.All(s => s == merge || collected.Contains(s)));
    }

    private static bool RegionIsSideEffectFree(HashSet<Block> region, Instruction slowCall)
    {
        foreach (var block in region)
        {
            foreach (var instruction in block.Instructions)
            {
                if (ReferenceEquals(instruction, slowCall))
                    continue;

                var harmless = instruction.OpCode switch
                {
                    OpCode.Nop or OpCode.Jump or OpCode.ConditionalJump or OpCode.Phi => true,
                    OpCode.Move or OpCode.Convert or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.DivideUnsigned or OpCode.Modulo
                        or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.And or OpCode.Or or OpCode.Xor
                        or OpCode.Not or OpCode.Negate or OpCode.ReadCallResult
                        or (>= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual)
                        => instruction.Destination is LocalVariable,
                    _ => false,
                };

                if (!harmless)
                    return false;
            }
        }

        return true;
    }

    // Merge phis are exempt, their deadness gets checked separately
    private static bool AnyValueEscapes(ISILControlFlowGraph cfg, HashSet<Block> region, Block merge)
    {
        var regionDefs = new HashSet<LocalVariable>();
        foreach (var block in region)
            foreach (var instruction in block.Instructions)
                if (instruction.Destination is LocalVariable destination)
                    regionDefs.Add(destination);

        foreach (var block in cfg.Blocks)
        {
            if (region.Contains(block))
                continue;

            foreach (var instruction in block.Instructions)
            {
                if (instruction.OpCode == OpCode.Phi && block == merge)
                    continue;

                if (Uses(instruction, regionDefs))
                    return true;
            }
        }

        return false;
    }

    // They may only feed loads off the VirtualInvokeData pointer, which must themselves be dead
    private static bool MergePhisAreDead(ISILControlFlowGraph cfg, Block merge, HashSet<Block> region, Dictionary<Instruction, Block> homeBlock, Instruction? invokeDataPhi, out List<Instruction> removable, out List<Instruction> live)
    {
        removable = [];
        live = [];

        // uses inside the lookup region die with it, so only uses outside it keep a phi alive
        var useSites = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var block in cfg.Blocks)
        {
            if (region.Contains(block))
                continue;

            foreach (var instruction in block.Instructions)
            {
                foreach (var used in UsedLocals(instruction))
                {
                    if (!useSites.TryGetValue(used, out var sites))
                        useSites[used] = sites = [];
                    sites.Add(instruction);
                }
            }
        }

        foreach (var phi in merge.Instructions)
        {
            if (phi.OpCode != OpCode.Phi)
                continue;

            if (phi.Operands[0] is not LocalVariable phiDest)
                return false;

            foreach (var use in useSites.TryGetValue(phiDest, out var phiUses) ? phiUses : [])
            {
                // a loop-carried phi that nothing but other dead phis read dies with the lookup as well
                if (use.OpCode == OpCode.Phi && OnlyDeadPhiUses(use, useSites, [], removable))
                    continue;

                // a loaded value whose only readers are dead phi chains (a stale register merging downstream) or the
                // surplus raw argument registers of an already resolved call is dead too
                if (use is { OpCode: OpCode.Move, Operands: [LocalVariable loadedValue, MemoryOperand] }
                    && useSites.TryGetValue(loadedValue, out var valueUses) && valueUses.Count > 0
                    && AllDeadPhiReaders(valueUses.Where(u => IsRealUse(u, loadedValue)).ToList(), useSites, removable))
                {
                    removable.Add(use);
                    continue;
                }

                // The dispatch is a direct call by now, so a value loaded off the invoke data ([entry] the method pointer,
                // [entry + 8] its MethodInfo) has no reader left that means anything: IL2CPP passes these to the callee and
                // nowhere else, so whatever still reads the local (a landing pad's selector compare, a stale argument
                // register, a cleanup helper's argument) is reading a dead register. Those reads take 0 instead.
                if (ReferenceEquals(phi, invokeDataPhi) && use is { OpCode: OpCode.Move, Operands: [LocalVariable staleLoaded, MemoryOperand { Index: null, Scale: 0, Addend: 0 or 8 }] }
                    && useSites.TryGetValue(staleLoaded, out var staleUses) && staleUses.Count > 0 && !staleUses.Any(u => u.OpCode == OpCode.IndirectCall || u.OpCode == OpCode.IndirectJump))
                {
                    foreach (var stale in staleUses)
                        for (var i = 0; i < stale.Operands.Count; i++)
                            if (ReferenceEquals(stale.Operands[i], staleLoaded) && !(i == 0 && stale.Destination is LocalVariable d && ReferenceEquals(d, staleLoaded)))
                                stale.SetOperand(i, new Immediate(0));
                    Logging.Logger.VerboseNewline($"interface lookup excision: stale reads of {staleLoaded} ({staleUses.Count}) zeroed", "IfaceDispatch");
                    removable.Add(use);
                    continue;
                }

                if (use is not { OpCode: OpCode.Move, Operands: [LocalVariable loaded, MemoryOperand] }
                    || (useSites.TryGetValue(loaded, out var loadUses) && loadUses.Any(u => IsRealUse(u, loaded))))
                {
                    // the lookup's own result must be dead by now (the dispatch was rewritten): anything else reading it is a
                    // dispatch this pass did not understand
                    if (ReferenceEquals(phi, invokeDataPhi))
                    {
                        Logging.Logger.VerboseNewline($"interface lookup excision: invoke data {phi} still read by {use}; loaded value uses: [{(use is { Operands: [LocalVariable l3, ..] } && useSites.TryGetValue(l3, out var u3) ? string.Join(" | ", u3) : "")}]", "IfaceDispatch");
                        return false;
                    }

                    // a live value merging here: the excision must supply it per head instead
                    live.Add(phi);
                    goto nextPhi;
                }

                removable.Add(use);
            }

            removable.Add(phi);
        nextPhi:;
        }

        return true;
    }

    private static bool AllDeadPhiReaders(List<Instruction> readers, Dictionary<LocalVariable, List<Instruction>> useSites, List<Instruction> removable)
    {
        foreach (var reader in readers)
        {
            if (reader.OpCode != OpCode.Phi)
                return false;

            // a pointer merging into an integer/bool register (the other scan's loop counter sharing the register):
            // that path never reads it as a pointer, so the merge input is garbage rather than a use
            if (reader.Operands[0] is LocalVariable { Type: { } mergedType } && IsIntegral(mergedType))
            {
                for (var i = 1; i < reader.Operands.Count; i++)
                    if (reader.Operands[i] is LocalVariable input && readers.Count > 0 && useSites.TryGetValue(input, out var inputUses) && inputUses.Contains(reader)
                        && input.Type is not { } || reader.Operands[i] is LocalVariable { Type: RuntimeMethodInfoAnalysisContext })
                        reader.SetOperand(i, new Immediate(0));
                continue;
            }

            if (!OnlyDeadPhiUses(reader, useSites, [], removable))
                return false;
        }
        return true;
    }

    private static bool IsIntegral(TypeAnalysisContext type) =>
        type.FullName is "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.Boolean" or "System.Int16" or "System.UInt16" or "System.Byte" or "System.SByte";

    // A resolved managed call was lifted with every argument register; operands past what the callee takes are
    // stale reads that the argument trimmer drops later, not uses
    // arguments a named runtime helper takes; a call lifted with every register reads nothing past them
    private static readonly Dictionary<string, int> HelperArity = new()
    {
        ["il2cpp_class_is_assignable_from"] = 2, ["il2cpp_codegen_initialize_runtime_metadata_inline"] = 1, ["il2cpp_codegen_initialize_runtime_metadata"] = 1,
        ["il2cpp_codegen_get_interface_invoke_data"] = 3, ["il2cpp_codegen_get_thread_static_data"] = 1, ["il2cpp_codegen_class_init_inline"] = 1,
        ["il2cpp::vm::Class::Init"] = 1, ["il2cpp_array_new_full"] = 3, ["il2cpp_array_new_specific"] = 2, ["memcpy"] = 3, ["memmove"] = 3, ["memset"] = 3,
        ["modf"] = 2, ["modff"] = 2, ["__cxa_throw"] = 3, ["__cxa_allocate_exception"] = 1, ["__cxa_begin_catch"] = 1, ["__cxa_end_catch"] = 0,
        ["il2cpp_codegen_get_type"] = 4, ["il2cpp_codegen_raise_exception"] = 1, ["il2cpp_vm_exception_raise"] = 1,
    };

    private static bool IsRealUse(Instruction use, LocalVariable local)
    {
        // a MethodInfo pointer compared with a small constant is the exception selector's compare on a path the
        // register merely passes through (a throw lowered to a branch into the catch block), never a real read
        if (use is { OpCode: >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual, Operands: [_, LocalVariable comparedLocal, Immediate { Value: >= 0 and < 16 }] }
            && ReferenceEquals(comparedLocal, local))
            return false;

        if (use.IsCall && use.Operands[0] is Immediate helperTarget && local.Register.Name.Length > 0)
        {
            // a runtime helper of known arity: only its real arguments are reads
            var app = local.Type?.AppContext ?? use.Operands.OfType<LocalVariable>().Select(l => l.Type?.AppContext).FirstOrDefault(a => a != null);
            if (app != null && Utils.Arm64SymbolTable.GetOrCreate(app).TryGetName(helperTarget.UnsignedValue) is { } helperName)
            {
                var bare = helperName;
                foreach (var prefix in new[] { "thunk(", "wrapper(" })
                    if (bare.StartsWith(prefix, StringComparison.Ordinal) && bare.EndsWith(')'))
                        bare = bare[prefix.Length..^1];
                if (bare.EndsWith("@plt", StringComparison.Ordinal))
                    bare = bare[..^4];
                if (HelperArity.TryGetValue(bare, out var arity))
                {
                    var helperMeaningful = (use.OpCode == OpCode.CallVoid ? 1 : 2) + arity;
                    for (var i = 0; i < use.Operands.Count && i < helperMeaningful; i++)
                        if (ReferenceEquals(use.Operands[i], local))
                            return true;
                    return false;
                }
            }
        }

        if (!use.IsCall || use.Operands[0] is not MethodAnalysisContext callee)
            return true;

        // the hidden MethodInfo only matters to generic (shared) code; other callees ignore whatever sits in that register
        var needsMethodInfo = callee is ConcreteGenericMethodAnalysisContext || callee.GenericParameters.Count > 0 || callee.DeclaringType?.GenericParameters.Count > 0;
        var meaningful = (use.OpCode == OpCode.CallVoid ? 1 : 2) + (callee.IsStatic ? 0 : 1) + callee.Parameters.Count + (needsMethodInfo ? 1 : 0);
        for (var i = 0; i < use.Operands.Count && i < meaningful; i++)
            if (ReferenceEquals(use.Operands[i], local))
                return true;
        return false;
    }

    private static bool OnlyDeadPhiUses(Instruction phi, Dictionary<LocalVariable, List<Instruction>> useSites, HashSet<Instruction> visited, List<Instruction> removable)
    {
        if (!visited.Add(phi))
            return true; // a cycle of phis feeding each other

        if (phi.Operands[0] is not LocalVariable dest)
            return false;

        foreach (var use in useSites.TryGetValue(dest, out var uses) ? uses : [])
        {
            if (!IsRealUse(use, dest))
                continue;
            if (use.OpCode != OpCode.Phi)
            {
                Logging.Logger.VerboseNewline($"phi chain: {phi} is really used by {use}", "IfaceDispatch");
                return false;
            }
            if (!OnlyDeadPhiUses(use, useSites, visited, removable))
                return false;
        }

        removable.Add(phi);
        return true;
    }

    private static bool Uses(Instruction instruction, HashSet<LocalVariable> candidates)
        => UsedLocals(instruction).Any(candidates.Contains);

    private static IEnumerable<LocalVariable> UsedLocals(Instruction instruction)
    {
        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            if (ReferenceEquals(instruction.Operands[i], instruction.Destination))
                continue;

            switch (instruction.Operands[i])
            {
                case LocalVariable local:
                    yield return local;
                    break;
                case AddressOf { Target: LocalVariable addressed }:
                    yield return addressed;
                    break;
                case MemoryOperand memory:
                    if (memory.Base is LocalVariable baseLocal)
                        yield return baseLocal;
                    if (memory.Index is LocalVariable indexLocal)
                        yield return indexLocal;
                    break;
            }
        }
    }
}
