using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// <c>p = &amp;stack[k]; ... [p + d]</c> is <c>stack[k + d]</c>. An outlined callee receives the address of a context
/// struct the caller built on its frame (the pointers to its locals, an exception slot) and reads the members through
/// that pointer; once the callee is inlined, the pointer is a frame address and every access through it names a frame
/// slot of the caller. Resolved before SSA so the slots take part in the frame's ordinary versioning (a store through
/// the pointer and a later direct read of the slot are the same variable). Forward dataflow over the graph, joined by
/// agreement at merges; a call clobbers the caller-saved registers.
/// </summary>
public static class FramePointerDereference
{
    /// <summary>Address-take instructions (Move/Add of &amp;slot) whose address never escapes the frame-pointer web: SSA need not treat them as writes of the slot.</summary>
    public const string NonClobberingTakesKey = "NonClobberingAddressTakes";
    internal const string CallFrameValueArgumentKey = "CallFrameValueArgument";
    internal const string CallFrameReceiverKey = "CallFrameReceiver";
    internal const string CallFrameAddressesKey = "CallFrameAddresses";
    internal const string OpaqueFrameAddressesKey = "OpaqueFrameAddresses";

    // slots whose address reaches a call, an unresolved memory access or any other consumer than the web itself
    [ThreadStatic] private static HashSet<long>? _escaping;
    [ThreadStatic] private static HashSet<long>? _opaqueAddresses;
    [ThreadStatic] private static Dictionary<(Instruction, int), long>? _callAddresses;

    public static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var entryAlignment = method.AppContext.InstructionSet.CallingConventionResolver?.EntryStackPointerAlignment ?? 1;
        method.PutExtraData(CallFrameAddressesKey, new Dictionary<(Instruction, int), long>());
        method.PutExtraData(OpaqueFrameAddressesKey, new HashSet<long>());
        // after stack analysis a frame slot is a register named stack_<hex offset>, and &slot is AddressOf of it
        if (!cfg.Instructions.Any(i => i.Operands.Any(o => o is AddressOf { Target: Register slot } && SlotOffset(slot) != null)))
            return false;

        var inStates = new Dictionary<Block, Dictionary<string, long>>();
        var ambiguousAddresses = new HashSet<long>();
        var worklist = new Queue<Block>();
        inStates[cfg.EntryBlock] = new Dictionary<string, long>();
        worklist.Enqueue(cfg.EntryBlock);

        // fixed point on the in-states, then one rewriting pass with the final states
        while (worklist.Count > 0)
        {
            var block = worklist.Dequeue();
            var outState = Transfer(block, new Dictionary<string, long>(inStates[block]), entryAlignment, rewrite: false);
            foreach (var successor in block.Successors)
            {
                if (!inStates.TryGetValue(successor, out var existing))
                {
                    inStates[successor] = new Dictionary<string, long>(outState);
                    worklist.Enqueue(successor);
                    continue;
                }

                // The must-alias state drops disagreeing pointers at merges. Their possible frame
                // origins still matter: a later untracked consumer could access either region.
                foreach (var (key, offset) in existing)
                    if (!outState.TryGetValue(key, out var other) || other != offset) ambiguousAddresses.Add(offset);
                foreach (var (key, offset) in outState)
                    if (!existing.TryGetValue(key, out var other) || other != offset) ambiguousAddresses.Add(offset);
                var joined = existing.Where(kv => outState.TryGetValue(kv.Key, out var other) && other == kv.Value).ToDictionary(kv => kv.Key, kv => kv.Value);
                if (joined.Count != existing.Count)
                {
                    inStates[successor] = joined;
                    worklist.Enqueue(successor);
                }
            }
        }

        _escaping = [];
        _opaqueAddresses = ambiguousAddresses;
        _callAddresses = [];
        var callFrameArguments = new Dictionary<Instruction, long>();
        var callFrameReceivers = new Dictionary<Instruction, long>();
        var changed = false;
        foreach (var block in cfg.Blocks)
            if (inStates.TryGetValue(block, out var state))
                changed |= Rewrote(block, state, entryAlignment, callFrameArguments, callFrameReceivers);

        var nonClobbering = new HashSet<Instruction>();
        foreach (var instruction in cfg.Instructions)
        {
            var taken = instruction switch
            {
                { OpCode: OpCode.Move, Operands: [Register, AddressOf { Target: Register slot }] } => SlotOffset(slot),
                { OpCode: OpCode.Add, Operands: [Register, AddressOf { Target: Register slot }, Immediate] } => SlotOffset(slot),
                _ => null
            };
            if (taken is { } offset && !_escaping.Contains(offset))
                nonClobbering.Add(instruction);
        }
        method.PutExtraData(NonClobberingTakesKey, nonClobbering);
        method.PutExtraData(CallFrameValueArgumentKey, callFrameArguments);
        method.PutExtraData(CallFrameReceiverKey, callFrameReceivers);
        method.PutExtraData(CallFrameAddressesKey, _callAddresses);
        method.PutExtraData(OpaqueFrameAddressesKey, _opaqueAddresses);
        _escaping = null;
        _opaqueAddresses = null;
        _callAddresses = null;

        if (changed)
            Logging.Logger.VerboseNewline($"frame pointer dereference in {method.FullName}: accesses through &stack rewritten to slots", "FramePtr");
        return changed;
    }

    private static bool Rewrote(Block block, Dictionary<string, long> inState, int entryAlignment, Dictionary<Instruction, long> callFrameArguments, Dictionary<Instruction, long> callFrameReceivers)
    {
        static int UnresolvedCount(Block b) => b.Instructions.Sum(i => i.Operands.Count(o => o is MemoryOperand or AddressOf { Target: MemoryOperand })
            + (i.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Or ? 1 : 0));
        var before = UnresolvedCount(block);
        Transfer(block, new Dictionary<string, long>(inState), entryAlignment, rewrite: true, callFrameArguments, callFrameReceivers);
        var after = UnresolvedCount(block);
        return after != before;
    }

    private static Dictionary<string, long> Transfer(Block block, Dictionary<string, long> state, int entryAlignment, bool rewrite, Dictionary<Instruction, long>? callFrameArguments = null, Dictionary<Instruction, long>? callFrameReceivers = null)
    {
        foreach (var instruction in block.Instructions)
        {
            var frameAddress = FrameAddressCanonicalization.Offset(instruction, state, slot =>
                SlotOffset(slot) is { } offset && !IsPseudoSlot(offset) ? offset : null, entryAlignment);
            if (rewrite && frameAddress is { } completeOffset && !IsPseudoSlot(completeOffset))
            {
                var addressDestination = instruction.Operands[0];
                instruction.OpCode = OpCode.Move;
                instruction.SetOperands(addressDestination, new AddressOf(SlotRegister(completeOffset)));
            }
            if (rewrite)
            {
                for (var i = 0; i < instruction.Operands.Count; i++)
                {
                    switch (instruction.Operands[i])
                    {
                        case MemoryOperand { Index: null, Base: Register baseRegister } memory when state.TryGetValue(Key(baseRegister), out var slot):
                            instruction.SetOperand(i, SlotRegister(slot + memory.Addend));
                            break;
                        case AddressOf { Target: MemoryOperand { Index: null, Base: Register addressedBase } addressed } when state.TryGetValue(Key(addressedBase), out var addressedSlot):
                            instruction.SetOperand(i, new AddressOf(SlotRegister(addressedSlot + addressed.Addend)));
                            break;
                    }
                }
            }

            if (rewrite)
                NoteEscapes(instruction, state, entryAlignment);

            if (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall)
            {
                var first = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
                if (callFrameReceivers != null && instruction.Operands.Count > first)
                {
                    if (instruction.Operands[first] is Register receiver && state.TryGetValue(Key(receiver), out var receiverOffset))
                        callFrameReceivers[instruction] = receiverOffset;
                    else if (instruction.Operands[first] is AddressOf { Target: Register receiverSlot } && SlotOffset(receiverSlot) is { } directOffset)
                        callFrameReceivers[instruction] = directOffset;
                }
                if (callFrameArguments != null && state.TryGetValue("X1", out var argumentOffset))
                    callFrameArguments[instruction] = argumentOffset;
                foreach (var key in state.Keys.Where(IsCallerSaved).ToList())
                    state.Remove(key);
            }

            if (instruction.Destination is not Register destination)
                continue;

            var destinationKey = Key(destination);
            switch (instruction)
            {
                // (the X0:X1 pair-return buffer is a pseudo slot at 0x10000+ that the pair-return recovery reads by shape)
                case { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: Register addressedSlot }] } when SlotOffset(addressedSlot) is { } slotOffset && !IsPseudoSlot(slotOffset) && destinationKey != "PAIRBUF":
                    state[destinationKey] = slotOffset;
                    break;
                // a register copy, or a load of a slot that holds a frame address (the caller stored &local into the
                // context struct the inlined callee reads back): the destination holds that address now
                case { OpCode: OpCode.Move, Operands: [_, Register source] } when state.TryGetValue(Key(source), out var copied):
                    state[destinationKey] = copied;
                    break;
                case { OpCode: OpCode.Add or OpCode.Subtract or OpCode.Or } when frameAddress is { } offset && !IsPseudoSlot(offset):
                    state[destinationKey] = offset;
                    break;
                default:
                    state.Remove(destinationKey);
                    break;
            }
        }

        return state;
    }

    private static string Key(Register register) => register.Name;

    // frame offsets at or beyond 0x8000 are the lifter's pseudo slots (pair-return buffers), not the real frame
    private static bool IsPseudoSlot(long offset) => offset >= 0x8000 || offset <= -0x8000;

    // A frame address escapes when something other than the web consumes it: a call argument (the callee may write
    // through it, and through any address stored in the struct it points at), an unresolved memory operand, or any
    // operand position that is not a tracked copy/sum/store. Escaping slots keep SSA's "the callee may have
    // assigned it" treatment; the rest do not.
    private static void NoteEscapes(Instruction instruction, Dictionary<string, long> state, int entryAlignment)
    {
        var escaping = _escaping!;
        var isCall = instruction.IsCall || instruction.OpCode == OpCode.IndirectCall;
        var tracked = instruction.OpCode is OpCode.Move or OpCode.Add or OpCode.Subtract && !isCall;

        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            var destinationPosition = instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
            if (i == destinationPosition && instruction.Destination != null && Equals(instruction.Operands[i], instruction.Destination))
                continue;

            long? address = instruction.Operands[i] switch
            {
                Register register when state.TryGetValue(Key(register), out var held) => held,
                AddressOf { Target: Register slot } => SlotOffset(slot),
                MemoryOperand { Index: not null, Base: Register indexedBase } when state.TryGetValue(Key(indexedBase), out var indexed) => indexed,
                _ => null
            };
            if (address is not { } escaped)
                continue;

            if (isCall) _callAddresses![(instruction, i)] = escaped;
            else if (!(instruction.OpCode == OpCode.Move && instruction.Destination is Register copiedTo && SlotOffset(copiedTo) == null)
                && !(instruction.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Or
                    && FrameAddressCanonicalization.Offset(instruction, state, SlotOffset, entryAlignment) != null))
                _opaqueAddresses!.Add(escaped);

            if (tracked && instruction.Operands[i] is not MemoryOperand)
                continue; // a copy, a sum with an immediate, a store into a slot: still inside the web

            escaping.Add(escaped);
            if (isCall)
            {
                // the struct at that address is handed over too: every frame address stored in it escapes with it
                foreach (var (key, held) in state)
                    if (SlotOffsetOfKey(key) is { } slot && slot >= escaped && slot < escaped + 64)
                        escaping.Add(held);
            }
        }
    }

    private static long? SlotOffsetOfKey(string key) => SlotOffset(new Register(null, key));

    private static Register SlotRegister(long offset) => new(null, offset < 0 ? $"stack_-{-offset:X}" : $"stack_{offset:X}");

    private static long? SlotOffset(Register register)
    {
        var name = register.Name;
        if (name == null || !name.StartsWith("stack_", StringComparison.Ordinal))
            return null;
        var text = name["stack_".Length..];
        var negative = text.StartsWith('-');
        if (negative)
            text = text[1..];
        if (!long.TryParse(text, System.Globalization.NumberStyles.HexNumber, null, out var value))
            return null;
        return negative ? -value : value;
    }

    // X0..X17 (and the intra-procedure-call scratch registers) do not survive a call
    private static bool IsCallerSaved(string name) =>
        name.Length >= 2 && name[0] == 'X' && int.TryParse(name.AsSpan(1), out var number) && number <= 17;
}
