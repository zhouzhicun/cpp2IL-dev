using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Expose complete frame-to-frame aggregate copies before SSA versions their writes.</summary>
internal static class FrameStructCopyRecovery
{
    private sealed record Copy(Block Block, Instruction Instruction, Register Destination, Register Source, long Size,
        Register? Result, Instruction? SourceTake);

    public static bool Run(MethodAnalysisContext method) => Run(method, address => Arm64ImportResolver.GetImportName(method.AppContext, address));

    internal static bool Run(MethodAnalysisContext method, System.Func<ulong, string?> importName)
    {
        var cfg = method.ControlFlowGraph!;
        var changed = FrameAggregateCopyRecovery.Run(method);
        var sizes = new Dictionary<string, long>();
        var conflicts = new HashSet<string>();
        bool AddSize(Register slot, long size)
        {
            if (sizes.TryGetValue(slot.Name, out var previous))
            {
                if (previous != size) conflicts.Add(slot.Name);
                return false;
            }
            sizes[slot.Name] = size;
            return true;
        }
        foreach (var instruction in cfg.Instructions)
            if (instruction is { AggregateStoreSize: > 16, OpCode: OpCode.Move, Operands: [Register slot, _] } && IsFrameSlot(slot))
                AddSize(slot, instruction.AggregateStoreSize);
        if (sizes.Count == 0) return changed;

        var copies = new List<Copy>();
        foreach (var block in cfg.Blocks)
        {
            // Only accept argument setup visible in the same block. Unknown incoming addresses stay untouched.
            var values = new Dictionary<string, IOperand>();
            var addressOrigins = new Dictionary<string, Instruction>();
            IOperand Resolve(IOperand operand) => operand is Register r && values.TryGetValue(r.Name, out var value) ? value : operand;
            foreach (var instruction in block.Instructions)
            {
                if (instruction.IsCall)
                {
                    var first = instruction.OpCode == OpCode.Call ? 2 : 1;
                    if (instruction.Operands.Count > first + 2 && instruction.Operands[0] is Immediate target
                        && importName(target.UnsignedValue) is ("memcpy" or "memmove" or "__memcpy_chk") and var import
                        && Resolve(instruction.Operands[first]) is AddressOf { Target: Register destination }
                        && Resolve(instruction.Operands[first + 1]) is AddressOf { Target: Register source }
                        && Resolve(instruction.Operands[first + 2]) is Immediate { Value: > 16 } length
                        && StructRegionCopyRecovery.CapacityAllows(instruction, import, length.Value, Resolve)
                        && IsFrameSlot(destination) && IsFrameSlot(source))
                        copies.Add(new Copy(block, instruction, destination, source, length.Value,
                            instruction.Destination is Register result ? result : null,
                            instruction.Operands[first + 1] is Register sourcePointer
                                ? addressOrigins.GetValueOrDefault(sourcePointer.Name) : null));
                    values.Clear();
                    addressOrigins.Clear();
                    continue;
                }
                if (instruction.Destination is not Register defined) continue;
                if (instruction is { OpCode: OpCode.Move, Operands: [_, var rhs] } && Resolve(rhs) is { } resolved
                    && (resolved is Immediate || resolved is AddressOf && StructRegionCopyRecovery.FullWidthPointerMove(instruction)))
                {
                    var origin = rhs is AddressOf ? instruction
                        : rhs is Register copiedPointer ? addressOrigins.GetValueOrDefault(copiedPointer.Name) : null;
                    values[defined.Name] = resolved;
                    if (origin != null && resolved is AddressOf) addressOrigins[defined.Name] = origin;
                    else addressOrigins.Remove(defined.Name);
                }
                else { values.Remove(defined.Name); addressOrigins.Remove(defined.Name); }
            }
        }
        bool added;
        do
        {
            added = false;
            foreach (var copy in copies)
                if (sizes.TryGetValue(copy.Source.Name, out var size) && size == copy.Size && !conflicts.Contains(copy.Source.Name))
                    added |= AddSize(copy.Destination, size);
        } while (added);

        do
        {
            added = false;
            foreach (var copy in copies)
                if (conflicts.Contains(copy.Source.Name)) added |= conflicts.Add(copy.Destination.Name);
        } while (added);

        var recovered = new List<Copy>();
        foreach (var copy in copies)
        {
            if (!sizes.TryGetValue(copy.Source.Name, out var size) || size != copy.Size
                || conflicts.Contains(copy.Source.Name) || conflicts.Contains(copy.Destination.Name)) continue;
            copy.Instruction.OpCode = OpCode.Move;
            copy.Instruction.SetOperands(copy.Destination, copy.Source);
            copy.Instruction.AggregateStoreSize = size;
            recovered.Add(copy);
            if (copy.Result is { } result)
            {
                // memcpy/memmove return their destination address, even when a later instruction reuses X0.
                var returned = new Instruction(-1, OpCode.Move, result, new AddressOf(copy.Destination));
                copy.Block.Instructions.Insert(copy.Block.Instructions.IndexOf(copy.Instruction) + 1, returned);
            }
            changed = true;
        }
        if (changed)
        {
            FramePointerDereference.Run(method);
            var nonClobbering = method.GetExtraData<HashSet<Instruction>>(FramePointerDereference.NonClobberingTakesKey);
            var names = cfg.Instructions.SelectMany(i => i.Operands).OfType<Register>().Select(r => r.Name).ToHashSet();
            var sequence = 0;
            foreach (var copy in recovered)
            {
                if (copy.SourceTake is not { } take || nonClobbering?.Contains(take) == true
                    || !CanCaptureBeforeTake(copy, take)) continue;
                string name;
                do name = "FRAME_COPY_SOURCE_" + sequence++; while (!names.Add(name));
                var snapshot = new Register(null, name);
                // Address setup is not a write. A later real/unknown pointer consumer may
                // still require a new frame SSA version, but it cannot change this already
                // captured value. Only move the read across the proved pure setup interval.
                copy.Block.Instructions.Insert(copy.Block.Instructions.IndexOf(take),
                    new Instruction(-1, OpCode.Move, snapshot, copy.Source)
                    { Address = take.Address, AggregateStoreSize = copy.Size });
                copy.Instruction.SetOperand(1, snapshot);
            }
        }
        return changed;
    }

    private static bool CanCaptureBeforeTake(Copy copy, Instruction take)
    {
        if (take is not { OpCode: OpCode.Move, NativeMemoryAccess: null, MemoryAccessSize: 0,
                NativeMemoryLane: null, ImplicitDefinition: null,
                Operands: [Register pointer, AddressOf { Target: Register source }] }
            || IsFrameSlot(pointer) || source.Name != copy.Source.Name
            || !StructRegionCopyRecovery.FullWidthPointerMove(take)) return false;
        var start = copy.Block.Instructions.IndexOf(take);
        var end = copy.Block.Instructions.IndexOf(copy.Instruction);
        if (start < 0 || end <= start) return false;
        for (var index = start + 1; index < end; index++)
        {
            var instruction = copy.Block.Instructions[index];
            if (instruction.ImplicitDefinition != null || instruction.NativeMemoryAccess != null
                || instruction.NativeMemoryLane != null || instruction.MemoryAccessSize != 0
                || instruction.AggregateStoreSize != 0 || instruction.ResolvedCallName != null) return false;
            if (instruction is { OpCode: OpCode.Nop, Operands.Count: 0 }) continue;
            if (instruction is not { OpCode: OpCode.Move, Operands: [Register destination, var value] }
                || IsFrameSlot(destination)
                || value is not (Register or Immediate or AddressOf { Target: Register })) return false;
        }
        return true;
    }

    private static bool IsFrameSlot(Register register) => register.Name.StartsWith("stack_", System.StringComparison.Ordinal);
}
