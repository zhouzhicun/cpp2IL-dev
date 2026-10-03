using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>A boxed scalar is read by value from its own SSA store, independently of earlier uses of the frame address.</summary>
internal static class BoxValueRecovery
{
    public static bool Run(MethodAnalysisContext method)
    {
        var context = new MatchContext(method);
        var changed = false;
        foreach (var instruction in context.Cfg.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Box, Operands: [_, TypeAnalysisContext type, AddressOf { Target: LocalVariable slot }] }) continue;
            if (context.MultiplyDefined.Contains(slot) || !context.Definitions.TryGetValue(slot, out var store)
                || store.OpCode != OpCode.Move || !context.Dominates(store, instruction)) continue;
            IOperand value = slot;
            var seen = new HashSet<LocalVariable>();
            var use = instruction;
            while (value is LocalVariable local && seen.Add(local) && !context.MultiplyDefined.Contains(local)
                && context.Definitions.TryGetValue(local, out var definition) && context.Dominates(definition, use)
                && (ReferenceEquals(definition, store) || definition.MemoryAccessSize == 0)
                && definition is { OpCode: OpCode.Move, Operands: [_, var source] })
            { value = source; use = definition; }
            if (!StableSources(seen, context)) continue;
            if (value is LocalVariable produced && context.Definitions.TryGetValue(produced, out var producer)
                && !context.Dominates(producer, use)) continue;
            var size = TypeSizes.SizeAndAlignment(type, method.AppContext.Binary.PointerSizeBytes)?.Size ?? 0;
            if (value is Immediate immediate)
            {
                // A native store proves which low bytes were captured, independently of the frame's old type.
                if (!ScalarMemoryRecovery.IsScalar(type) || size is not (1 or 2 or 4 or 8)
                    || store.MemoryAccessSize != size || FrameSlots.OffsetOf(slot) == null
                    || store.NativeMemoryAccess is { } access && access.ByteCount != size
                    || !FrameUnmodified(slot, store, instruction, size, context)) continue;
                var scalar = type.IsEnumType ? type.Fields.FirstOrDefault(f => !f.IsStatic)?.FieldType : type;
                if (scalar == null) continue;
                // Narrow signed values and UInt32's high bit use I4; floating values retain their bits.
                value = TruncateConstant(scalar, immediate, size);
            }
            else if (value is not LocalVariable { Type: { } actual } || actual.FullName != type.FullName
                     || store.MemoryAccessSize != 0 && store.MemoryAccessSize != size
                     || size > 0 && !FrameUnmodified(slot, store, instruction, size, context)) continue;
            instruction.SetOperand(2, value);
            context.Rewrote(instruction);
            changed = true;
        }
        return changed;
    }

    internal static Immediate TruncateConstant(TypeAnalysisContext scalar, Immediate immediate, long size) => new(scalar.FullName switch
    {
        "System.SByte" => unchecked((sbyte)immediate.Value),
        "System.Int16" => unchecked((short)immediate.Value),
        _ when size == 1 => unchecked((byte)immediate.Value),
        _ when size == 2 => unchecked((ushort)immediate.Value),
        _ when size == 4 => unchecked((int)immediate.Value),
        _ => immediate.Value,
    });

    private static bool StableSources(HashSet<LocalVariable> locals, MatchContext context)
    {
        foreach (var local in locals)
        {
            if (context.MultiplyDefined.Contains(local)) return false;
            foreach (var reader in context.DistinctReaders(local))
            {
                if (reader.Destination is FieldReference { Local: { } owner } && ReferenceEquals(owner, local)) return false;
                if (reader.Operands.Any(o => o is AddressOf { Target: LocalVariable addressed } && ReferenceEquals(addressed, local))
                    && reader.OpCode != OpCode.Box) return false;
            }
        }
        return true;
    }

    private static bool FrameUnmodified(LocalVariable slot, Instruction store, Instruction box, long size, MatchContext context)
    {
        if (FrameSlots.OffsetOf(slot) is not { } offset) return true;
        // No instruction can touch the frame between adjacent instructions in one basic block.
        // A frame address on a sibling path is irrelevant, even when neither sibling dominates
        // the store or the box (which the general cross-block scan cannot prove).
        if (context.HomeBlock.TryGetValue(store, out var home)
            && context.HomeBlock.TryGetValue(box, out var useHome) && ReferenceEquals(home, useHome)
            && home.Instructions.IndexOf(box) == home.Instructions.IndexOf(store) + 1)
            return true;
        foreach (var other in context.Cfg.Instructions)
        {
            if (ReferenceEquals(other, store) || ReferenceEquals(other, box) || other.OpCode == OpCode.Nop) continue;
            // An escaped address of another frame slot can also reach these bytes through pointer arithmetic.
            if (other.OpCode != OpCode.Box && other.Operands.Any(o => o is AddressOf { Target: LocalVariable addressed }
                    && FrameSlots.OffsetOf(addressed) != null)) return false;
            if (context.Dominates(other, store) || context.Dominates(box, other)) continue;
            if (other.OpCode is OpCode.WriteMemory or OpCode.WriteLocal || other.Destination is MemoryOperand) return false;
            if (other.Destination is not LocalVariable written || FrameSlots.OffsetOf(written) is not { } start) continue;
            var width = other.MemoryAccessSize;
            if (width == 0 || start < offset + size && start + width > offset) return false;
        }
        return true;
    }
}
