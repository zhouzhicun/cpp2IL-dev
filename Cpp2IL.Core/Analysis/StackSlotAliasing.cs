using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Stack-slot locals whose address escapes (<c>&amp;slot</c> handed to a call, most often a struct's own method or
/// an out parameter) are written behind the analysis's back, so they are not values that copy propagation may
/// forward: a read after the call must keep naming the slot. When the addressed slot holds a struct, every slot
/// the struct covers is addressed too.
/// </summary>
public static class StackSlotAliasing
{
    private const string SlotPrefix = "stack_";

    public static long? SlotOffset(LocalVariable local)
    {
        var name = local.Register.Name;
        if (name == null || !name.StartsWith(SlotPrefix, StringComparison.Ordinal))
            return null;

        var text = name[SlotPrefix.Length..];
        var negative = text.StartsWith('-');
        if (negative)
            text = text[1..];

        if (!long.TryParse(text, System.Globalization.NumberStyles.HexNumber, null, out var value))
            return null;

        return negative ? -value : value;
    }

    /// <summary>The frame offsets of every slot whose address escapes, including the slots an addressed struct spans.</summary>
    public static HashSet<long> AddressedSlotOffsets(ISILControlFlowGraph cfg, ApplicationAnalysisContext appContext)
    {
        var pointerSize = appContext.Binary.PointerSizeBytes;
        var offsets = new HashSet<long>();
        var knownSpans = new Dictionary<long, long>();

        // A raw frame slot is often still untyped even though the normalized call
        // signature already says it points to a large by-value argument.
        var definitions = new Dictionary<LocalVariable, Instruction?>();
        var frameOffsets = new HashSet<long>();
        foreach (var instruction in cfg.Instructions)
        {
            if (instruction.Destination is LocalVariable destination)
                definitions[destination] = definitions.ContainsKey(destination) ? null : instruction;
            foreach (var local in instruction.Operands.OfType<LocalVariable>())
                if (SlotOffset(local) is { } slot) frameOffsets.Add(slot);
        }

        long? FrameAddress(IOperand operand)
        {
            var visited = new HashSet<LocalVariable>();
            while (operand is LocalVariable local && visited.Add(local))
            {
                if (!definitions.TryGetValue(local, out var definition)
                    || definition is not { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                        IntegerMoveWidth: 0 or 64, AggregateStoreSize: 0, Operands: [_, var source] }) return null;
                operand = source;
            }
            return operand is AddressOf { Target: LocalVariable target } ? SlotOffset(target) : null;
        }

        void Protect(IOperand address, TypeAnalysisContext? type)
        {
            if (type is ByRefTypeAnalysisContext byRef) type = byRef.ElementType;
            if (type is not { IsValueType: true } || type.HasAnyGenericParameters()
                || TypeSizes.UnboxedSize(type, pointerSize) is not (> 0 and var span)
                || FrameAddress(address) is not { } start) return;
            knownSpans[start] = Math.Max(knownSpans.GetValueOrDefault(start), span);
            offsets.Add(start);
            foreach (var offset in frameOffsets)
                if (offset >= start && (ulong)(offset - start) < (ulong)span) offsets.Add(offset);
        }

        TypeAnalysisContext? BoxType(IOperand operand)
        {
            var seen = new HashSet<LocalVariable>();
            while (operand is LocalVariable local && seen.Add(local))
            {
                if (local.Type is RuntimeClassTypeAnalysisContext runtime) return runtime.RepresentedType;
                if (!definitions.TryGetValue(local, out var definition)
                    || definition is not { OpCode: OpCode.Move, Operands: [_, var source] }) return null;
                operand = source;
            }
            return operand is RuntimeClassTypeAnalysisContext rc ? rc.RepresentedType : operand as TypeAnalysisContext;
        }

        foreach (var call in cfg.Instructions)
        {
            // The box helper reads the complete metadata type, even when its first
            // physical stack slot has already been typed as one scalar member.
            if (call is { OpCode: OpCode.Box, Operands: [_, var boxedType, var value] })
                Protect(value, BoxType(boxedType));
            else if (call is { OpCode: OpCode.Call, Operands: [StringLiteral { Value: "il2cpp_vm_object_box" or "il2cpp_object_box" }, _, var runtimeType, var pointer, ..] })
                Protect(pointer, BoxType(runtimeType));
            if (!call.HasSignatureArguments || call.Operands[0] is not MethodAnalysisContext target) continue;
            var first = (call.OpCode == OpCode.Call ? 2 : 1) + (target.IsStatic ? 0 : 1);
            for (var p = 0; p < target.Parameters.Count && first + p < call.Operands.Count; p++)
            {
                Protect(call.Operands[first + p], target.Parameters[p].ParameterType);
            }
        }

        foreach (var instruction in cfg.Instructions)
        {
            foreach (var operand in instruction.Operands)
            {
                if (operand is not AddressOf { Target: LocalVariable addressed } || SlotOffset(addressed) is not { } offset)
                    continue;

                var span = knownSpans.GetValueOrDefault(offset);
                if (addressed.Type is { } type)
                    span = Math.Max(span, type.IsValueType ? TypeSizes.UnboxedSize(type, pointerSize) : pointerSize);
                offsets.Add(offset);
                // Unknown is not a 32-byte type. Keep the potentially reachable frame
                // stores until a later pass can establish a real metadata extent.
                foreach (var slot in frameOffsets)
                    if (slot >= offset && (span <= 0 || (ulong)(slot - offset) < (ulong)span)) offsets.Add(slot);
            }
        }

        return offsets;
    }

    public static bool IsAddressedSlot(LocalVariable local, HashSet<long> addressedOffsets)
        => SlotOffset(local) is { } offset && addressedOffsets.Contains(offset);
}
