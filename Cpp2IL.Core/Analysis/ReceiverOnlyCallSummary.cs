using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// A bounded, linear native leaf can affect only its receiver storage. Read raw
// ISIL in isolation: a cleaned-up callee may have discarded unknown effects.
internal static class ReceiverOnlyCallSummary
{
    private sealed record Cached(long? Size, bool Complete = false);
    private static readonly ConditionalWeakTable<MethodAnalysisContext, Cached> Cache = new();

    internal static long? Get(MethodAnalysisContext method) => GetCached(method).Size;
    internal static long? CompleteInitialization(MethodAnalysisContext method)
    { var result = GetCached(method); return result.Complete ? result.Size : null; }

    private static Cached GetCached(MethodAnalysisContext method) => Cache.GetValue(method, target =>
    {
        if (target.Definition == null || target.DeclaringType is not { IsValueType: true } owner
            || target.IsStatic || !target.IsVoid || owner.HasAnyGenericParameters() || target.GenericParameters.Count != 0
            || target.UnderlyingPointer == 0
            || target.AppContext.InstructionSet is not NewArmV8InstructionSet) return new(null);
        try
        {
            var isolated = new MethodAnalysisContext(target.Definition, target.DeclaringType);
            isolated.EnsureRawBytes();
            if (isolated.RawBytes.Length is <= 0 or > 512) return new(null);
            var isa = new NewArmV8InstructionSet();
            var body = isa.GetIsilFromMethod(isolated); var parameters = isa.GetParameterOperandsFromMethod(isolated);
            var size = Read(target, body, parameters);
            return new(size, size != null && Read(target, body, parameters, true) != null);
        }
        catch (Exception) { return new(null); }
    });

    internal static long? Read(MethodAnalysisContext method, IReadOnlyList<Instruction> body, IReadOnlyList<IOperand> parameters,
        bool requireComplete = false)
    {
        if (method.IsStatic || !method.IsVoid || method.DeclaringType is not { IsValueType: true } owner
            || owner.HasAnyGenericParameters() || method.GenericParameters.Count != 0
            || method.AppContext.Binary.PointerSizeBytes != 8
            || TypeSizes.UnboxedSize(owner, 8) is not (> 0 and <= 4096 and var size)
            || parameters.Count == 0 || parameters[0] is not Register receiver || body.Count is 0 or > 128) return null;
        var pointers = new Dictionary<string, long> { [receiver.Name] = 0 };
        var writes = new List<(long Start, long End)>();
        var returned = false;
        foreach (var instruction in body)
        {
            if (returned) return null;
            if (instruction.OpCode == OpCode.Nop && instruction.ResolvedCallName == null) continue;
            if (instruction.OpCode == OpCode.Return && instruction.Operands.Count == 0)
            { returned = true; continue; }
            if (instruction is { OpCode: OpCode.Move, Operands: [MemoryOperand memory, Register or Immediate or FloatLiteral or DoubleLiteral],
                NativeMemoryAccess: { Ordered: false, Signed: false } native }
                && native.ByteCount == instruction.MemoryAccessSize && native.ByteCount is 1 or 2 or 4 or 8
                && native.RegisterWidth == Math.Max(32, native.ByteCount * 8)
                && memory is { Base: Register basis, Index: null, Scale: 0 }
                && pointers.TryGetValue(basis.Name, out var origin)
                && memory.Addend >= -origin && memory.Addend <= size - native.ByteCount - origin)
            { writes.Add((origin + memory.Addend, origin + memory.Addend + native.ByteCount)); continue; }
            if (instruction is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null, NativeMemoryLane: null,
                Operands: [Register destination, Register source] })
            {
                if (instruction.IntegerMoveWidth == 64 && pointers.TryGetValue(source.Name, out var offset)) pointers[destination.Name] = offset;
                else pointers.Remove(destination.Name);
                continue;
            }
            if (instruction is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null, NativeMemoryLane: null,
                Operands: [Register constant, Immediate or FloatLiteral or DoubleLiteral] })
            { pointers.Remove(constant.Name); continue; }
            if (instruction is { OpCode: OpCode.Add, IntegerArithmeticWidth: 64,
                Operands: [Register adjusted, Register input, Immediate displacement] }
                && pointers.TryGetValue(input.Name, out var start)
                && displacement.Value >= -start && displacement.Value <= size - start)
            { pointers[adjusted.Name] = start + displacement.Value; continue; }
            // No calls, branches, unbounded pointer arithmetic, reads of other
            // storage, or unknown instruction effects are admitted by this proof.
            return null;
        }
        if (!returned) return null;
        if (requireComplete)
        {
            long end = 0;
            foreach (var part in writes.OrderBy(w => w.Start))
            {
                if (part.Start > end) return null;
                end = Math.Max(end, part.End);
            }
            if (end != size) return null;
        }
        return size;
    }
}
