using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Private stack result storage sized by one runtime type, with all observable uses accounted for.</summary>
internal static class DynamicRuntimeBufferProbe
{
    internal sealed record Result(LocalVariable Pointer, Instruction Allocation, IReadOnlyList<Instruction> Copies);

    internal static Result? Probe(IOperand pointer, TypeAnalysisContext type, Instruction producer, MatchContext context,
        int producerResultOperand = 6, int producerOperandEnd = 7, bool allowFieldDestination = false)
    {
        pointer = RuntimeInvokerRecovery.Resolve(pointer, producer, context);
        if (pointer is not LocalVariable local || context.MultiplyDefined.Contains(local)
            || !context.Definitions.TryGetValue(local, out var allocation) || !context.Dominates(allocation, producer)
            || allocation is not { OpCode: OpCode.Subtract, IntegerArithmeticWidth: 64, Operands: [_, var anchor, var extent] }) return null;
        if (RuntimeInvokerRecovery.Resolve(anchor, allocation, context) is not AddressOf { Target: LocalVariable frame }
            || FrameSlots.OffsetOf(frame) is not { } boundary || !AlignedSize(extent, allocation, type, context)) return null;

        // The dynamic area lies below the fixed frame. A second named frame cell below its anchor
        // would need an overlap proof, not merely a matching pointer expression.
        if (context.Cfg.Instructions.SelectMany(MatchContext.ReadLocals)
            .Concat(context.Cfg.Instructions.Select(i => i.Destination).OfType<LocalVariable>())
            .Any(l => FrameSlots.OffsetOf(l) is { } offset && offset < boundary)) return null;

        var copies = new List<Instruction>();
        var aliases = new HashSet<LocalVariable> { local };
        var pending = new Queue<LocalVariable>(); pending.Enqueue(local);
        while (pending.TryDequeue(out var alias))
        foreach (var use in context.DistinctReaders(alias))
        {
            if (ReferenceEquals(use, producer))
            {
                // The caller supplies a proved native signature. Trailing captured register banks
                // are not actual arguments. The output pointer must not also supply a real input.
                if (producerResultOperand < 0 || producerResultOperand >= producerOperandEnd || producerOperandEnd > use.Operands.Count
                    || use.Operands.Take(producerOperandEnd).Where((_, index) => index != producerResultOperand)
                        .Any(o => OperandLocals.Read(o).Contains(alias))) return null;
                continue;
            }
            if (RuntimeInvokerRecovery.PlainPointerMove(use) && use.Operands is [LocalVariable destination, LocalVariable source]
                && ReferenceEquals(source, alias) && FrameSlots.OffsetOf(destination) == null
                && !context.MultiplyDefined.Contains(destination))
            {
                if (aliases.Add(destination)) pending.Enqueue(destination);
                continue;
            }
            if (!StructRegionCopyRecovery.IsCopy(use, context.Method)) return null;
            var first = use.OpCode == OpCode.CallVoid ? 1 : 2;
            var import = use.NativePrototype?.Name ?? (use.Operands[0] is Immediate address
                ? Arm64ImportResolver.GetImportName(context.Method.AppContext, address.UnsignedValue) : null);
            if (import is not ("memcpy" or "memmove") || use.Operands.Count <= first + 2
                || !ReferenceEquals(RuntimeInvokerRecovery.Resolve(use.Operands[first + 1], use, context), local)
                || RuntimeSizedCopyRecovery.ResolveSize(use.Operands[first + 2], use, context) is not { } size
                || !ReferenceTypeConstraints.Same(type, size.Type)
                || (allowFieldDestination
                    ? RuntimeSizedCopyRecovery.FieldOrLocal(use.Operands[first], use, context, type)
                    : RuntimeInvokerRecovery.ManagedStorage(use.Operands[first], use, type, context)) == null
                || use.Destination is LocalVariable returned && context.DistinctReaders(returned).Count != 0
                || context.Cfg.Instructions.Any(i => i.OpCode == OpCode.ReadCallResult && i.Operands.Contains(use))
                || !context.MemoryUnchangedAfter(producer, use)) return null;
            copies.Add(use);
        }
        return copies.Count == 0 ? null : new(local, allocation, copies.Distinct().ToArray());
    }

    private static bool AlignedSize(IOperand value, Instruction use, TypeAnalysisContext type, MatchContext context)
    {
        value = RuntimeInvokerRecovery.Resolve(value, use, context);
        if (value is not LocalVariable local || context.MultiplyDefined.Contains(local)
            || !context.Definitions.TryGetValue(local, out var mask) || !context.Dominates(mask, use)
            || mask is not { OpCode: OpCode.And, IntegerArithmeticWidth: 64, Operands: [_, var sum, Immediate bits] }) return false;
        sum = RuntimeInvokerRecovery.Resolve(sum, mask, context);
        if (sum is not LocalVariable summed || context.MultiplyDefined.Contains(summed)
            || !context.Definitions.TryGetValue(summed, out var add) || !context.Dominates(add, mask)
            || add is not { OpCode: OpCode.Add, IntegerArithmeticWidth: 64, Operands: [_, var length, Immediate extra] }
            || extra.Value is < 0 or > 4095) return false;
        var alignment = extra.Value + 1;
        if ((alignment & (alignment - 1)) != 0) return false;
        // uint32 size plus alignment-1 can carry into bit 32. All possible high bits must survive;
        // the optimizer may remove mask bits above bit 32 because they are provably zero.
        const ulong possible = (1UL << 33) - 1;
        if ((bits.UnsignedValue & possible) != (possible & ~(ulong)extra.Value)) return false;
        return RuntimeSizedCopyRecovery.ResolveSize(length, add, context) is { } size
            && ReferenceTypeConstraints.Same(type, size.Type);
    }
}
