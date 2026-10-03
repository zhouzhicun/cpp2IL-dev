using System.Collections.Generic;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis;

internal static class StackBoxEvidence
{
    public static LocalVariable? AddressedLocal(IOperand operand, MatchContext context)
    {
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && seen.Add(local) && !context.MultiplyDefined.Contains(local)
            && context.Definitions.TryGetValue(local, out var definition)
            && definition is { OpCode: OpCode.Move, Operands: [_, var source] }) operand = source;
        return operand is AddressOf { Target: LocalVariable addressed } ? addressed : null;
    }

    // Same physical address can later hold a scalar for il2cpp_value_box. Only the live header write proves a fake box.
    public static bool HeaderReachesCall(Instruction headerWrite, Instruction call, long offset, MatchContext context)
    {
        if (!context.HomeBlock.TryGetValue(headerWrite, out var headerBlock) || !context.HomeBlock.TryGetValue(call, out var callBlock)
            || !ReferenceEquals(headerBlock, callBlock)) return false;
        for (var i = callBlock.Instructions.IndexOf(call) - 1; i >= 0; i--)
        {
            var instruction = callBlock.Instructions[i];
            if (instruction.Destination is LocalVariable slot && FrameSlots.OffsetOf(slot) == offset)
                return ReferenceEquals(instruction, headerWrite);
            if (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall || instruction.Destination is MemoryOperand) return false;
        }
        return false;
    }
}
