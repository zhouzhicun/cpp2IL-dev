using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>A zero SIMD lane has no managed aggregate type: materialize its zero bits at each store independently.</summary>
internal static class SimdZeroStorePropagation
{
    public static bool Run(MethodAnalysisContext method)
    {
        var definitions = new Dictionary<LocalVariable, Instruction>();
        var multiple = new HashSet<LocalVariable>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction.Destination is LocalVariable destination)
            {
                if (definitions.ContainsKey(destination)) multiple.Add(destination);
                definitions[destination] = instruction;
            }
        var changed = false;
        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [var target, LocalVariable source] }
                || multiple.Contains(source) || !source.Register.Name.StartsWith("V", System.StringComparison.Ordinal)
                || !(source.Register.Name.EndsWith("_L", System.StringComparison.Ordinal) || source.Register.Name.EndsWith("_H", System.StringComparison.Ordinal))
                || !definitions.TryGetValue(source, out var definition)
                || definition is not { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] })
                continue;
            if (target is not MemoryOperand && (target is not LocalVariable slot || FrameSlots.OffsetOf(slot) == null))
                continue;
            instruction.SetOperand(1, new Immediate(0));
            changed = true;
        }
        return changed;
    }
}
