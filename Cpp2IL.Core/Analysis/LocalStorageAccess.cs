using System.Collections.Generic;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis;

/// <summary>Explicit local storage remains mutable even after its former address expression is dead.</summary>
internal static class LocalStorageAccess
{
    internal static HashSet<LocalVariable> Collect(ISILControlFlowGraph cfg)
    {
        var result = new HashSet<LocalVariable>();
        foreach (var instruction in cfg.Instructions)
            if (instruction.OpCode is OpCode.ReadLocal or OpCode.WriteLocal
                && instruction.Operands[instruction.OpCode == OpCode.ReadLocal ? 1 : 0] is LocalVariable slot) result.Add(slot);
        return result;
    }
}
