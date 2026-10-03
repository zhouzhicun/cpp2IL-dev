using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Observe residual memory stores at emission, without changing the recovered program.</summary>
internal static class MemoryStoreAudit
{
    internal static void Report(MethodAnalysisContext? method, Instruction? instruction,
        MemoryOperand destination, TypeAnalysisContext? valueType, string outcome)
    {
        if (Environment.GetEnvironmentVariable("CPP2IL_STORE_AUDIT") != "1"
            || method?.ControlFlowGraph is not { } cfg || instruction == null) return;
        var block = cfg.FindBlockByInstruction(instruction);
        var reachable = new HashSet<Block>();
        var pending = new Stack<Block>();
        pending.Push(cfg.EntryBlock);
        while (pending.Count != 0)
        {
            var current = pending.Pop();
            if (!reachable.Add(current)) continue;
            foreach (var next in current.Successors) pending.Push(next);
        }
        var baseType = (destination.Base as LocalVariable)?.Type;
        // These are operand shapes, not stack/heap claims. A byref can point into either.
        var shape = destination.Base switch
        {
            LocalVariable when baseType is ByRefTypeAnalysisContext => "byref",
            LocalVariable when baseType is PointerTypeAnalysisContext => "pointer",
            LocalVariable when baseType is SzArrayTypeAnalysisContext or ArrayTypeAnalysisContext => "array",
            LocalVariable when baseType == null => "untyped-local",
            LocalVariable when baseType!.IsValueType => "value-local",
            LocalVariable => "reference-local",
            AddressOf => "address-of",
            StackOffset => "stack-offset",
            null => "absolute-or-indexed",
            _ => destination.Base.GetType().Name,
        };
        var definitions = destination.Base is LocalVariable local
            ? string.Join(" | ", cfg.Instructions.Where(i => ReferenceEquals(i.Destination, local)).Select(i => i.ToString()))
            : "";
        var access = instruction.NativeMemoryAccess;
        Logger.VerboseNewline(string.Join("\t", new object?[]
        {
            $"0x{method.UnderlyingPointer:X}", method.FullNameWithSignature,
            $"0x{instruction.Address:X}", instruction.Index, outcome,
            block != null && reachable.Contains(block), shape, baseType?.FullName, valueType?.FullName,
            instruction.MemoryAccessSize, instruction.AggregateStoreSize,
            access?.ByteCount, access?.RegisterWidth, access?.Signed, access?.Floating, access?.Ordered,
            destination, instruction, definitions,
        }.Select(value => (value?.ToString() ?? "").Replace("\\", "\\\\").Replace("\t", "\\t").Replace("\r", "\\r").Replace("\n", "\\n"))), "MemoryStoreAudit");
    }
}
