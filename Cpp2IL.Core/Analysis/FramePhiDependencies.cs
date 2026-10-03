using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Interior frame cells implicitly read their whole-value producer or the corresponding
/// aggregate phi. Keep those values available until field recovery makes the dependency explicit.
/// </summary>
internal static class FramePhiDependencies
{
    internal static Dictionary<LocalVariable, List<LocalVariable>> Collect(ISILControlFlowGraph cfg)
    {
        var extents = new Dictionary<long, long>();
        foreach (var instruction in cfg.Instructions)
            if (instruction.AggregateStoreSize > 0 && instruction.Destination is LocalVariable destination
                && FrameSlots.OffsetOf(destination) is { } offset)
                extents[offset] = Math.Max(extents.GetValueOrDefault(offset), instruction.AggregateStoreSize);
        if (extents.Count == 0) return [];
        var result = new Dictionary<LocalVariable, List<LocalVariable>>();
        var locals = cfg.Instructions.SelectMany(Patterns.MatchContext.ReadLocals).Distinct()
            .Where(l => FrameSlots.OffsetOf(l) != null).GroupBy(l => l.Register)
            .ToDictionary(g => g.Key, g => g.ToArray());
        foreach (var instruction in cfg.Instructions)
            if (instruction.OpCode != OpCode.Nop && instruction.AggregateStoreSize > 0
                && instruction.Destination is LocalVariable root && FrameSlots.OffsetOf(root) != null
                && instruction.AggregateFrameDefinitions is { } cells)
                foreach (var cell in cells)
                    if (locals.TryGetValue(cell, out var readers))
                        foreach (var reader in readers)
                        {
                            if (!result.TryGetValue(reader, out var roots)) result[reader] = roots = [];
                            if (!roots.Contains(root)) roots.Add(root);
                        }
        foreach (var block in cfg.Blocks)
        {
            var phis = block.Instructions.Where(i => i.OpCode == OpCode.Phi && i.Destination is LocalVariable local
                && FrameSlots.OffsetOf(local) != null && i.Operands.Count == block.Predecessors.Count + 1).ToArray();
            foreach (var phi in phis)
            {
                var cell = (LocalVariable)phi.Destination!; var offset = FrameSlots.OffsetOf(cell)!.Value;
                foreach (var aggregate in phis)
                {
                    var root = (LocalVariable)aggregate.Destination!; var start = FrameSlots.OffsetOf(root)!.Value;
                    if (offset <= start || !extents.TryGetValue(start, out var size) || unchecked((ulong)offset - (ulong)start) >= (ulong)size) continue;
                    if (!result.TryGetValue(cell, out var roots)) result[cell] = roots = [];
                    roots.Add(root);
                }
            }
        }
        return result;
    }

    internal static IEnumerable<LocalVariable> Expand(LocalVariable local, Dictionary<LocalVariable, List<LocalVariable>> dependencies)
    {
        if (!dependencies.ContainsKey(local)) { yield return local; yield break; }
        var pending = new Stack<LocalVariable>(); var seen = new HashSet<LocalVariable>(); pending.Push(local);
        while (pending.Count > 0)
        {
            var value = pending.Pop(); if (!seen.Add(value)) continue;
            yield return value;
            if (dependencies.TryGetValue(value, out var roots)) foreach (var root in roots) pending.Push(root);
        }
    }
}
