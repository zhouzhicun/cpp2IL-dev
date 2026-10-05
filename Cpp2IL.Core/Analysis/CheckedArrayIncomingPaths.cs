using System.Collections.Generic;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis;

// A bounded backward must-proof: every incoming path must cross a successful
// check of the same SSA array snapshot and index before either is redefined.
internal static class CheckedArrayIncomingPaths
{
    internal static bool Prove(MatchContext context, Block access,
        HashSet<(Block Guard, Block Success)> checkedEdges, IEnumerable<LocalVariable> values)
    {
        var resets = new HashSet<Block>();
        foreach (var value in values)
            if (value != null && context.Definitions.TryGetValue(value, out var definition))
                resets.Add(context.HomeBlock[definition]);
        var proven = new HashSet<Block>();
        var visiting = new HashSet<Block>();
        var budget = 128;
        return Visit(access);

        bool Visit(Block block)
        {
            if (proven.Contains(block)) return true;
            // A previous iteration's check cannot justify the next phi value.
            // Unchecked cycles, method entry and exhausted budgets are not proofs.
            if (--budget < 0 || resets.Contains(block) || block.Predecessors.Count == 0
                || !visiting.Add(block)) return false;
            foreach (var predecessor in block.Predecessors)
                if (!checkedEdges.Contains((predecessor, block)) && !Visit(predecessor)) return false;
            visiting.Remove(block);
            proven.Add(block);
            return true;
        }
    }
}
