using System.Linq;
using System.Collections.Generic;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// Points branches whose condition folded to a constant at the block they actually reach.
public static class ConstantBranchFolder
{
    public static void Run(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph!;

        foreach (var block in graph.Blocks)
        {
            if (block.Instructions.Count == 0)
                continue;

            var branch = block.Instructions[^1];

            if (branch is not { OpCode: OpCode.ConditionalJump, Operands: [_, Immediate condition] })
                continue;

            if (ResolveTarget(branch, graph) is not { } taken)
                continue;

            var destination = condition.Value != 0
                ? taken
                : block.Successors.FirstOrDefault(s => s != taken && s != graph.ExitBlock);

            if (destination == null)
                continue;

            branch.OpCode = OpCode.Jump;
            branch.SetOperands(destination);
        }
    }

    // Call only before SSA removal: incoming phi values are aligned to predecessor edges.
    // Original and retired instructions remain in the method's evidence archive.
    internal static void RunSsa(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        // Earlier passes may have changed edges. Do not guess the association of a stale phi.
        if (cfg.Blocks.Any(b => b.Instructions.Any(i => i.OpCode == OpCode.Phi && i.Operands.Count != b.Predecessors.Count + 1))) return;
        RunWithEdgeCleanup(method);
    }

    // Late semantic passes can leave a Jump with the old conditional fall-through edge.
    // Reconcile those proven edges before liveness: otherwise unreachable raw calls keep
    // synthetic GP/FP arguments (including ReadCallResult captures) artificially alive.
    internal static void RunPostSsa(MethodAnalysisContext method)
    {
        if (method.ControlFlowGraph!.Blocks.Any(b => b.Instructions.Any(i => i.OpCode == OpCode.Phi)))
            return;
        RunWithEdgeCleanup(method);
    }

    private static void RunWithEdgeCleanup(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        Run(method);
        var reachable = new HashSet<Block>();
        var pending = new Stack<Block>();
        pending.Push(cfg.EntryBlock);
        while (pending.TryPop(out var block))
        {
            if (!reachable.Add(block)) continue;
            if (block.Instructions.LastOrDefault() is { OpCode: OpCode.Jump, Operands: [Block target] })
                pending.Push(target);
            else foreach (var next in block.Successors) pending.Push(next);
        }
        foreach (var block in cfg.Blocks)
        {
            for (var index = block.Predecessors.Count - 1; index >= 0; index--)
            {
                var predecessor = block.Predecessors[index];
                var last = predecessor.Instructions.LastOrDefault();
                if (reachable.Contains(predecessor) && !(last is { OpCode: OpCode.Jump, Operands: [Block target] } && target != block)) continue;
                foreach (var phi in block.Instructions.Where(i => i.OpCode == OpCode.Phi))
                {
                    var operands = phi.Operands.ToList(); operands.RemoveAt(index + 1); phi.SetOperands(operands);
                }
                block.Predecessors.RemoveAt(index); predecessor.Successors.Remove(block);
            }
            foreach (var phi in block.Instructions.Where(i => i.OpCode == OpCode.Phi && i.Operands.Count == 2)) phi.OpCode = OpCode.Move;
            block.CalculateBlockType();
        }
        cfg.RemoveUnreachableBlocks();
        method.DominatorInfo = null;
    }

    private static Block? ResolveTarget(Instruction branch, ISILControlFlowGraph graph) => branch.Operands[0] switch
    {
        Block block => block,
        Instruction instruction => graph.FindBlockByInstruction(instruction),
        _ => null,
    };
}
