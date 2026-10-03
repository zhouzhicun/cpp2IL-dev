using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// A loop whose body only computes values nobody outside it reads (an interface-offsets scan whose lookup result the
/// call no longer needs, because another pass already resolved that call) is dead as a whole: its blocks are unlinked
/// and the entry edge goes straight to the loop's single exit. Runs out of SSA, after the plain dead code sweep.
/// </summary>
public static class DeadLoopElimination
{
    public static void Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        if (cfg.Blocks.Count > 2000)
            return;
        var dominators = new DominatorInfo(cfg);
        var removedAny = false;

        foreach (var header in cfg.Blocks.ToList())
        {
            if (!cfg.Blocks.Contains(header))
                continue;
            // a natural loop: a back edge from a block the header dominates
            var latches = header.Predecessors.Where(p => ReferenceEquals(p, header) || dominators.Dominates(header, p)).ToList();
            if (latches.Count == 0)
                continue;

            var body = new HashSet<Block> { header };
            var queue = new Queue<Block>(latches);
            while (queue.Count > 0)
            {
                var block = queue.Dequeue();
                if (!body.Add(block))
                    continue;
                foreach (var predecessor in block.Predecessors)
                    if (!body.Contains(predecessor))
                        queue.Enqueue(predecessor);
            }
            if (body.Count > 12 || body.Contains(cfg.EntryBlock) || body.Contains(cfg.ExitBlock))
                continue;

            var entries = header.Predecessors.Where(p => !body.Contains(p)).ToList();
            if (entries.Count != 1)
                continue;
            var entry = entries[0];

            // pure body: arithmetic, loads and branches only
            if (body.Any(b => b.Instructions.Any(i => !IsPure(i))))
            {
                Logging.Logger.VerboseNewline($"dead loop candidate {header.ID} in {method.Name}: impure body", "DeadLoop");
                continue;
            }

            // the loop's exits funnel through pure single-successor blocks (the dispatch slow path, whose helper call
            // result is dead once the call is resolved) into one merge block
            var region = new HashSet<Block>(body);
            Block? exit = null;
            var funnel = true;
            foreach (var e in body.SelectMany(b => b.Successors).Where(s => !body.Contains(s)).Distinct().ToList())
            {
                var current = e;
                var hops = 0;
                while (current.Successors.Count == 1 && !region.Contains(current) && current.Predecessors.All(p => region.Contains(p) || ReferenceEquals(p, entry))
                       && current.Instructions.All(i => IsPure(i) || IsDeadHelperCall(i, cfg, region)) && hops++ < 3)
                {
                    region.Add(current);
                    current = current.Successors[0];
                }
                if (exit == null)
                    exit = current;
                else if (!ReferenceEquals(exit, current))
                {
                    funnel = false;
                    break;
                }
            }
            if (!funnel || exit == null || region.Contains(exit) || ReferenceEquals(exit, cfg.ExitBlock))
            {
                Logging.Logger.VerboseNewline($"dead loop candidate {header.ID} in {method.Name}: exits do not funnel (exit {exit?.ID})", "DeadLoop");
                continue;
            }
            foreach (var extra in entry.Successors)
                if (!region.Contains(extra) && !ReferenceEquals(extra, exit))
                    funnel = false; // the entry's other way out must also land on the merge (the count == 0 path)
            if (!funnel)
            {
                Logging.Logger.VerboseNewline($"dead loop candidate {header.ID} in {method.Name}: entry {entry.ID} leaves elsewhere", "DeadLoop");
                continue;
            }

            // nothing the region defines is read outside it
            var defined = new HashSet<LocalVariable>();
            foreach (var block in region)
                foreach (var instruction in block.Instructions)
                    if (instruction.Destination is LocalVariable local)
                        defined.Add(local);
            var readOutside = false;
            foreach (var block in cfg.Blocks)
            {
                if (region.Contains(block))
                    continue;
                foreach (var instruction in block.Instructions)
                    foreach (var read in MatchContext.ReadLocals(instruction))
                        if (defined.Contains(read))
                        {
                            readOutside = true;
                            break;
                        }
            }
            if (readOutside)
            {
                Logging.Logger.VerboseNewline($"dead loop candidate {header.ID} in {method.Name}: a value is read outside", "DeadLoop");
                continue;
            }

            // unlink: every way out of the entry now goes straight to the merge
            if (entry.Instructions.Count > 0 && entry.Instructions[^1] is { OpCode: OpCode.ConditionalJump } conditional)
            {
                conditional.OpCode = OpCode.Jump;
                conditional.SetOperands(exit);
            }
            else if (entry.Instructions.Count > 0 && entry.Instructions[^1] is { OpCode: OpCode.Jump } jump)
                jump.SetOperand(0, exit);
            entry.Successors.Clear();
            entry.Successors.Add(exit);
            exit.Predecessors.RemoveAll(region.Contains);
            if (!exit.Predecessors.Contains(entry))
                exit.Predecessors.Add(entry);
            foreach (var block in region)
            {
                cfg.Blocks.Remove(block);
                block.Successors.Clear();
                block.Predecessors.Clear();
            }
            entry.CalculateBlockType();
            Logging.Logger.VerboseNewline($"dead loop in {method.DeclaringType?.Name}::{method.Name}: header {header.ID} ({region.Count} blocks) removed, {entry.ID} -> {exit.ID}", "DeadLoop");
            removedAny = true;
            dominators = new DominatorInfo(cfg);
        }

        if (removedAny)
            DeadCodeEliminator.Run(cfg);
    }

    // the dispatch slow path helper: pure, so dead when nothing reads its result
    private static bool IsDeadHelperCall(Instruction instruction, ISILControlFlowGraph cfg, HashSet<Block> region)
    {
        if (instruction is not { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { Name: "il2cpp_codegen_get_interface_invoke_data" or "il2cpp_codegen_get_generic_virtual_method" }, LocalVariable result, ..] })
            return false;
        foreach (var block in cfg.Blocks)
            if (!region.Contains(block))
                foreach (var reader in block.Instructions)
                    if (MatchContext.ReadLocals(reader).Contains(result))
                        return false;
        return true;
    }

    private static bool IsPure(Instruction instruction) => instruction.OpCode switch
    {
        OpCode.Nop or OpCode.Jump or OpCode.ConditionalJump => true,
        OpCode.Move => instruction.Operands.Count == 2 && instruction.Operands[0] is LocalVariable,
        OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Convert or OpCode.Not or OpCode.Negate => true,
        >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual => true,
        _ => false
    };
}
