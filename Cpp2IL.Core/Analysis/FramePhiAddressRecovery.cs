using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Normalize path-proved frame addresses before creating managed locals, then rebuild memory versions.</summary>
internal static class FramePhiAddressRecovery
{
    private readonly record struct Predicate(LocalVariable Value, int Width);

    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        if (!cfg.Instructions.Any(i => i.OpCode == OpCode.Phi)
            || !cfg.Instructions.Any(i => i is { OpCode: OpCode.Move, Operands: [MemoryOperand, _] } && Plain(i))
            || cfg.Instructions.Any(i => i.Destination is LocalVariable || MatchContext.ReadLocals(i).Any()
                || i.OpCode is OpCode.Invalid or OpCode.NotImplemented or OpCode.Interrupt or OpCode.IndirectJump)) return false;
        // The proof uses a temporary SSA-local view. No managed local or definition is committed
        // until frame normalization has run and SSA has been rebuilt from the machine registers.
        var locals = new Dictionary<Register, LocalVariable>();
        IOperand Wrap(IOperand operand) => operand switch
        {
            Register register => locals.TryGetValue(register, out var value) ? value
                : locals[register] = new LocalVariable(register.ToString(), register),
            AddressOf address => new AddressOf(Wrap(address.Target)),
            MemoryOperand memory => new MemoryOperand(memory.Base == null ? null : Wrap(memory.Base),
                memory.Index == null ? null : Wrap(memory.Index), memory.Addend, memory.Scale),
            _ => operand
        };
        static IOperand Unwrap(IOperand operand) => operand switch
        {
            LocalVariable local => local.Register,
            AddressOf address => new AddressOf(Unwrap(address.Target)),
            MemoryOperand memory => new MemoryOperand(memory.Base == null ? null : Unwrap(memory.Base),
                memory.Index == null ? null : Unwrap(memory.Index), memory.Addend, memory.Scale),
            _ => operand
        };
        foreach (var instruction in cfg.Instructions)
            for (var p = 0; p < instruction.Operands.Count; p++) instruction.SetOperand(p, Wrap(instruction.Operands[p]));
        bool changed;
        try { changed = Normalize(method); }
        finally
        {
            foreach (var instruction in cfg.Instructions)
                for (var p = 0; p < instruction.Operands.Count; p++) instruction.SetOperand(p, Unwrap(instruction.Operands[p]));
        }
        if (!changed) return false;
        foreach (var instruction in cfg.Instructions.Where(i => i.OpCode == OpCode.Phi))
        { instruction.OpCode = OpCode.Nop; instruction.SetOperands(); }
        FramePointerDereference.Run(method);
        method.DominatorInfo ??= new DominatorInfo(cfg);
        SsaForm.Build(method);
        return true;
    }

    private static bool Normalize(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        if (method.AppContext.Binary.PointerSizeBytes != 8 || !method.AppContext.Binary.IsLittleEndian) return false;
        var candidates = cfg.Instructions.Where(i => i is
            { OpCode: OpCode.Move, Operands: [MemoryOperand { Base: LocalVariable, Index: null }, _] }
            && Plain(i)).ToArray();
        if (candidates.Length == 0 || !cfg.Instructions.Any(i => i.OpCode == OpCode.Phi)) return false;
        // Facts from different loop iterations cannot be combined as if they described one value.
        // This bounded rule handles acyclic regions only; loop memory remains with the loop passes.
        var degrees = cfg.Blocks.ToDictionary(b => b, b => b.Predecessors.Count);
        var queue = new Queue<Block>(cfg.Blocks.Where(b => degrees[b] == 0));
        var visited = 0;
        while (queue.Count != 0)
        {
            var block = queue.Dequeue(); visited++;
            foreach (var next in block.Successors) if (--degrees[next] == 0) queue.Enqueue(next);
        }
        if (visited != cfg.Blocks.Count) return false;
        var context = new MatchContext(method);
        var branches = new List<(Block Edge, Predicate Predicate, bool Zero)>();
        foreach (var block in cfg.Blocks)
        {
            if (block.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [var target, var condition] } branchInstruction
                || block.Successors.Count != 2 || block.Successors[0] == block.Successors[1]) continue;
            var taken = target as Block ?? (target is Instruction jump ? cfg.FindBlockByInstruction(jump) : null);
            if (taken == null || !block.Successors.Contains(taken) || Condition(condition, branchInstruction, context) is not { } fact) continue;
            foreach (var edge in block.Successors)
                if (edge.Predecessors.Count == 1)
                    branches.Add((edge, fact.Predicate, edge == taken ? fact.Zero : !fact.Zero));
        }
        var facts = new Dictionary<Block, Dictionary<Predicate, bool>>();
        Dictionary<Predicate, bool> Facts(Block block)
        {
            if (facts.TryGetValue(block, out var known)) return known;
            var result = new Dictionary<Predicate, bool>();
            foreach (var branch in branches)
                if (context.BlockDominators.Dominates(branch.Edge, block)) result[branch.Predicate] = branch.Zero;
            return facts[block] = result;
        }
        long? Address(IOperand value, Instruction use, Dictionary<Predicate, bool> required, HashSet<Instruction> chain, ref bool phiSeen,
            bool atBlockEnd = false)
        {
            if (value is AddressOf { Target: LocalVariable slot }) return FrameSlots.OffsetOf(slot);
            if (value is not LocalVariable local || context.MultiplyDefined.Contains(local)
                || !context.Definitions.TryGetValue(local, out var definition)
                || !(context.Dominates(definition, use) || atBlockEnd && ReferenceEquals(definition, use))
                || !(atBlockEnd && ReferenceEquals(definition, use)) && !SurvivesNativeCalls(local, use, context)
                || chain.Count >= 32 || !chain.Add(definition)) return null;
            try
            {
                if (definition is { OpCode: OpCode.Move, Operands: [_, var copied] } && definition.MemoryAccessSize == 0
                    && definition.NativeMemoryAccess == null && StructRegionCopyRecovery.FullWidthPointerMove(definition))
                    return Address(copied, definition, required, chain, ref phiSeen);
                if (definition is { OpCode: OpCode.Add, Operands: [_, var basis, Immediate delta], IntegerArithmeticWidth: 0 or 64,
                    MemoryAccessSize: 0, NativeMemoryAccess: null, NativeMemoryLane: null, FloatingArithmeticWidth: 0 }
                    && Address(basis, definition, required, chain, ref phiSeen) is { } origin)
                {
                    try { return checked(origin + delta.Value); } catch (OverflowException) { return null; }
                }
                if (definition.OpCode != OpCode.Phi) return null;
                phiSeen = true;
                var home = context.HomeBlock[definition];
                if (definition.Operands.Count != home.Predecessors.Count + 1) return null;
                long? agreed = null;
                for (var p = 0; p < home.Predecessors.Count; p++)
                {
                    var predecessor = home.Predecessors[p];
                    var combined = new Dictionary<Predicate, bool>(required);
                    var possible = true;
                    foreach (var fact in Facts(predecessor))
                    {
                        if (combined.TryGetValue(fact.Key, out var existing) && existing != fact.Value) { possible = false; break; }
                        combined[fact.Key] = fact.Value;
                    }
                    if (!possible) continue;
                    if (predecessor.Instructions.LastOrDefault() is not { } end) return null;
                    var incoming = Address(definition.Operands[p + 1], end, combined, chain, ref phiSeen, atBlockEnd: true);
                    if (incoming == null || agreed != null && incoming != agreed) return null;
                    agreed = incoming;
                }
                return agreed;
            }
            finally { chain.Remove(definition); }
        }
        var changed = false;
        foreach (var candidate in candidates)
        {
            var memory = (MemoryOperand)candidate.Operands[0];
            var phiSeen = false;
            if (Address(memory.Base!, candidate, Facts(context.HomeBlock[candidate]), [], ref phiSeen) is not { } origin || !phiSeen) continue;
            long offset;
            try { offset = checked(origin + memory.Addend); } catch (OverflowException) { continue; }
            if (offset is <= -0x8000 or >= 0x8000 || offset + candidate.MemoryAccessSize > 0x8000) continue;
            var slot = new LocalVariable("framePhiValue", new Register(null,
                offset < 0 ? $"stack_-{-offset:X}" : $"stack_{offset:X}"));
            candidate.SetOperand(0, slot);
            changed = true;
        }
        return changed;
    }

    private static bool Plain(Instruction instruction) => instruction.MemoryAccessSize is 4 or 8
        && instruction.NativeMemoryLane == null
        && (instruction.NativeMemoryAccess is null || instruction.NativeMemoryAccess is { Ordered: false } native
            && native.ByteCount == instruction.MemoryAccessSize);

    private static (Predicate Predicate, bool Zero)? Condition(IOperand value, Instruction branch, MatchContext context)
    {
        var invert = false;
        var seen = new HashSet<LocalVariable>();
        while (value is LocalVariable local && seen.Add(local) && !context.MultiplyDefined.Contains(local)
            && context.Definitions.TryGetValue(local, out var definition))
        {
            if (!context.Dominates(definition, branch) || !NoCallsBetween(definition, branch, context)) return null;
            if (definition is { OpCode: OpCode.Move, Operands: [_, var copy] }) { value = copy; continue; }
            if (definition is { OpCode: OpCode.Not, Operands: [_, var input] }) { invert = !invert; value = input; continue; }
            if (definition is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable tested, Immediate { Value: 0 }] }
                || context.MultiplyDefined.Contains(tested) || definition.IntegerComparisonWidth is not (0 or 32 or 64)) return null;
            var width = definition.IntegerComparisonWidth == 0 ? 64 : definition.IntegerComparisonWidth;
            var copies = new HashSet<LocalVariable>();
            var read = definition;
            while (copies.Add(tested) && !context.MultiplyDefined.Contains(tested)
                && context.Definitions.TryGetValue(tested, out var identity) && context.Dominates(identity, read))
            {
                if (!SurvivesNativeCalls(tested, read, context)) return null;
                LocalVariable identitySource;
                if (identity is { OpCode: OpCode.Subtract, Operands: [_, LocalVariable original, Immediate { Value: 0 }],
                    FloatingArithmeticWidth: 0, IntegerArithmeticWidth: 0 or 32 or 64 })
                { identitySource = original; if (identity.IntegerArithmeticWidth == 32) width = 32; }
                else if (identity is { OpCode: OpCode.Move, Operands: [_, LocalVariable copySource],
                    MemoryAccessSize: 0, NativeMemoryAccess: null, NativeMemoryLane: null,
                    FloatingMoveWidth: 0, SimdMoveWidth: 0, IntegerToFloatBitMoveWidth: 0, IntegerMoveWidth: 0 or 32 or 64 })
                { identitySource = copySource; if (identity.IntegerMoveWidth == 32) width = 32; }
                else break;
                tested = identitySource; read = identity;
            }
            if (context.MultiplyDefined.Contains(tested) || !SurvivesNativeCalls(tested, read, context)) return null;
            if (tested.Type?.FullName is "System.Boolean" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
                    or "System.Int32" or "System.UInt32"
                || context.Definitions.TryGetValue(tested, out var origin) && origin.MemoryAccessSize is > 0 and <= 4
                    && origin.NativeMemoryAccess is { RegisterWidth: 32, Floating: false }) width = 32;
            return (new Predicate(tested, width), (definition.OpCode == OpCode.CheckEqual) != invert);
        }
        return null;
    }

    private static bool SurvivesNativeCalls(LocalVariable value, Instruction use, MatchContext context)
    {
        var name = value.Register.Name;
        var callerSaved = name.StartsWith('V') || name.StartsWith('X')
            && int.TryParse(name.AsSpan(1), out var register) && (register < 19 || register == 30);
        if (!callerSaved) return true;
        if (!context.Definitions.TryGetValue(value, out var definition) || !context.Dominates(definition, use)) return false;
        return NoCallsBetween(definition, use, context);
    }

    private static bool NoCallsBetween(Instruction definition, Instruction use, MatchContext context)
    {
        var start = context.HomeBlock[definition];
        var end = context.HomeBlock[use];
        var visited = new HashSet<Block>(); var pending = new Queue<Block>(); pending.Enqueue(end);
        while (pending.Count != 0)
        {
            var block = pending.Dequeue();
            if (!visited.Add(block)) continue;
            if (visited.Count > 256) return false;
            var first = block == start ? block.Instructions.IndexOf(definition) + 1 : 0;
            var last = block == end ? block.Instructions.IndexOf(use) : block.Instructions.Count;
            for (var i = first; i < last; i++)
            {
                var instruction = block.Instructions[i];
                if (instruction.IsCall || instruction.OpCode == OpCode.IndirectCall
                    || instruction.NativePrototype != null || instruction.ResolvedCallName != null) return false;
            }
            if (block != start) foreach (var predecessor in block.Predecessors) pending.Enqueue(predecessor);
        }
        return true;
    }
}
