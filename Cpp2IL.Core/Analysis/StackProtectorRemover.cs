using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Recover the native stack guard as a complete def/use pattern. A call
/// to stack_chk_fail alone is not permission to remove an arbitrary condition.</summary>
public static class StackProtectorRemover
{
    private static readonly bool TraceEnabled = Environment.GetEnvironmentVariable("CPP2IL_TRACE_STACK_GUARD") == "1";
    public static void Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.is32Bit || method.AppContext.InstructionSet is not InstructionSets.NewArmV8InstructionSet) return;
        bool? stableThreadSource = null;
        Run(method.ControlFlowGraph!, instruction =>
        {
            var offset = instruction.Address >= method.UnderlyingPointer ? instruction.Address - method.UnderlyingPointer : ulong.MaxValue;
            if (offset <= (ulong)Math.Max(0, method.RawBytes.Length - 4) && method.RawBytes.Length >= 4
                && IsThreadPointerRead(BitConverter.ToUInt32(method.RawBytes.AsSpan().Slice((int)offset, 4)))) return true;
            // Early frame forwarding can replace a spilled TP reload with its opaque
            // SYSREG source. It is safe only if every native MRS in this method reads
            // TPIDR_EL0; otherwise SYSREG conflates distinct hardware register domains.
            return instruction.Operands is [_, LocalVariable { Register.Name: "SYSREG" } or Register { Name: "SYSREG" }]
                && (stableThreadSource ??= HasOnlyThreadPointerReads(method.RawBytes.AsSpan()));
        }, instruction => instruction.IsCall && instruction.Operands[0] is Immediate target
            && Arm64ImportResolver.GetImportName(method.AppContext, target.UnsignedValue) == "__stack_chk_fail",
            TraceEnabled ? message => Console.Error.WriteLine($"STACK_GUARD method=0x{method.UnderlyingPointer:X} {message}") : null);
    }

    internal static bool IsThreadPointerRead(uint word) => (word & 0xffffffe0U) == 0xd53bd040U;

    internal static bool HasOnlyThreadPointerReads(ReadOnlySpan<byte> bytes)
    {
        var found = false;
        for (var index = 0; index + 4 <= bytes.Length; index += 4)
        {
            var word = BitConverter.ToUInt32(bytes.Slice(index, 4));
            if ((word & 0xffffffe0U) == 0xd51bd040U) return false; // MSR TPIDR_EL0 destroys the stable source.
            if ((word & 0xfff00000U) != 0xd5300000U) continue;
            if (!IsThreadPointerRead(word)) return false;
            found = true;
        }
        return found;
    }

    internal static bool Run(ISILControlFlowGraph cfg, Func<Instruction, bool> threadPointerRead, Func<Instruction, bool> failureCall,
        Action<string>? trace = null)
    {
        var instructions = cfg.Instructions;
        var failures = cfg.Blocks.Where(b => b.Instructions.Any(failureCall)
            && b.Instructions.All(i => i.OpCode == OpCode.Nop || failureCall(i)
                || i.OpCode == OpCode.Phi && i.Destination is LocalVariable
                && i.Operands.Count == b.Predecessors.Count + 1)).ToHashSet();
        if (failures.Count == 0) return false;
        trace?.Invoke($"failure_blocks={failures.Count}");
        var definitions = instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToArray());
        var owners = cfg.Blocks.SelectMany(b => b.Instructions.Select(i => (i, b))).ToDictionary(p => p.i, p => p.b);
        var dominators = new DominatorInfo(cfg);
        var addressed = MutableValueStorage.Collect(cfg);
        var retire = new HashSet<Instruction>(); var comparisons = new HashSet<Instruction>();
        var plans = new List<(Block Block, Block Fail, Block Good, Instruction Branch)>();
        foreach (var fail in failures)
        foreach (var block in fail.Predecessors)
        {
            trace?.Invoke($"examining block={block.ID}");
            if (block.Successors.Count != 2 || block.Instructions.LastOrDefault() is not
                { OpCode: OpCode.ConditionalJump, Operands: [Block target, LocalVariable condition] } branch
                || !definitions.TryGetValue(condition, out var condDefs) || condDefs.Length != 1
                || condDefs[0] is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, var a, var b] } compare
                || !Dominates(compare, branch)) continue;
            if ((compare.OpCode == OpCode.CheckNotEqual) != ReferenceEquals(target, fail)) continue;
            var left = new HashSet<Instruction>(); var right = new HashSet<Instruction>();
            var budget = 1024;
            if (!Trace(a, owners[compare], owners[compare].Instructions.IndexOf(compare), false, left, [], 0, ref budget, out var leftSaved)
                || !Trace(b, owners[compare], owners[compare].Instructions.IndexOf(compare), false, right, [], 0, ref budget, out var rightSaved)
                || leftSaved == rightSaved) continue;
            retire.UnionWith(left); retire.UnionWith(right); comparisons.Add(compare);
            plans.Add((block, fail, block.Successors.Single(s => s != fail), branch));
        }
        if (plans.Count == 0) return false;
        var branches = plans.Select(p => p.Branch).ToHashSet();
        var candidates = retire.Concat(comparisons).ToHashSet();
        var candidateDefinitions = candidates.Where(i => i.Destination is LocalVariable)
            .ToDictionary(i => (LocalVariable)i.Destination!, i => i);
        var keep = new HashSet<Instruction>(); var pending = new Queue<Instruction>();
        void KeepSources(Instruction instruction)
        {
            foreach (var source in OperandLocals.ReadUses(instruction))
                if (candidateDefinitions.TryGetValue(source, out var definition) && keep.Add(definition)) pending.Enqueue(definition);
        }
        foreach (var instruction in instructions)
            if (!candidates.Contains(instruction) && !branches.Contains(instruction) && !failures.Contains(owners[instruction]))
                KeepSources(instruction);
        while (pending.TryDequeue(out var needed)) KeepSources(needed);
        foreach (var (block, fail, good, branch) in plans)
        {
            branch.OpCode = OpCode.Jump; branch.SetOperands(good);
            cfg.RemoveEdge(block, fail); block.CalculateBlockType();
        }
        foreach (var instruction in candidates)
            if (!keep.Contains(instruction)) { instruction.OpCode = OpCode.Nop; instruction.SetOperands(); }
        cfg.RemoveUnreachableBlocks(); DeadCodeEliminator.Run(cfg);
        return true;

        bool Dominates(Instruction definition, Instruction use) => owners[definition] == owners[use]
            ? owners[use].Instructions.IndexOf(definition) < owners[use].Instructions.IndexOf(use)
            : dominators.Dominates(owners[definition], owners[use]);
        bool WholeCopy(Instruction instruction) => instruction is
            { OpCode: OpCode.Move, IntegerMoveWidth: 0 or 64, FloatingMoveWidth: 0, SimdMoveWidth: 0,
                IntegerToFloatBitMoveWidth: 0, MemoryAccessSize: 0 or 8 }
            && instruction.NativeMemoryAccess is null or { ByteCount: 8, RegisterWidth: 64, Floating: false, Signed: false, Ordered: false };
        // A phi is an edge use, not a use in the merge block. Prove every incoming
        // definition at the end of its corresponding predecessor; none may be unknown.
        bool Trace(IOperand operand, Block useBlock, int beforeIndex, bool thread, HashSet<Instruction> path,
            HashSet<LocalVariable> active, int depth, ref int budget, out bool saved)
        {
            saved = false;
            if (--budget < 0 || depth >= 64 || operand is not LocalVariable local || addressed.Contains(local)
                || !active.Add(local)) { trace?.Invoke($"trace rejected operand={operand} depth={depth} budget={budget}"); return false; }
            try
            {
                if (!definitions.TryGetValue(local, out var defs) || defs.Length != 1)
                { trace?.Invoke($"no unique definition: {local}"); return false; }
                var definition = defs[0]; var owner = owners[definition];
                if (owner == useBlock ? owner.Instructions.IndexOf(definition) >= beforeIndex
                    : !dominators.Dominates(owner, useBlock)) { trace?.Invoke($"definition does not dominate edge/use: {definition}"); return false; }
                // Spilling the thread pointer does not make a later guard read a
                // saved guard. That distinction applies only to the guard value.
                var frame = !thread && FrameSlots.OffsetOf(local) != null;
                if (definition.OpCode == OpCode.Phi)
                {
                    if (definition.Operands.Count != owner.Predecessors.Count + 1 || owner.Predecessors.Count == 0) return false;
                    bool? incomingSaved = null;
                    for (var index = 0; index < owner.Predecessors.Count; index++)
                    {
                        var predecessor = owner.Predecessors[index];
                        if (!Trace(definition.Operands[index + 1], predecessor, predecessor.Instructions.Count,
                                thread, path, active, depth + 1, ref budget, out var sourceSaved)
                            || incomingSaved.HasValue && incomingSaved != sourceSaved) return false;
                        incomingSaved = sourceSaved;
                    }
                    saved = frame || incomingSaved == true; path.Add(definition); return true;
                }
                if (!WholeCopy(definition)) { trace?.Invoke($"incomplete width: {definition}"); return false; }
                if (thread && threadPointerRead(definition))
                    return definition.Operands is [_, LocalVariable { Register.Name: "SYSREG" } or Register { Name: "SYSREG" }];
                if (definition.Operands is [_, LocalVariable source])
                {
                    if (!Trace(source, owner, owner.Instructions.IndexOf(definition), thread, path,
                            active, depth + 1, ref budget, out var sourceSaved)) return false;
                    saved = frame || sourceSaved; path.Add(definition); return true;
                }
                if (thread) { trace?.Invoke($"not a thread pointer: {definition}"); return false; }
                if (definition.Operands is [_, MemoryOperand { Base: LocalVariable pointer, Index: null, Scale: 0, Addend: 0x28 }])
                {
                    if (definition.MemoryAccessSize != 8 || !Trace(pointer, owner, owner.Instructions.IndexOf(definition),
                            true, [], [], depth + 1, ref budget, out _)) return false;
                    saved = frame; path.Add(definition); return true;
                }
                trace?.Invoke($"not a guard source: {definition}"); return false;
            }
            finally { active.Remove(local); }
        }
    }
}
