using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Removes pure instructions whose result is never used. This eliminates, among other things, the
/// dead flag/temporary computations the x86 lifter emits eagerly for every comparison - a single
/// <c>cmp</c>/<c>test</c> produces all of CF/OF/SF/ZF/PF plus scratch temporaries, but the branch
/// that follows only consumes one of them.
///
/// Must run while the graph is still in SSA form (every local is assigned exactly once), so that a
/// global use count of zero is sufficient to prove a definition dead. Instructions are turned into
/// nops rather than spliced out; the structural cleanup happens later, out of SSA, where it is safe
/// for phi nodes.
/// </summary>
public static class DeadCodeEliminator
{
    public static void Run(MethodAnalysisContext method) => Run(method.ControlFlowGraph!);

    // Run late, after native frame accesses have been resolved. A proved local
    // field write is a definition of that value's storage, not an external effect.
    internal static void RunWithLocalStores(MethodAnalysisContext method,
        System.Func<MethodAnalysisContext, long?>? completeInitialization = null)
    {
        var cfg = method.ControlFlowGraph!;
        int before;
        do
        {
            before = cfg.Instructions.Count(i => i.OpCode != OpCode.Nop);
            // Retiring an address alias or a later copy can remove the last
            // apparent observer of an earlier frame value. Rebuild both storage
            // and escape evidence after that change; every round only retires
            // instructions, so this reaches a finite fixed point.
            Run(cfg, new LocalValueFieldStoreDetector(method).Probe(), method, completeInitialization);
        } while (cfg.Instructions.Count(i => i.OpCode != OpCode.Nop) < before);
    }

    public static void Run(ISILControlFlowGraph cfg) => Run(cfg, null);

    private static void Run(ISILControlFlowGraph cfg, Dictionary<Instruction, LocalVariable>? localStores, MethodAnalysisContext? method = null,
        System.Func<MethodAnalysisContext, long?>? completeInitialization = null)
    {
        // Removing a dead definition can make its operands dead in turn, so iterate to a fixpoint.
        // This is monotonic (each pass only nops instructions) and therefore always terminates.
        // A stack slot whose address escapes (a lengths array handed to a runtime helper, an out buffer) is read
        // through that pointer, which SSA cannot see: writes into it, and into the slots just above it that the
        // pointer reaches with an offset, stay
        var addressed = new List<(long Start, long Size)>();
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                for (var i = 0; i < instruction.Operands.Count; i++)
                    if (instruction.Operands[i] is AddressOf { Target: LocalVariable slot } && FrameSlots.OffsetOf(slot) is { } offset)
                    {
                        // A native leaf proved to overwrite its whole receiver,
                        // without reading memory or making another call, cannot
                        // observe an older value that occupied this stack range.
                        // Keep ordinary uses of the receiver local in liveness;
                        // only omit the conservative cross-version escape here.
                        if (method != null && i == 1 && instruction.OpCode == OpCode.CallVoid
                            && instruction.HasSignatureArguments && !instruction.RequiresVirtualDispatch
                            && instruction.Operands[0] is MethodAnalysisContext target
                            && ConstructorInitializationSummary.SameType(slot.Type, target.DeclaringType)
                            && (completeInitialization ?? ReceiverOnlyCallSummary.CompleteInitialization)(target) is > 0) continue;
                        addressed.Add((offset, method == null ? 256 : FrameEscapeRange.Size(method, instruction, i, slot) ?? 256));
                    }

        bool WritesEscapedSlot(LocalVariable destination) =>
            addressed.Count > 0 && FrameSlots.OffsetOf(destination) is { } offset && addressed.Any(a => offset >= a.Start && offset - a.Start < a.Size);

        var frameDependencies = FramePhiDependencies.Collect(cfg);
        var changed = true;
        while (changed)
        {
            changed = false;

            var useCounts = CountUses(cfg, frameDependencies);

            foreach (var block in cfg.Blocks)
            {
                foreach (var instruction in block.Instructions)
                {
                    if (!IsRemovable(instruction))
                        continue;

                    // Only definitions of a register local are candidates. Stores have a memory or
                    // field destination (Destination is not a local) and are never dead.
                    if (instruction.Destination is not LocalVariable destination)
                        continue;

                    if (useCounts.TryGetValue(destination, out var count) && count > 0)
                        continue;

                    if (instruction.OpCode == OpCode.Move && WritesEscapedSlot(destination))
                        continue;

                    instruction.OpCode = OpCode.Nop;
                    instruction.SetOperands();
                    changed = true;
                }
            }
        }

        SweepDeadCycles(cfg, WritesEscapedSlot, frameDependencies, localStores);
    }

    // A use count of zero misses values that only feed each other (a klass whose hierarchy entry merges back into it
    // once the comparison that read it is gone): mark what the side-effecting instructions reach through their
    // operands, and drop every removable definition nothing marked
    private static void SweepDeadCycles(ISILControlFlowGraph cfg, System.Func<LocalVariable, bool> keepsSlot,
        Dictionary<LocalVariable, List<LocalVariable>> frameDependencies, Dictionary<Instruction, LocalVariable>? localStores)
    {
        LocalVariable? DefinedStorage(Instruction instruction) => instruction.Destination as LocalVariable
            ?? localStores?.GetValueOrDefault(instruction);
        var definitions = new Dictionary<LocalVariable, List<Instruction>>();
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                if (DefinedStorage(instruction) is { } defined && IsRemovable(instruction))
                {
                    if (!definitions.TryGetValue(defined, out var list))
                        definitions[defined] = list = [];
                    list.Add(instruction);
                }

        if (definitions.Count == 0)
            return;

        var live = new HashSet<Instruction>();
        var work = new Stack<Instruction>();
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                if (instruction.OpCode != OpCode.Nop && (!IsRemovable(instruction) || DefinedStorage(instruction) == null
                    || instruction.OpCode == OpCode.Move && DefinedStorage(instruction) is { } slot && keepsSlot(slot)))
                    work.Push(instruction);

        while (work.Count > 0)
        {
            var instruction = work.Pop();
            if (!live.Add(instruction))
                continue;
            foreach (var used in ExpandedUses(instruction, frameDependencies))
                if (definitions.TryGetValue(used, out var defs))
                    foreach (var definition in defs)
                        if (!live.Contains(definition))
                            work.Push(definition);
        }

        foreach (var (_, defs) in definitions)
            foreach (var definition in defs)
                if (!live.Contains(definition))
                {
                    definition.OpCode = OpCode.Nop;
                    definition.SetOperands();
                }
    }

    private static IEnumerable<LocalVariable> ExpandedUses(Instruction instruction, Dictionary<LocalVariable, List<LocalVariable>> frameDependencies)
        => frameDependencies.Count == 0 ? UsedLocals(instruction)
            : UsedLocals(instruction).SelectMany(local => FramePhiDependencies.Expand(local, frameDependencies));

    private static Dictionary<LocalVariable, int> CountUses(ISILControlFlowGraph cfg, Dictionary<LocalVariable, List<LocalVariable>> frameDependencies)
    {
        var counts = new Dictionary<LocalVariable, int>();

        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                foreach (var used in ExpandedUses(instruction, frameDependencies))
                    counts[used] = counts.TryGetValue(used, out var c) ? c + 1 : 1;

        return counts;
    }

    /// <summary>
    /// Every local read by the instruction. The single write position - a plain local destination -
    /// is excluded. Memory and field operands always contribute their address/object locals as
    /// reads, even when they are the destination of a store.
    /// </summary>
    private static IEnumerable<LocalVariable> UsedLocals(Instruction instruction)
    {
        var destination = instruction.Destination as LocalVariable;

        foreach (var operand in instruction.Operands)
        {
            switch (operand)
            {
                case LocalVariable local when !ReferenceEquals(local, destination):
                    yield return local;
                    break;
                case MemoryOperand memory:
                    if (memory.Base is LocalVariable baseLocal)
                        yield return baseLocal;
                    if (memory.Index is LocalVariable indexLocal)
                        yield return indexLocal;
                    break;
                // A static field access doesn't read the storage pointer it was resolved from, so that
                // pointer (and the class load feeding it) is free to die.
                case FieldReference { Field.IsStatic: false, Local: { } fieldLocal }:
                    yield return fieldLocal;
                    break;
                // Handing out a slot's address is a read of it as far as we can tell, whatever the callee then does with it.
                case AddressOf { Target: LocalVariable addressed }:
                    yield return addressed;
                    break;
                case AddressOf { Target: FieldReference { Field.IsStatic: false, Local: { } addressedOwner } }:
                    yield return addressedOwner;
                    break;
                case AddressOf { Target: ArrayAccess addressedElement }:
                    foreach (var used in ArrayAccessLocals(addressedElement))
                        yield return used;
                    break;
                case ArrayAccess access:
                    foreach (var used in ArrayAccessLocals(access))
                        yield return used;
                    break;
                case ArrayLength { Array: { } lengthArray }:
                    yield return lengthArray;
                    break;
            }
        }
    }

    private static IEnumerable<LocalVariable> ArrayAccessLocals(ArrayAccess access)
    {
        yield return access.Array;

        foreach (var index in OperandLocals.Read(access.Index)) yield return index;
    }

    /// <summary>
    /// Opcodes with no side effects, so removing a never-read result is safe. Calls, stores,
    /// returns and branches are intentionally excluded.
    /// </summary>
    // a call of an injected pure helper (a SIMD anchor, MulHigh) whose result nobody reads is dead like any arithmetic
    private static bool IsRemovable(Instruction instruction) =>
        (IsRemovable(instruction.OpCode)
        || instruction.OpCode == OpCode.Call && instruction.Operands.Count > 1 && instruction.Operands[0] is Model.Contexts.MethodAnalysisContext { DeclaringType.FullName: IlGenerator.HelpersFullName, Name: var helperName }
           && (helperName.StartsWith("Simd") || helperName.StartsWith("Hfa") || helperName.StartsWith("MulHigh") || helperName.StartsWith("ReverseEndianness") || helperName is "LeadingZeroCount" or "ReverseBits" || helperName is "il2cpp_codegen_get_interface_invoke_data" or "il2cpp_class_is_assignable_from" or "il2cpp_codegen_get_generic_virtual_method" or "il2cpp_codegen_get_type"))
        && !InstructionReadEffects.MustRetain(instruction);

    private static bool IsRemovable(OpCode opCode) =>
        opCode switch
        {
            OpCode.Move or OpCode.Convert or OpCode.FloatToInteger or OpCode.IntegerToFloat or OpCode.RoundFloat or OpCode.FloatMinMax or OpCode.BitCast or OpCode.Phi or OpCode.PackIntegerPair or OpCode.PackFloatAggregate or OpCode.ExtractFloatAggregate or OpCode.ExtractIntegerWord or OpCode.ReadCallResult
                or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.DivideUnsigned or OpCode.Modulo
                or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                or OpCode.And or OpCode.Or or OpCode.Xor
                or OpCode.Not or OpCode.Negate=> true,
            >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual => true,
            _ => false
        };
}
