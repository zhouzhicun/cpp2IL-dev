using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Removes the IL2CPP runtime-metadata initialization guards the compiler emits near the top of
/// (almost) every method, plus il2cpp_runtime_class_init blocks.
/// </summary>
public static class MetadataInitGuardRemover
{
    private const string InitializeRuntimeMetadata = "il2cpp_codegen_initialize_runtime_metadata";
    private const string InitializeMethod = "il2cpp_codegen_initialize_method";
    private const string ClassInitExport = "il2cpp_runtime_class_init_export";
    private const string ClassInitActual = "il2cpp_runtime_class_init_actual";
    private const string ClassInitCodegen = "il2cpp_codegen_runtime_class_init";

    // Byte holding Il2CppClass's bitfield, of which bit 0 is initialized_and_no_error.
    // TODO this is almost certainly not correct on every version... but which?
    private const long InitialisedFlagOffset64 = 0x135;
    private const long CctorFinishedOffset = 0xE0; // Il2CppClass::cctor_finished, 64-bit v27+ layouts
    private const long InitialisedFlagOffset32 = 0xBD;

    // Offset of MethodInfo::rgctx_data
    private const long MethodRgctxOffset64 = 0x38;
    private const long MethodRgctxOffset32 = 0x1C;

    public static void Run(MethodAnalysisContext method)
    {
        var layout = RuntimeLayoutContract.Get(method.AppContext);
        if (layout == null)
        {
            Run(method.ControlFlowGraph!, method.AppContext.Binary.is32Bit ? InitialisedFlagOffset32 : InitialisedFlagOffset64);
            return;
        }
        // A split predicate must not be mistaken for either individual field. Existing
        // named-helper recognition can still handle it; no modern offset is substituted.
        var initialized = layout.InitializedAndNoError as RuntimeLayoutCondition.NonZero;
        var constructor = layout.ConstructorNeedsNoWork as RuntimeLayoutCondition.NonZero;
        Run(method.ControlFlowGraph!, initialized?.Offset ?? -1, constructor?.Offset ?? -1, false,
            (long)(initialized?.Mask ?? 0));
    }

    // Rewrite any metadata init calls we didn't remove into movs.
    public static void RewriteUnguardedInits(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Call || instruction.Operands is not [StringLiteral { Value: InitializeRuntimeMetadata or InitializeMethod }, var result, var handle, ..])
                continue;

            instruction.OpCode = OpCode.Move;
            instruction.SetOperands(result, handle);
        }
    }
    
    // Removes the lazy-init guards protecting a generic method's inlined RGCTX metadata lookups.
    public static void RunRgctx(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var rgctxOffset = RuntimeLayoutContract.Offset(method.AppContext, "MethodInfo.rgctx_data", method.AppContext.Binary.is32Bit ? MethodRgctxOffset32 : MethodRgctxOffset64);

        var removedAny = false;

        foreach (var guard in cfg.Blocks.ToList())
            removedAny |= TryRemoveRgctxGuard(cfg, guard, rgctxOffset);

        if (removedAny)
            DeadCodeEliminator.Run(cfg);
    }

    private static bool TryRemoveRgctxGuard(ISILControlFlowGraph cfg, Block guard, long rgctxOffset)
    {
        if (guard.BlockType != BlockType.TwoWay || guard.Successors.Count != 2
            || guard.Instructions.Count == 0 || guard.Instructions[^1].OpCode != OpCode.ConditionalJump)
            return false;

        var isRgctxGuard = guard.Instructions.Any(i =>
            i.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual
            && (IsRgctxLoad(LoadedMemory(guard, i.Operands[1]), rgctxOffset) && IsZero(i.Operands[2])
                || IsRgctxLoad(LoadedMemory(guard, i.Operands[2]), rgctxOffset) && IsZero(i.Operands[1])));

        if (!isRgctxGuard)
            return false;

        var first = guard.Successors[0];
        var second = guard.Successors[1];

        // treat region calls as init boilerplate, exactly as the class-init flag test does
        return TryExcise(cfg, guard, first, second, true)
            || TryExcise(cfg, guard, second, first, true);
    }

    private static bool IsRgctxLoad(IOperand? operand, long rgctxOffset) =>
        operand is MemoryOperand { Index: null, Scale: 0, Base: LocalVariable { Type: RuntimeMethodInfoAnalysisContext } } memory
        && memory.Addend == rgctxOffset;

    /// <summary>
    /// The memory operand an instruction reads, directly or through a local that a Move earlier in the same block
    /// loaded (a load/test pair, which is how ARM lifts <c>ldrb w8, [x0, #off]; tbnz w8, #0</c>). x86 tests memory
    /// in place, so the direct form covers it.
    /// </summary>
    private static MemoryOperand? LoadedMemory(Block block, IOperand operand)
    {
        if (operand is MemoryOperand direct)
            return direct;

        if (operand is not LocalVariable local)
            return null;

        foreach (var instruction in block.Instructions)
        {
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable destination, MemoryOperand loaded] } && ReferenceEquals(destination, local))
                return loaded;
        }

        return null;
    }

    private static bool IsZero(IOperand operand) => operand is Immediate { Value: 0 };

    public static void Run(ISILControlFlowGraph cfg, long initialisedFlagOffset, long cctorOffset = CctorFinishedOffset, bool allowLegacyCandidate = true, long initializedMask = 1)
    {
        var removedAny = false;

        foreach (var guard in cfg.Blocks.ToList())
            removedAny |= TryRemoveGuard(cfg, guard, initialisedFlagOffset, cctorOffset, allowLegacyCandidate, initializedMask);

        removedAny |= RemoveBareClassInitCalls(cfg);

        if (removedAny)
        {
            cfg.RemoveUnreachableBlocks();
            DeadCodeEliminator.Run(cfg);
        }
    }

    // wasm keeps the initialized-flag check inside the class-init function, so callers make bare unguarded
    // calls with no region to excise (just drop the call)
    private static bool RemoveBareClassInitCalls(ISILControlFlowGraph cfg)
    {
        var removedAny = false;

        foreach (var block in cfg.Blocks)
        {
            foreach (var instruction in block.Instructions)
            {
                if (!instruction.IsCall
                    || instruction.Operands[0] is not StringLiteral { Value: ClassInitExport or ClassInitActual or ClassInitCodegen })
                    continue;

                // Class::Init hands its klass back: keep the result defined as that klass, so a register that merges
                // the initialized and the already-initialized paths stays a klass value everywhere
                if (instruction is { OpCode: OpCode.Call, Operands: [_, LocalVariable initResult, var initKlass, ..] })
                {
                    instruction.OpCode = OpCode.Move;
                    instruction.SetOperands(initResult, initKlass);
                }
                else
                {
                    instruction.OpCode = OpCode.Nop;
                    instruction.SetOperands();
                }

                removedAny = true;
            }
        }

        return removedAny;
    }

    private static bool TryRemoveGuard(ISILControlFlowGraph cfg, Block guard, long initialisedFlagOffset, long cctorOffset, bool allowLegacyCandidate, long initializedMask)
    {
        if (guard.BlockType != BlockType.TwoWay || guard.Successors.Count != 2
            || guard.Instructions.Count == 0 || guard.Instructions[^1].OpCode != OpCode.ConditionalJump)
            return false;

        // see if we're checking Il2CppClass::initialized_and_no_error
        // that means this is runtime_init boilerplate and we can drop the block
        // The bitfield byte moved between Il2CppClass layouts (0x135 on v27-v29 builds, 0x132 on the v31 layout
        // shipped by late 2021.3/2022.3), so accept either candidate for the pointer size
        var initialisedFlagTest = guard.Instructions.Any(i => i.OpCode == OpCode.And
            && i.Operands is [_, var flagOperand, { } mask]
            && LoadedMemory(guard, flagOperand) is { Index: null, Scale: 0, Base: LocalVariable } flag
            && initialisedFlagOffset >= 0 && (flag.Addend == initialisedFlagOffset || allowLegacyCandidate && flag.Addend == initialisedFlagOffset - 3)
            && mask is Immediate { Value: var maskValue } && maskValue == initializedMask)
            // or Il2CppClass::cctor_finished (0xE0) compared with zero, the other guard codegen emits around the initializer
            || cctorOffset >= 0 && guard.Instructions.Any(i => i.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual && i.Operands is [_, var left, var right]
                && (IsZero(right) && LoadedMemory(guard, left) is { Index: null, Scale: 0, Base: LocalVariable, Addend: var loadedOffset1 } && loadedOffset1 == cctorOffset
                    || IsZero(left) && LoadedMemory(guard, right) is { Index: null, Scale: 0, Base: LocalVariable, Addend: var loadedOffset2 } && loadedOffset2 == cctorOffset));

        if (initialisedFlagTest)
            Logging.Logger.VerboseNewline($"init guard candidate {guard.ID}: succ {string.Join(",", guard.Successors.Select(b => b.ID + "[" + string.Join(" | ", b.Instructions.Take(4)) + "]"))}", "InitGuard");

        // Either successor could be the init entry; the other is then the merge.
        var first = guard.Successors[0];
        var second = guard.Successors[1];

        var testsGlobalFlag = guard.Instructions.Any(i => i.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual && i.Operands.Count == 3
            && (i.Operands[1] is MemoryOperand { IsConstant: true } || i.Operands[2] is MemoryOperand { IsConstant: true }
                || LoadedMemory(guard, i.Operands[1]) is { IsConstant: true } || LoadedMemory(guard, i.Operands[2]) is { IsConstant: true }));
        if (testsGlobalFlag)
            Logging.Logger.VerboseNewline($"guard {guard.ID} tests a global flag; successors {first.ID}[{string.Join(" | ", first.Instructions)}] / {second.ID}[{string.Join(" | ", second.Instructions)}]", "InitGuard");

        var excisedFirst = TryExcise(cfg, guard, first, second, initialisedFlagTest);
        if (initialisedFlagTest)
            Logging.Logger.VerboseNewline($"init guard {guard.ID}: excise via {first.ID} -> {excisedFirst}", "InitGuard");
        if (excisedFirst || TryExcise(cfg, guard, second, first, initialisedFlagTest))
            return true;

        // The compiler may share one init block between several guards on the same flag (tail merging), so the
        // region has other predecessors and cannot be excised outright: bypass it from this guard instead, and let
        // the block fall away once every guard has been folded.
        if ((testsGlobalFlag || initialisedFlagTest) && (TryBypass(cfg, guard, first, second, initialisedFlagTest) || TryBypass(cfg, guard, second, first, initialisedFlagTest)))
            return true;

        // Last resort for an initialized test: the compiler duplicated the work that follows the initializer onto
        // both paths (tail duplication), so the init path is the other path plus the init call. Taking the guard as
        // "already initialized" keeps exactly the code the other path runs.
        // The same holds for a method's own s_Il2CppMethodInitialized global: its init path only initializes metadata
        return (initialisedFlagTest || testsGlobalFlag) && (ForceBypass(cfg, guard, first, second, testsGlobalFlag) || ForceBypass(cfg, guard, second, first, testsGlobalFlag));
    }

    private static bool ForceBypass(ISILControlFlowGraph cfg, Block guard, Block initEntry, Block other, bool testsGlobalFlag = false)
    {
        if (initEntry == other || initEntry == cfg.EntryBlock || initEntry == cfg.ExitBlock || other == cfg.ExitBlock)
            return false;

        // the init path is recognisable by the class initializer call: in the entry block itself, or in the shared
        // init block a jump-only entry leads to
        var initBlock = initEntry;
        for (var hops = 0; hops < 3 && initBlock.Successors.Count == 1 && initBlock.Instructions.All(i => i.OpCode is OpCode.Nop or OpCode.Jump or OpCode.Phi); hops++)
            initBlock = initBlock.Successors[0];
        // (a method's own s_Il2CppMethodInitialized path initializes runtime metadata rather than a class)
        var isInitPath = initBlock.Instructions.Any(i => i.IsCall && i.Operands is [StringLiteral { Value: ClassInitExport or ClassInitActual or ClassInitCodegen }, ..])
                         || testsGlobalFlag && initBlock.Instructions.Any(i => i.IsCall && i.Operands is [StringLiteral { Value: InitializeRuntimeMetadata or InitializeMethod }, ..]);
        if (!isInitPath)
            return false;

        // drop the guard -> init edge, repairing the init block's phis
        var edge = initEntry.Predecessors.IndexOf(guard);
        if (edge >= 0)
        {
            foreach (var phi in initEntry.Instructions)
                if (phi.OpCode == OpCode.Phi && 1 + edge < phi.Operands.Count)
                    phi.RemoveOperandAt(1 + edge);
            initEntry.Predecessors.RemoveAt(edge);
        }

        guard.Successors.Remove(initEntry);
        var terminator = guard.Instructions[^1];
        terminator.OpCode = OpCode.Jump;
        terminator.SetOperands(other);
        guard.CalculateBlockType();

        Logging.Logger.VerboseNewline($"init guard {guard.ID}: forced past init block {initEntry.ID} to {other.ID}", "InitGuard");
        return true;
    }

    private static bool IsOne(IOperand operand) => operand is Immediate { Value: 1 };

    private static bool TryBypass(ISILControlFlowGraph cfg, Block guard, Block initEntry, Block merge, bool initialisedFlagTest = false)
    {
        if (initEntry == merge || initEntry == cfg.EntryBlock || initEntry == cfg.ExitBlock)
            return false;

        // a straight-line init block: metadata init call(s) and the flag store, nothing else with an effect
        if (initEntry.Successors.Count != 1 || initEntry.Successors[0] != merge)
            return false;

        var sawMetadataInit = false;
        var sawFlagStore = false;
        var sawClassInit = false;
        if (!ClassifyBlock(initEntry, initialisedFlagTest, ref sawMetadataInit, ref sawClassInit, ref sawFlagStore) || !(sawClassInit || (sawMetadataInit && sawFlagStore)))
            return false;

        if (initEntry.Predecessors.Count <= 1)
        {
            Excise(cfg, guard, initEntry, merge, [initEntry]);
            return true;
        }

        // drop this guard's input from the init block's phis, then unhook the edge
        var predecessorIndex = initEntry.Predecessors.IndexOf(guard);
        if (predecessorIndex < 0)
            return false;

        foreach (var phi in initEntry.Instructions)
            if (phi.OpCode == OpCode.Phi && 1 + predecessorIndex < phi.Operands.Count)
                phi.RemoveOperandAt(1 + predecessorIndex);

        initEntry.Predecessors.RemoveAt(predecessorIndex);
        guard.Successors.Remove(initEntry);

        var terminator = guard.Instructions[^1];
        terminator.OpCode = OpCode.Jump;
        terminator.SetOperands(merge);
        guard.CalculateBlockType();

        Logging.Logger.VerboseNewline($"init guard {guard.ID}: bypassed shared init block {initEntry.ID}", "InitGuard");
        return true;
    }

    private static bool TryExcise(ISILControlFlowGraph cfg, Block guard, Block initEntry, Block merge, bool initialisedFlagTest)
    {
        if (initialisedFlagTest)
            Logging.Logger.VerboseNewline($"init guard {guard.ID}->{initEntry.ID}: trying (merge {merge.ID}, init succ [{string.Join(",", initEntry.Successors.Select(b => b.ID))}])", "InitGuard");

        if (merge == cfg.EntryBlock || merge == cfg.ExitBlock)
        {
            Logging.Logger.VerboseNewline($"init guard {guard.ID}->{initEntry.ID}: merge {merge.ID} is entry/exit", "InitGuard");
            return false;
        }

        if (!TryCollectRegion(cfg, guard, initEntry, merge, initialisedFlagTest, out var region))
            return false;

        Excise(cfg, guard, initEntry, merge, region);
        return true;
    }

    private static bool TryCollectRegion(ISILControlFlowGraph cfg, Block guard, Block initEntry, Block merge,
        bool initialisedFlagTest, out HashSet<Block> region)
    {
        region = [];

        if (initEntry == merge || initEntry == guard)
        {
            Logging.Logger.VerboseNewline($"init guard {guard.ID}->{initEntry.ID}: entry is merge/guard", "InitGuard");
            return false;
        }

        var sawMetadataInit = false;
        var sawClassInit = false;
        var sawFlagStore = false;
        var reconverges = false;

        var queue = new Queue<Block>();
        queue.Enqueue(initEntry);

        while (queue.Count > 0)
        {
            var block = queue.Dequeue();

            if (block == merge)
            {
                reconverges = true;
                continue;
            }

            // The region must not run into the method boundary or loop back through the guard.
            if (block == cfg.EntryBlock || block == cfg.ExitBlock || block == guard)
            {
                Logging.Logger.VerboseNewline($"init guard {guard.ID}->{initEntry.ID}: region reached entry/exit/guard at block {block.ID}", "InitGuard");
                return false;
            }

            if (!region.Add(block))
                continue;

            if (!ClassifyBlock(block, initialisedFlagTest, ref sawMetadataInit, ref sawClassInit, ref sawFlagStore))
                return false;

            foreach (var successor in block.Successors)
            {
                if (!IsThrowBlock(successor))
                    queue.Enqueue(successor);
            }
        }

        if (!reconverges || !(sawClassInit || (sawMetadataInit && sawFlagStore)))
        {
            Logging.Logger.VerboseNewline($"init guard {guard.ID}->{initEntry.ID}: reconverges={reconverges} classInit={sawClassInit} metadataInit={sawMetadataInit} flagStore={sawFlagStore} region=[{string.Join(" | ", region.SelectMany(b => b.Instructions))}]", "InitGuard");
            return false;
        }

        var collected = region;
        foreach (var block in collected)
        {
            if (block.Predecessors.Any(predecessor => predecessor != guard && !collected.Contains(predecessor)))
            {
                Logging.Logger.VerboseNewline($"init guard {guard.ID}->{initEntry.ID}: block {block.ID} has predecessors outside the region (shared init block)", "InitGuard");
                return false;
            }
            if (block.Successors.Any(successor => successor != merge && !collected.Contains(successor) && !IsThrowBlock(successor)))
            {
                Logging.Logger.VerboseNewline($"init guard {guard.ID}->{initEntry.ID}: block {block.ID} has successors outside the region [{string.Join(",", block.Successors.Select(b => b.ID))}] merge {merge.ID}", "InitGuard");
                return false;
            }
        }

        // nothing computed inside the region may be needed after it (the compiler parks spills and hoisted loads on
        // the init path too, and deleting those would leave their readers with no definition)
        var regionDefinitions = new HashSet<LocalVariable>();
        foreach (var block in region)
            foreach (var instruction in block.Instructions)
                if (instruction.Destination is LocalVariable defined)
                    regionDefinitions.Add(defined);

        foreach (var block in cfg.Blocks)
        {
            if (region.Contains(block))
                continue;

            foreach (var instruction in block.Instructions)
            {
                // the merge's own phis lose their region input in the excision, so they are not escapes
                if (instruction.OpCode == OpCode.Phi && ReferenceEquals(block, merge))
                    continue;

                for (var i = 0; i < instruction.Operands.Count; i++)
                {
                    if (i == 0 && ReferenceEquals(instruction.Destination, instruction.Operands[0]))
                        continue;

                    var used = instruction.Operands[i] switch
                    {
                        LocalVariable local => local,
                        MemoryOperand { Base: LocalVariable memoryBase } => memoryBase,
                        AddressOf { Target: LocalVariable addressed } => addressed,
                        _ => null
                    };

                    if (used != null && regionDefinitions.Contains(used))
                    {
                        Logging.Logger.VerboseNewline($"init guard {guard.ID}->{initEntry.ID}: value {used} defined in the region is used outside by {instruction}", "InitGuard");
                        return false;
                    }
                }
            }
        }

        Logging.Logger.VerboseNewline($"init guard {guard.ID}->{initEntry.ID}: region [{string.Join(",", region.Select(b => b.ID))}] excised", "InitGuard");
        return true;
    }

    // A region block is acceptable only if every instruction is intra-region control flow, an init
    // call, the flag store, or otherwise side-effect-free (writes a local, not memory). A managed call
    // or any other store would have an effect we cannot silently drop, so it disqualifies the region.
    private static bool ClassifyBlock(Block block, bool initialisedFlagTest, ref bool sawMetadataInit, ref bool sawClassInit, ref bool sawFlagStore)
    {
        foreach (var instruction in block.Instructions)
        {
            switch (instruction.OpCode)
            {
                case OpCode.Jump:
                case OpCode.Phi: // a merge of values, no effect
                    break;

                // the compiler duplicates a null check of the freshly loaded static onto the init path; the same check
                // guards the merged path too, so a branch straight into a throw block is nothing the excision loses
                case OpCode.ConditionalJump when instruction.Operands is [Block jumpTarget, ..] && IsThrowBlock(jumpTarget):
                    break;

                // Behind an initialized_and_no_error test the callee is the class initializer, even if we didn't resolve it.
                // If we didn't, that's fine, just skip.
                case OpCode.Call or OpCode.CallVoid when initialisedFlagTest:
                    sawClassInit = true;
                    break;

                case OpCode.Call or OpCode.CallVoid:
                    if (instruction.Operands is not [StringLiteral { Value: var name }, ..])
                    {
                        Logging.Logger.VerboseNewline($"init guard region rejected: unnamed call {instruction}", "InitGuard");
                        return false;
                    }

                    if (name is InitializeRuntimeMetadata or InitializeMethod)
                        sawMetadataInit = true;
                    else if (name is ClassInitExport or ClassInitActual or ClassInitCodegen)
                        sawClassInit = true;
                    else
                    {
                        Logging.Logger.VerboseNewline($"init guard region rejected: runtime call {instruction} in block {block.ID}", "InitGuard");
                        return false;
                    }

                    break;

                case OpCode.Move when instruction.Operands is [MemoryOperand { IsConstant: true }, _]:
                    sawFlagStore = true;
                    break;

                default:
                    if (!IsSideEffectFree(instruction))
                    {
                        Logging.Logger.VerboseNewline($"init guard region rejected: side effect {instruction} in block {block.ID}", "InitGuard");
                        return false;
                    }
                    break;
            }
        }

        return true;
    }

    // True for instructions that only compute a value into a local (or do nothing). A store - any
    // instruction whose destination operand is a memory or field reference rather than a local - is
    // excluded, as is anything that transfers control or merges values (phi/return/indirect).
    // A block that only raises: its last real instruction is a throw and nothing flows on from it
    private static bool IsThrowBlock(Block block) =>
        block.Instructions.LastOrDefault(i => i.OpCode is not (OpCode.Nop or OpCode.Return)) is { OpCode: OpCode.Throw }
        && block.Successors.All(successor => successor.Instructions.Count == 0 || successor.Successors.Count == 0);

    private static bool IsSideEffectFree(Instruction instruction) =>
        instruction.OpCode switch
        {
            OpCode.Nop => true,
            OpCode.Move or OpCode.Convert or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.Modulo
                or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.And or OpCode.Or or OpCode.Xor
                or OpCode.Not or OpCode.Negate or OpCode.ReadCallResult
                or (>= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual)
                => instruction.Operands is [LocalVariable, ..],
            _ => false,
        };

    internal static void Excise(ISILControlFlowGraph cfg, Block guard, Block initEntry, Block merge, HashSet<Block> region)
    {
        // 1. Repair the merge's phis: drop the inputs from the region's back-edges.
        for (var i = merge.Predecessors.Count - 1; i >= 0; i--)
        {
            if (!region.Contains(merge.Predecessors[i]))
                continue;

            foreach (var phi in merge.Instructions)
                if (phi.OpCode == OpCode.Phi && 1 + i < phi.Operands.Count)
                    phi.RemoveOperandAt(1 + i);

            merge.Predecessors.RemoveAt(i);
        }

        // 2. Fold the guard so it goes straight to the merge.
        guard.Successors.Remove(initEntry);
        initEntry.Predecessors.Remove(guard);

        var terminator = guard.Instructions[^1];
        terminator.OpCode = OpCode.Jump;
        terminator.SetOperands(merge);
        guard.CalculateBlockType();

        // 3. Delete the region. 
        foreach (var block in region)
        {
            foreach (var successor in block.Successors)
                successor.Predecessors.Remove(block);
            foreach (var predecessor in block.Predecessors)
                predecessor.Successors.Remove(block);

            block.Successors.Clear();
            block.Predecessors.Clear();
            cfg.Blocks.Remove(block);
        }
    }
}
