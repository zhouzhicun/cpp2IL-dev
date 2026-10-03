using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// A tail-merged virtual call: several paths each load a different vtable entry of the same (or a related) class
/// and share one indirect call, the target travelling through a phi. Each entry resolves on its own, so the call is
/// split per target (see <see cref="DispatchSplitter"/>); when every entry names the same method it is one direct call.
/// </summary>
public static class MultiTargetVirtualCall
{
    private const long LegacyVTableOffset64 = 0x138;

    public static void Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8)
            return;

        var cfg = method.ControlFlowGraph!;
        var definitions = new Dictionary<LocalVariable, Instruction>();
        var homeBlock = new Dictionary<Instruction, Block>();
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
            {
                homeBlock[instruction] = block;
                if (instruction.Destination is LocalVariable destination)
                    definitions[destination] = instruction;
            }

        var changed = false;
        foreach (var block in cfg.Blocks.ToList())
        {
            foreach (var instruction in block.Instructions.ToList())
            {
                if (instruction.OpCode != OpCode.IndirectCall || instruction.Operands[0] is not LocalVariable target
                    || InterfaceDispatchRecovery.ChaseCopies(definitions, target) is not { OpCode: OpCode.Phi } topPhi)
                    continue;

                var leaves = new Dictionary<Instruction, (int Slot, MethodAnalysisContext Method)>();
                var phis = new List<Instruction>();
                if (!Collect(method, topPhi, definitions, leaves, phis, []) || leaves.Count == 0)
                    continue;

                var targets = new SortedDictionary<int, MethodAnalysisContext>();
                foreach (var (_, leaf) in leaves)
                    targets.TryAdd(leaf.Slot, leaf.Method);

                var distinct = targets.Values.Select(m => m.FullName).Distinct().Count();
                if (distinct == 1)
                {
                    // the same method on every path: one direct call
                    var resolved = targets.Values.First();
                    InterfaceDispatchRecovery.RewriteDispatch(method, instruction, block, new InterfaceDispatchRecovery.Match(resolved, topPhi, homeBlock[topPhi], topPhi, target), definitions);
                    Logging.Logger.VerboseNewline($"merged virtual call in {method.FullName}: {resolved.FullName} over {leaves.Count} entries", "VCall");
                    changed = true;
                    continue;
                }

                var leafKeys = leaves.ToDictionary(kv => kv.Key, kv => (IOperand)new Immediate(kv.Value.Slot));
                if (!DispatchSplitter.Split(method, instruction, block, topPhi, phis, [], leafKeys, targets,
                        resolved => new InterfaceDispatchRecovery.Match(resolved, topPhi, homeBlock[topPhi], topPhi, target), definitions, homeBlock))
                    continue;

                Logging.Logger.VerboseNewline($"multi-target virtual call in {method.FullName}: slots [{string.Join(",", targets.Keys)}] -> [{string.Join(", ", targets.Values.Select(m => m.Name))}]", "VCall");
                changed = true;
            }
        }

        // a vtable entry's method pointer read but never called through (a duplicate the compiler hoisted, a stale
        // register): the slot's method as a handle, so the load does not survive as raw memory
        var calledTargets = new HashSet<LocalVariable>();
        var uniqueDefinitions = cfg.Instructions.Where(i => i.Destination is LocalVariable).GroupBy(i => (LocalVariable)i.Destination!)
            .Where(g => g.Count() == 1).ToDictionary(g => g.Key, g => g.Single());
        foreach (var instruction in cfg.Instructions)
            if (instruction.OpCode is OpCode.IndirectCall or OpCode.IndirectJump && instruction.Operands[0] is LocalVariable calledThrough)
                calledTargets.Add(calledThrough);
        foreach (var instruction in cfg.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable loaded, MemoryOperand { Index: null, Scale: 0, Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: { } owner } } } load] }
                || calledTargets.Contains(loaded) || load.Addend < RuntimeLayoutContract.Offset(method.AppContext, "Il2CppClass.vtable", LegacyVTableOffset64) || (load.Addend - RuntimeLayoutContract.Offset(method.AppContext, "Il2CppClass.vtable", LegacyVTableOffset64)) % 16 != 0)
                continue;
            if (owner is GenericParameterTypeAnalysisContext { ConstraintTypes: { Count: > 0 } constraints } && constraints.FirstOrDefault(c => !c.IsInterface) is { } bound)
                owner = bound;
            if (MetadataResolver.ResolveVTableSlot(method.AppContext, owner, (int)((load.Addend - RuntimeLayoutContract.Offset(method.AppContext, "Il2CppClass.vtable", LegacyVTableOffset64)) / 16)) is not { } entryMethod
                || (entryMethod.DeclaringType?.DeclaringAssembly ?? method.DeclaringType?.DeclaringAssembly) is not { } assembly)
                continue;
            instruction.SetOperand(1, new RuntimeMethodInfoAnalysisContext(NativeVirtualCallContract.Declaration(entryMethod), assembly)
                { RequiresVirtualDispatch = true, VirtualDispatchReceiver = NativeVirtualCallContract.ReceiverOfClassHeader(load.Base, uniqueDefinitions) });
            changed = true;
        }

        if (changed)
            DeadCodeEliminator.Run(method);
    }

    // leaves: loads of a vtable entry's method pointer off a typed klass, resolved to the slot's method
    private static bool Collect(MethodAnalysisContext method, Instruction phi, Dictionary<LocalVariable, Instruction> definitions,
        Dictionary<Instruction, (int, MethodAnalysisContext)> leaves, List<Instruction> phis, HashSet<Instruction> visited)
    {
        if (!visited.Add(phi))
            return false;
        phis.Add(phi);

        foreach (var input in phi.Operands.Skip(1))
        {
            if (input is not LocalVariable local || InterfaceDispatchRecovery.ChaseCopies(definitions, local) is not { } definition)
                return false;
            if (leaves.ContainsKey(definition))
                continue;

            switch (definition)
            {
                case { OpCode: OpCode.Phi }:
                    if (!Collect(method, definition, definitions, leaves, phis, visited))
                        return false;
                    break;
                case { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: { } owner } } } load] }
                    when load.Addend >= RuntimeLayoutContract.Offset(method.AppContext, "Il2CppClass.vtable", LegacyVTableOffset64) && (load.Addend - RuntimeLayoutContract.Offset(method.AppContext, "Il2CppClass.vtable", LegacyVTableOffset64)) % 16 == 0:
                {
                    var slot = (int)((load.Addend - RuntimeLayoutContract.Offset(method.AppContext, "Il2CppClass.vtable", LegacyVTableOffset64)) / 16);
                    if (owner is GenericParameterTypeAnalysisContext { ConstraintTypes: { Count: > 0 } constraints } && constraints.FirstOrDefault(c => !c.IsInterface) is { } bound)
                        owner = bound;
                    if (MetadataResolver.ResolveVTableSlot(method.AppContext, owner, slot) is not { } resolved)
                        return false;
                    leaves[definition] = (slot, resolved);
                    break;
                }
                default:
                    return false;
            }
        }

        return true;
    }
}
