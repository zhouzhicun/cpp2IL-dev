using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Keep a selection of exact metadata types as System.Type values instead of erasing it into native integers.</summary>
internal static class TypeHandleMergeRecovery
{
    internal static bool Run(MethodAnalysisContext method) => Run(method,
        address => MetadataResolver.ResolveUsageValue(method.AppContext, address) as TypeAnalysisContext);

    internal static bool Run(MethodAnalysisContext method, System.Func<ulong, TypeAnalysisContext?> readSlot)
    {
        var cfg = method.ControlFlowGraph!;
        var definitions = cfg.Instructions.Where(i => i.Destination is LocalVariable)
            .GroupBy(i => (LocalVariable)i.Destination!).ToDictionary(g => g.Key, g => g.ToArray());
        var changed = false;
        foreach (var call in cfg.Instructions.ToArray())
        {
            if (call is not { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { DeclaringType.FullName: "System.Type", Name: "GetTypeFromHandle" }, var result, var argument] }) continue;
            // IL2CPP's type handle is loaded from a metadata slot. No dynamic object's klass qualifies here.
            var root = argument is MemoryOperand { Base: LocalVariable slot, Index: null, Addend: 0, Scale: 0 } ? slot : argument as LocalVariable;
            if (root == null) continue;
            var selected = new HashSet<LocalVariable>(); var active = new HashSet<LocalVariable>();
            var proven = new HashSet<(LocalVariable Local, int Dereferences)>();
            var dereferences = new Dictionary<Instruction, LocalVariable>(); var leaves = 0;
            var slotValues = new Dictionary<Instruction, TypeAnalysisContext>();
            var levels = new Dictionary<LocalVariable, int>();
            bool Prove(LocalVariable local, int dereferenceCount = 0)
            {
                if (dereferenceCount > 1) return false;
                if (levels.TryGetValue(local, out var priorLevel) && priorLevel != dereferenceCount) return false;
                levels[local] = dereferenceCount;
                if (proven.Contains((local, dereferenceCount))) return true;
                if (!active.Add(local)) return false; // reject cycles rather than assume a grounded phi
                if (local.ParameterIndex >= 0 || !definitions.TryGetValue(local, out var writes)) return false;
                foreach (var write in writes)
                {
                    if (write is not { OpCode: OpCode.Move, IntegerMoveWidth: 0 or 64, Operands: [_, var source] }
                        || write.NativeMemoryAccess is { Ordered: true }) return false;
                    if (dereferenceCount == 0 && source is TypeAnalysisContext exact && !LocalVariables.IsMetadataHandle(exact)) leaves++;
                    else if (dereferenceCount == 1 && source is Immediate address && readSlot(address.UnsignedValue) is { } value
                        && !LocalVariables.IsMetadataHandle(value))
                    {
                        slotValues[write] = value;
                        leaves++;
                    }
                    else if (source is LocalVariable copied && Prove(copied, dereferenceCount)) { }
                    else if (source is MemoryOperand { Base: LocalVariable slotValue, Index: null, Addend: 0, Scale: 0 }
                        && write.MemoryAccessSize is 0 or 8 && Prove(slotValue, dereferenceCount + 1)) dereferences[write] = slotValue;
                    else return false;
                }
                active.Remove(local); selected.Add(local); proven.Add((local, dereferenceCount));
                return true;
            }
            if (!Prove(root, argument is MemoryOperand ? 1 : 0) || leaves == 0) continue;
            // Only copies and this handle conversion may consume the changed representation.
            if (cfg.Instructions.Any(i => !ReferenceEquals(i, call)
                    && Patterns.MatchContext.ReadLocals(i).Any(selected.Contains)
                    && !(i.OpCode == OpCode.Move && i.Destination is LocalVariable d && selected.Contains(d)))) continue;
            foreach (var local in selected) local.Type = method.AppContext.SystemTypes.SystemTypeType;
            foreach (var (load, type) in slotValues) load.SetOperand(1, type);
            foreach (var (load, slotValue) in dereferences) load.SetOperand(1, slotValue);
            call.OpCode = OpCode.Move; call.SetOperands(result, root); changed = true;
        }
        return changed;
    }
}
