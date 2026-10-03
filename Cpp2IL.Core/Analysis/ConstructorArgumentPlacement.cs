using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Place a pure aggregate argument before the allocation at which IL emission fuses its constructor.</summary>
internal static class ConstructorArgumentPlacement
{
    internal static bool TryFind(MethodAnalysisContext method, Instruction pack, out Block block, out Instruction before)
    {
        var cfg = method.ControlFlowGraph!;
        var sites = new Dictionary<Instruction, Block>();
        var definitions = new Dictionary<LocalVariable, Instruction>();
        var multiple = new HashSet<LocalVariable>();
        foreach (var current in cfg.Blocks)
        foreach (var instruction in current.Instructions)
        {
            sites[instruction] = current;
            if (instruction.Destination is LocalVariable local)
            {
                if (definitions.ContainsKey(local)) multiple.Add(local);
                definitions[local] = instruction;
            }
        }
        block = sites[pack]; before = pack;
        var allocations = new HashSet<Instruction>();
        var indirectArgument = false;
        foreach (var call in cfg.Instructions)
        {
            if (!call.IsCall || call.Operands[0] is not MethodAnalysisContext { Name: ".ctor" } callee) continue;
            // A value-type constructor initializes existing storage at the call. It does not
            // fuse with an earlier object allocation, so its arguments stay at their native site.
            if (callee.DeclaringType?.IsValueType == true) continue;
            var receiver = call.OpCode == OpCode.CallVoid ? 1 : 2;
            var arguments = call.Operands.Skip(receiver + 1).Take(callee.Parameters.Count)
                .Where(arg => ReferenceEquals(Root(arg), pack)).ToList();
            if (arguments.Count == 0) continue;
            indirectArgument |= arguments.Any(arg => !ReferenceEquals(arg, pack.Destination));
            if (Root(call.Operands[receiver]) is not { OpCode: OpCode.Newobj } allocation) return false;
            allocations.Add(allocation);
        }
        if (allocations.Count == 0) return true;
        if (allocations.Count != 1) return false;
        var newobj = allocations.Single();
        var allocationBlock = sites[newobj];
        var dominance = new DominatorInfo(cfg);
        bool Earlier(Instruction a, Instruction b) => sites[a] == sites[b]
            ? sites[a].Instructions.IndexOf(a) < sites[b].Instructions.IndexOf(b)
            : dominance.Dominates(sites[a], sites[b]);
        if (Earlier(pack, newobj)) return true;
        if (!Earlier(newobj, pack)) return false;
        // Moving the producer alone cannot make a later copy available to the fused constructor.
        if (indirectArgument) return false;
        // Native-pointer fields need a separate lifetime/GC proof before their materialization can cross allocation.
        if (pack.Operands[1] is not TypeAnalysisContext type) return false;
        if (pack.OpCode != OpCode.PackFloatAggregate || Utils.Arm64HfaLayout.Get(type) == null)
        {
            if (IntegerPairArgumentRecovery.Layout(type) is not { } layout
                || layout.Any(l => l.Type.FullName is not ("System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char"
                    or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"))) return false;
        }
        foreach (var input in pack.Operands.Skip(2))
        {
            if (input is Immediate or FloatLiteral or DoubleLiteral) continue;
            if (input is not LocalVariable local || multiple.Contains(local)) return false;
            if (local.Type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                || local.Type?.FullName is "System.IntPtr" or "System.UIntPtr") return false;
            if (definitions.TryGetValue(local, out var definition))
            {
                if (!Earlier(definition, newobj)) return false;
            }
            else if (!method.ParameterLocals.Contains(local)) return false;
            // An SSA name with mutable interior fields is not a stable captured value merely because it has one def.
            if (cfg.Instructions.Any(i => i.Operands.Any(o => o is AddressOf { Target: LocalVariable addressed } && ReferenceEquals(addressed, local)
                    || o is AddressOf { Target: FieldReference f } && ReferenceEquals(f.Local, local)
                    || o is MemoryOperand { Base: LocalVariable memoryBase } && ReferenceEquals(memoryBase, local))
                || i is { OpCode: OpCode.Move, Operands: [FieldReference stored, _] } && ReferenceEquals(stored.Local, local)
                || i.IsCall && i.Operands[0] is MethodAnalysisContext { IsStatic: false }
                    && ReferenceEquals(i.Operands[i.OpCode == OpCode.CallVoid ? 1 : 2], local))) return false;
        }
        block = allocationBlock; before = newobj;
        return true;

        Instruction? Root(IOperand operand)
        {
            var seen = new HashSet<LocalVariable>();
            while (operand is LocalVariable local && seen.Add(local) && !multiple.Contains(local) && definitions.TryGetValue(local, out var d))
            {
                if (d is { OpCode: OpCode.Move, Operands: [_, var source] }) { operand = source; continue; }
                return d;
            }
            return null;
        }
    }
}
