using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// A box whose class is chosen by the path taken to it: <c>object r = cond ? (object)d : (object)l</c> compiles to one
/// <c>il2cpp_value_box</c> at the merge point whose klass argument is loaded through a usage global each predecessor
/// picked (post-SSA: the base local is assigned a different usage address in each predecessor). No single type fits
/// that box, so it is sunk into the predecessors, one <see cref="OpCode.Box"/> of the class that path selected each.
/// Runs after SSA removal.
/// </summary>
public static class PathDependentBoxRecovery
{
    private static readonly HashSet<string> BoxHelpers = ["il2cpp_vm_object_box", "il2cpp_object_box"];

    public static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var libContext = method.AppContext.LibCpp2IlContext;
        var changed = false;

        foreach (var block in cfg.Blocks.ToList())
        {
            for (var index = 0; index < block.Instructions.Count; index++)
            {
                var call = block.Instructions[index];
                if (call.OpCode != OpCode.Call
                    || call.Operands is not [StringLiteral { Value: var helper }, LocalVariable result, var klassOperand, var valueOperand, ..]
                    || !BoxHelpers.Contains(helper))
                    continue;

                if (KlassBase(block, index, klassOperand) is not { } klassBase)
                    continue;

                // everything before the box in its block must be reorderable ahead of it: pure local computations
                if (block.Instructions.Take(index).Any(i => i.OpCode == OpCode.Phi || i.IsCall || i.Destination is not LocalVariable))
                    continue;
                if (block.Predecessors.Count < 2 || block.Predecessors.Any(p => p.Successors.Count != 1 || p.Instructions.Count == 0))
                    continue;

                var plan = new List<(Block Predecessor, TypeAnalysisContext BoxedType, IOperand Value)>();
                foreach (var predecessor in block.Predecessors)
                {
                    if (LastDefinition(predecessor, klassBase) is not { OpCode: OpCode.Move, Operands: [_, var klassSource] }
                        || ClassAt(method, libContext, klassSource) is not { IsValueType: true } boxedType)
                        break;

                    IOperand value = valueOperand switch
                    {
                        AddressOf { Target: LocalVariable addressed } => addressed,
                        LocalVariable pointer when LastDefinition(predecessor, pointer) is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: LocalVariable pointee }] } => pointee,
                        LocalVariable pointer => new MemoryOperand(pointer, null, 0, 0),
                        _ => valueOperand
                    };
                    plan.Add((predecessor, boxedType, value));
                }

                if (plan.Count != block.Predecessors.Count || plan.Select(p => p.BoxedType.FullName).Distinct().Count() < 2)
                    continue;

                foreach (var (predecessor, boxedType, value) in plan)
                {
                    var box = new Instruction(-1, OpCode.Box, result, boxedType, value);
                    var terminator = predecessor.Instructions[^1].OpCode is OpCode.Jump or OpCode.ConditionalJump ? 1 : 0;
                    predecessor.Instructions.Insert(predecessor.Instructions.Count - terminator, box);
                }

                Logging.Logger.VerboseNewline($"path-dependent box in {method.DeclaringType?.Name}::{method.Name}: {call} -> {string.Join(" | ", plan.Select(p => $"b{p.Predecessor.ID}: {p.BoxedType.FullName}"))}", "Unbox");
                call.OpCode = OpCode.Nop;
                call.SetOperands();
                result.Type ??= method.AppContext.SystemTypes.SystemObjectType;
                changed = true;
            }
        }

        return changed;
    }

    // The local whose per-path value selects the class: [base] directly, or a local the block loads from [base] first
    private static LocalVariable? KlassBase(Block block, int callIndex, IOperand klassOperand)
    {
        switch (klassOperand)
        {
            case MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable direct }:
                return direct;
            case LocalVariable loaded:
                for (var i = callIndex - 1; i >= 0; i--)
                {
                    var instruction = block.Instructions[i];
                    if (instruction.Destination is LocalVariable defined && ReferenceEquals(defined, loaded))
                        return instruction is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable through }] } ? through : null;
                }
                return null;
            default:
                return null;
        }
    }

    private static Instruction? LastDefinition(Block block, LocalVariable local)
    {
        for (var i = block.Instructions.Count - 1; i >= 0; i--)
            if (block.Instructions[i].Destination is LocalVariable defined && ReferenceEquals(defined, local))
                return block.Instructions[i];
        return null;
    }

    // the class a usage-global address (or an already resolved typeof) names
    private static TypeAnalysisContext? ClassAt(MethodAnalysisContext method, LibCpp2IL.LibCpp2IlContext libContext, IOperand source)
    {
        switch (source)
        {
            case RuntimeClassTypeAnalysisContext runtimeClass:
                return runtimeClass.RepresentedType;
            case TypeAnalysisContext type:
                return type;
            case Immediate { Value: not 0 } address:
                var typeGlobal = libContext.GetTypeGlobalByAddress(address.UnsignedValue);
                return typeGlobal == null || method.DeclaringType == null ? null : method.DeclaringType.AppContext.ResolveIl2CppType(typeGlobal);
            default:
                return null;
        }
    }
}
