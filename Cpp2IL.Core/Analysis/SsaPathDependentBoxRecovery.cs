using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Keep the klass and the value paired across nested SSA merges before a pointer type can erase the choice.</summary>
internal static class SsaPathDependentBoxRecovery
{
    private sealed record Value(IOperand Operand, bool Pointer, IOperand? FrameAddress = null);
    private sealed record Plan(Block Block, TypeAnalysisContext? Type, IOperand? Value, List<Plan>? Inputs,
        FrameScalarBoxRecovery.Capture? Capture = null);

    public static bool Run(MethodAnalysisContext method, System.Func<ulong, TypeAnalysisContext?>? classAt = null)
    {
        classAt ??= address => method.AppContext.LibCpp2IlContext.GetTypeGlobalByAddress(address) is { } global
            ? method.AppContext.ResolveIl2CppType(global) : null;
        var cfg = method.ControlFlowGraph!;
        var definitions = new Dictionary<LocalVariable, (Instruction Instruction, Block Block)>();
        var multiple = new HashSet<LocalVariable>();
        foreach (var block in cfg.Blocks)
            foreach (var instruction in block.Instructions)
                if (instruction.Destination is LocalVariable local)
                {
                    if (definitions.ContainsKey(local)) multiple.Add(local);
                    definitions[local] = (instruction, block);
                }
        var changed = false;
        foreach (var block in cfg.Blocks)
        foreach (var call in block.Instructions.ToList())
        {
            if (call is not { OpCode: OpCode.Call, Operands: [StringLiteral { Value: "il2cpp_vm_object_box" or "il2cpp_object_box" }, LocalVariable result, var klass, var pointer, ..] }) continue;
            var visiting = new HashSet<LocalVariable>();
            var classLoads = new HashSet<Instruction>();
            var context = new MatchContext(method);
            var plan = Build(klass, new Value(pointer, true), block, call);
            if (plan?.Inputs == null) continue;
            var serial = 0;
            LocalVariable Emit(Plan node)
            {
                var local = new LocalVariable("boxedPath", new Register(null, $"BOXPATH_{call.Index}_{serial++}"), method.AppContext.SystemTypes.SystemObjectType);
                method.Locals.Add(local);
                if (node.Inputs == null)
                {
                    var value = node.Capture?.Emit(context) ?? node.Value!;
                    var at = node.Block.Instructions.Count;
                    if (at > 0 && !node.Block.Instructions[at - 1].IsFallThrough) at--;
                    node.Block.Instructions.Insert(at, new Instruction(-1, OpCode.Box, local, node.Type!, value));
                }
                else
                {
                    var inputs = node.Inputs.Select(Emit).Cast<IOperand>().ToList();
                    node.Block.Instructions.Insert(0, new Instruction(-1, OpCode.Phi, [local, .. inputs]));
                }
                return local;
            }
            var boxed = Emit(plan);
            call.OpCode = OpCode.Move;
            call.SetOperands(result, boxed);
            result.Type = method.AppContext.SystemTypes.SystemObjectType;
            changed = true;

            IOperand Follow(IOperand operand)
            {
                var seen = new HashSet<LocalVariable>();
                while (operand is LocalVariable local && seen.Add(local) && !multiple.Contains(local)
                    && definitions.TryGetValue(local, out var def) && def.Instruction is { OpCode: OpCode.Move, Operands: [_, var source] })
                {
                    if (source is MemoryOperand { Index: null, Addend: 0, Scale: 0 }) classLoads.Add(def.Instruction);
                    operand = source;
                }
                return operand;
            }
            Value Select(Value value, Block merge, int edge)
            {
                var seen = new HashSet<LocalVariable>();
                var where = merge;
                var before = merge.Instructions.Count;
                var dominators = new DominatorInfo(cfg);
                while (true)
                {
                    if (value is { Pointer: true, Operand: AddressOf { Target: LocalVariable addressed } })
                    {
                        var frame = FrameSlots.OffsetOf(addressed) != null ? value.Operand : value.FrameAddress;
                        value = new Value(addressed, false, frame); continue;
                    }
                    if (value.Operand is not LocalVariable local || !seen.Add(local) || multiple.Contains(local)
                        || !definitions.TryGetValue(local, out var def)) return value;
                    var index = def.Block.Instructions.IndexOf(def.Instruction);
                    if (ReferenceEquals(def.Block, where) ? index >= before : !dominators.Dominates(def.Block, where)) return value;
                    if (def.Instruction is { OpCode: OpCode.Move, Operands: [_, var source] })
                    { value = new Value(source, value.Pointer, value.FrameAddress); where = def.Block; before = index; continue; }
                    if (def.Instruction.OpCode == OpCode.Phi && ReferenceEquals(def.Block, merge)
                        && edge >= 0 && def.Instruction.Operands.Count == merge.Predecessors.Count + 1)
                    {
                        value = new Value(def.Instruction.Operands[edge + 1], value.Pointer, value.FrameAddress);
                        where = merge.Predecessors[edge]; before = where.Instructions.Count; continue;
                    }
                    return value;
                }
            }
            Plan? Build(IOperand classOperand, Value value, Block at, Instruction? before)
            {
                classOperand = Follow(classOperand);
                if (classOperand is MemoryOperand { Index: null, Addend: 0, Scale: 0, Base: LocalVariable through })
                    classOperand = Follow(through);
                var type = classOperand switch
                {
                    RuntimeClassTypeAnalysisContext runtime => runtime.RepresentedType,
                    TypeAnalysisContext direct => direct,
                    Immediate { Value: > 0 } global => classAt(global.UnsignedValue),
                    _ => null
                };
                if (type is { IsValueType: true })
                {
                    value = Select(value, at, -1);
                    // A proven frame read uses its latest bytes. Otherwise keep the existing typed SSA-value
                    // path (including an address of a value phi); address provenance must not hide its inputs.
                    var address = value.FrameAddress ?? (value.Pointer ? value.Operand : null);
                    if (address != null && FrameScalarBoxRecovery.CaptureAt(context, type, address, at,
                            before == null ? at.Instructions.Count : at.Instructions.IndexOf(before)) is { } capture)
                        return new Plan(at, type, null, null, capture);
                    if (!value.Pointer && value.Operand is LocalVariable { Type: { } valueType } && valueType.FullName == type.FullName)
                        return new Plan(at, type, value.Operand, null);
                    return null;
                }
                if (classOperand is not LocalVariable selected || multiple.Contains(selected) || !visiting.Add(selected)
                    || !definitions.TryGetValue(selected, out var definition) || !ReferenceEquals(definition.Block, at)
                    || definition.Instruction.OpCode != OpCode.Phi || definition.Instruction.Operands.Count != at.Predecessors.Count + 1
                    || at.Predecessors.Count < 2 || at.Predecessors.Any(p => p.Successors.Count != 1)) return null;
                // Moving the allocation to an incoming edge must not cross a call, a load or a store.
                foreach (var instruction in at.Instructions)
                {
                    if (ReferenceEquals(instruction, before)) break;
                    if (instruction.OpCode is OpCode.Nop or OpCode.Phi or OpCode.Jump || classLoads.Contains(instruction)) continue;
                    if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, LocalVariable or TypeAnalysisContext or Immediate or AddressOf] }) continue;
                    return null;
                }
                var children = new List<Plan>();
                for (var edge = 0; edge < at.Predecessors.Count; edge++)
                {
                    var child = Build(definition.Instruction.Operands[edge + 1], Select(value, at, edge), at.Predecessors[edge], null);
                    if (child == null) return null;
                    children.Add(child);
                }
                visiting.Remove(selected);
                return new Plan(at, null, null, children);
            }
        }
        return changed;
    }
}
