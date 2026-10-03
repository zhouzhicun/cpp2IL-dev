using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Unify an addressed frame value and its independently addressed, precisely typed field.</summary>
internal static class FrameInteriorAliasRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var changed = false;
        foreach (var call in cfg.Instructions.Where(i => i.IsCall && i.HasSignatureArguments).ToArray())
        {
            var addressed = call.Operands.OfType<AddressOf>().Select(a => a.Target).OfType<LocalVariable>().Distinct().ToArray();
            foreach (var root in addressed)
            foreach (var child in addressed)
            {
                if (ReferenceEquals(root, child) || FrameSlots.OffsetOf(root) is not { } rootOffset
                    || FrameSlots.OffsetOf(child) is not { } childOffset || childOffset <= rootOffset
                    || rootOffset <= -0x8000 || childOffset >= 0x8000
                    || root.Type is not { IsValueType: true } rootType || child.Type is not { IsValueType: true } childType
                    || method.ParameterLocals.Contains(root) || method.ParameterLocals.Contains(child)
                    || !AddressContract(call, root, rootType) || !AddressContract(call, child, childType)) continue;
                var pointerSize = method.AppContext.Binary.PointerSizeBytes;
                if (Layout(rootType, pointerSize) is not { } layout) continue;
                var fields = layout.Where(f => f.Offset == childOffset - rootOffset && SameType(f.Type, childType)).ToArray();
                if (fields.Length != 1 || !ProvenLifetime(cfg, root, child, rootOffset,
                        TypeSizes.UnboxedSize(rootType, pointerSize))) continue;
                Rewrite(method, root, child, fields[0].Field, (int)(childOffset - rootOffset));
                changed = true;
            }
        }
        return changed;
    }

    private static bool AddressContract(Instruction call, LocalVariable local, TypeAnalysisContext type)
    {
        if (call.Operands[0] is not MethodAnalysisContext target
            || target is ConcreteGenericMethodAnalysisContext { IsPartialInstantiation: true }) return false;
        var first = call.OpCode == OpCode.CallVoid ? 1 : 2;
        for (var i = first; i < call.Operands.Count; i++)
        {
            if (call.Operands[i] is not AddressOf { Target: LocalVariable value } || !ReferenceEquals(value, local)) continue;
            if (!target.IsStatic && i == first) return target.DeclaringType is { } declaring && SameType(type, declaring);
            var parameter = i - first - (target.IsStatic ? 0 : 1);
            if (parameter >= 0 && parameter < target.Parameters.Count
                && target.Parameters[parameter].ParameterType is ByRefTypeAnalysisContext reference)
                return SameType(type, reference.ElementType);
        }
        return false;
    }

    private static List<(long Offset, FieldAnalysisContext Field, TypeAnalysisContext Type)>? Layout(TypeAnalysisContext type, int pointerSize)
    {
        var definition = type is GenericInstanceTypeAnalysisContext instance ? instance.GenericType : type;
        if ((definition.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout
            || definition.Definition is { SpecifiedPackingSize: > 0 } or { ClassSizeIsDefault: false }) return null;
        var fields = GenericInstanceFieldLayout.Layout(type, pointerSize).ToList();
        if (fields.Count == 0 || fields.Count != definition.Fields.Count(f => !f.IsStatic)) return null;
        var extent = TypeSizes.UnboxedSize(type, pointerSize);
        long end = 0;
        foreach (var field in fields.OrderBy(f => f.Offset))
        {
            if (!ProvenStorageType(field.Type, 0) || TypeSizes.SizeAndAlignment(field.Type, pointerSize) is not { Size: > 0 } size
                || field.Offset < end || field.Offset > extent - size.Size) return null;
            end = field.Offset + size.Size;
        }
        return fields;
    }

    private static bool ProvenStorageType(TypeAnalysisContext type, int depth)
    {
        if (depth > 16) return false;
        if (type is GenericParameterTypeAnalysisContext parameter)
            return (parameter.Attributes & GenericParameterAttributes.ReferenceTypeConstraint) != 0
                || parameter.ConstraintTypes.Any(t => t is not GenericParameterTypeAnalysisContext && !t.IsValueType
                    && (t.Attributes & TypeAttributes.Interface) == 0
                    && t.FullName is not ("System.Object" or "System.ValueType" or "System.Enum"));
        if (!type.IsValueType || ScalarMemoryRecovery.IsScalar(type) || type.IsEnumType) return true;
        var generic = type as GenericInstanceTypeAnalysisContext;
        var definition = generic?.GenericType ?? type;
        return definition.Fields.Where(f => !f.IsStatic).All(f => ProvenStorageType(generic == null ? f.FieldType
            : GenericInstantiation.Instantiate(f.FieldType, generic.GenericArguments, []), depth + 1));
    }

    // This late pass only joins complete, unique storage views after SSA removal. A
    // different live version or unresolved access inside the region requires memory SSA.
    // All child uses must follow the containing value's initialization on every path.
    private static bool ProvenLifetime(ISILControlFlowGraph cfg, LocalVariable root, LocalVariable child, long offset, long size)
    {
        if (size <= 0 || size > 4096) return false;
        var homes = cfg.Blocks.SelectMany(b => b.Instructions.Select(i => (Instruction: i, Block: b))).ToDictionary(p => p.Instruction, p => p.Block);
        var instructions = cfg.Instructions;
        var childUses = instructions.Where(i => i.Operands.Any(o => Locals(o).Contains(child))).ToArray();
        if (childUses.Length == 0 || childUses.Any(i => i.OpCode == OpCode.Phi || i.NativeMemoryAccess is { Ordered: true } || i.NativeMemoryLane is { Ordered: true }
                || i.Operands.Any(o => !Supported(o, child)))) return false;
        var initializers = instructions.Where(i => i is { OpCode: OpCode.Move, Operands: [LocalVariable destination, var source] }
            && ReferenceEquals(destination, root) && (source is Immediate { Value: 0 }
                || source is LocalVariable { Type: { } type } && SameType(type, root.Type!))).Select(i => (Origin: i, Implicit: false)).ToList();
        // A value built exclusively by field stores has no whole-value definition. Its
        // zero-initialized child can start the view, provided all parent uses follow it
        // and earlier overlapping cells are only unread native zero stores. Those bytes
        // agree with the existing managed local's default initialization; a nonzero or
        // still-observable earlier value needs a fuller memory model.
        if (!instructions.Any(i => ReferenceEquals(i.Destination, root)))
            initializers.AddRange(instructions.Where(i => i is { OpCode: OpCode.Move,
                Operands: [LocalVariable destination, Immediate { Value: 0 }] } && ReferenceEquals(destination, child))
                .Select(i => (i, true)));
        if (initializers.Count == 0) return false;
        // Do not feed an unrelated unreachable component to the dominator calculation.
        if (cfg.Blocks.Any(b => b.Instructions.Count > 0 && !instructions.Contains(b.Instructions[0]))) return false;
        var dominators = new DominatorInfo(cfg);
        bool Before(Instruction a, Instruction b) => ReferenceEquals(homes[a], homes[b])
            ? homes[a].Instructions.IndexOf(a) < homes[b].Instructions.IndexOf(b) : dominators.Dominates(homes[a], homes[b]);
        var reads = instructions.SelectMany(MatchContext.ReadLocals).ToHashSet();
        var rootUses = instructions.Where(i => i.Operands.Any(o => Locals(o).Contains(root))).ToArray();
        foreach (var (origin, implicitRoot) in initializers)
        {
            if (childUses.Any(i => !ReferenceEquals(i, origin) && !Before(origin, i))
                || implicitRoot && rootUses.Any(i => !Before(origin, i))) continue;
            var safe = true;
            foreach (var instruction in instructions)
            {
                // Earlier storage versions have ended at this whole managed initialization.
                var earlier = Before(instruction, origin);
                if (earlier && !implicitRoot) continue;
                foreach (var operand in instruction.Operands)
                foreach (var local in Locals(operand))
                {
                    if (ReferenceEquals(local, root) || ReferenceEquals(local, child)) continue;
                    if (FrameSlots.OffsetOf(local) is not { } other) continue;
                    var width = Math.Max(instruction.MemoryAccessSize, instruction.AggregateStoreSize);
                    if (width <= 0 && local.Type is { } type) width = (int)TypeSizes.UnboxedSize(type, type.AppContext.Binary.PointerSizeBytes);
                    if (other >= offset ? other - offset < size : width <= 0 || offset - other < width)
                    {
                        if (implicitRoot && earlier && !reads.Contains(local)
                            && instruction is { OpCode: OpCode.Move, Operands: [LocalVariable destination, Immediate { Value: 0 }] }
                            && ReferenceEquals(destination, local) && OrdinaryStoreRange(instruction, width)
                            && width > 0 && other >= offset && other - offset <= size - width) continue;
                        safe = false; break;
                    }
                }
                if (!safe) break;
                if (instruction.OpCode == OpCode.Phi && instruction.Operands.Any(o => Locals(o).Contains(root))) { safe = false; break; }
            }
            if (safe) return true;
        }
        return false;
    }

    private static bool OrdinaryStoreRange(Instruction instruction, long width) => instruction.MemoryAccessSize == width
        && (instruction.NativeMemoryAccess is { Ordered: false } native && native.ByteCount == width
            || instruction.NativeMemoryAccess == null && instruction.NativeMemoryLane is { Ordered: false, ByteCount: 8 } lane
            && lane.ByteCount == width && lane.TransferByteCount is 16 or 32 && lane.Offset >= 0
            && lane.Offset % 8 == 0 && lane.Offset <= lane.TransferByteCount - lane.ByteCount);

    private static bool Supported(IOperand operand, LocalVariable child) => operand switch
    {
        MemoryOperand memory => !Locals(memory).Contains(child),
        AddressOf address => Supported(address.Target, child),
        _ => true
    };

    private static IEnumerable<LocalVariable> Locals(IOperand operand) => operand switch
    {
        LocalVariable local => [local],
        FieldReference field => [field.Local],
        AddressOf address => Locals(address.Target),
        MemoryOperand memory => (memory.Base == null ? [] : Locals(memory.Base)).Concat(memory.Index == null ? [] : Locals(memory.Index)),
        _ => []
    };

    private static bool SameType(TypeAnalysisContext a, TypeAnalysisContext b)
    {
        if (ReferenceEquals(a, b)) return true;
        if (a is GenericInstanceTypeAnalysisContext left && b is GenericInstanceTypeAnalysisContext right)
            return SameType(left.GenericType, right.GenericType) && left.GenericArguments.Count == right.GenericArguments.Count
                && left.GenericArguments.Zip(right.GenericArguments).All(p => SameType(p.First, p.Second));
        if (a is GenericParameterTypeAnalysisContext first && b is GenericParameterTypeAnalysisContext second)
            return ReferenceEquals(first.Owner, second.Owner) && first.Type == second.Type && first.Index == second.Index;
        return a.Definition != null && ReferenceEquals(a.Definition, b.Definition) && ReferenceEquals(a.DeclaringAssembly, b.DeclaringAssembly);
    }

    private static void Rewrite(MethodAnalysisContext method, LocalVariable root, LocalVariable child, FieldAnalysisContext field, int offset)
    {
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            LocalVariable? reference = null;
            FieldReference Interior() => new(field, root, offset);
            LocalVariable Reference()
            {
                if (reference != null) return reference;
                reference = new("frameInterior", new Register(null, "FRAME_INTERIOR_" + method.Locals.Count), new ByRefTypeAnalysisContext(child.Type!));
                method.Locals.Add(reference);
                block.Instructions.Insert(block.Instructions.IndexOf(instruction), new(-1, OpCode.Move, reference, new AddressOf(Interior())));
                return reference;
            }
            IOperand Operand(IOperand operand) => operand switch
            {
                LocalVariable local when ReferenceEquals(local, child) => Interior(),
                FieldReference member when ReferenceEquals(member.Local, child) => new FieldReference(member.Field, Reference(), member.Offset),
                AddressOf address when Locals(address).Contains(child) => new AddressOf(Operand(address.Target)),
                _ => operand
            };
            for (var i = 0; i < instruction.Operands.Count; i++) instruction.SetOperand(i, Operand(instruction.Operands[i]));
        }
    }
}
