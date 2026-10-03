using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Read private frame storage at the box's use point, independently of the version at address creation.</summary>
internal static class FrameScalarBoxRecovery
{
    internal sealed record Plan(Block Block, Instruction? Store, IOperand? Value, List<Plan>? Inputs);

    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var changed = false;
        foreach (var box in cfg.Instructions.Where(i => i.OpCode == OpCode.Box || IsBoxCall(i)).ToArray())
        {
            var context = new MatchContext(method);
            var first = box.OpCode == OpCode.Box ? 0 : 1;
            var home = context.HomeBlock[box];
            var dominators = new DominatorInfo(cfg);
            if (box.Operands.Count < first + 3 || box.Operands[first] is not LocalVariable result
                || Class(box.Operands[first + 1], context, home, home.Instructions.IndexOf(box), dominators, []) is not { } type) continue;
            IOperand pointer = box.Operands[first + 2];
            if (box.OpCode == OpCode.Box && pointer is MemoryOperand { Base: { } address, Index: null, Addend: 0, Scale: 0 }) pointer = address;
            if (CaptureAt(context, type, pointer, home, home.Instructions.IndexOf(box)) is not { } capture) continue;
            var value = capture.Emit(context);
            box.OpCode = OpCode.Box;box.SetOperands(result, type, value);
            result.Type = method.AppContext.SystemTypes.SystemObjectType;
            changed = true;
        }
        return changed;
    }

    internal static Capture? CaptureAt(MatchContext context, TypeAnalysisContext type, IOperand pointer, Block block, int before)
    {
        if (!ScalarMemoryRecovery.IsScalar(type) || !PrivateAddresses(context)) return null;
        var size = TypeSizes.SizeAndAlignment(type, context.Method.AppContext.Binary.PointerSizeBytes)?.Size ?? 0;
        if (size is not (1 or 2 or 4 or 8)) return null;
        var scalar = type.IsEnumType ? type.EnumUnderlyingType : type;
        if (scalar == null) return null;
        var planner = new Planner(context, (int)size, type);
        return planner.Pointer(pointer, block, before, 0) is { } plan ? new Capture(scalar, size, plan) : null;
    }

    // Planning is read-only. Callers commit captures only after all incoming class/value pairs are proven.
    internal sealed record Capture(TypeAnalysisContext Scalar, long Size, Plan Root)
    {
        internal LocalVariable Emit(MatchContext context)
        {
            var method = context.Method;
            var scalar = Scalar; var size = Size;
            // Preserve even noncanonical Boolean storage bits when capturing its single byte.
            var captureType = scalar.FullName == "System.Boolean" ? method.AppContext.SystemTypes.SystemByteType : scalar;
            var serial = 0;
            var captures = new Dictionary<Instruction, LocalVariable>();
            LocalVariable Emit(Plan node)
            {
                if (node.Store != null && captures.TryGetValue(node.Store, out var known)) return known;
                if (node.Inputs is { Count: 1 }) return Emit(node.Inputs[0]);
                var local = new LocalVariable("frameValue", new Register(null, $"BOX_VALUE_{method.Locals.Count}_{serial++}"), captureType);
                method.Locals.Add(local);
                if (node.Inputs != null)
                    node.Block.Instructions.Insert(0, new(-1, OpCode.Phi, [local, ..node.Inputs.Select(Emit)]));
                else
                {
                    var value = node.Value!;
                    Instruction capture;
                    if (value is Immediate immediate)
                        capture = new(-1, OpCode.Move, local, BoxValueRecovery.TruncateConstant(scalar, immediate, size));
                    else if (context.TypeOf(value)?.FullName is "System.Single" or "System.Double"
                        || scalar.FullName is "System.Single" or "System.Double")
                        capture = new(-1, OpCode.Move, local, value); // scalar copies preserve bits, not numeric conversions
                    else capture = new(-1, OpCode.Convert, local, captureType, value);
                    node.Block.Instructions.Insert(node.Block.Instructions.IndexOf(node.Store!) + 1, capture);
                    captures[node.Store!] = local;
                }
                return local;
            }
            return Emit(Root);
        }
    }

    private static bool IsBoxCall(Instruction instruction) => instruction is
        { OpCode: OpCode.Call, Operands: [StringLiteral { Value: "il2cpp_vm_object_box" or "il2cpp_object_box" }, _, _, _, ..] };

    private static TypeAnalysisContext? Class(IOperand operand, MatchContext context, Block block, int before,
        DominatorInfo dominators, HashSet<LocalVariable> seen)
    {
        if (operand is RuntimeClassTypeAnalysisContext runtime) return runtime.RepresentedType;
        if (operand is TypeAnalysisContext type) return type;
        if (operand is not LocalVariable local || seen.Count > 64 || !seen.Add(local) || context.MultiplyDefined.Contains(local)
            || !context.Definitions.TryGetValue(local, out var definition)) return null;
        var home = context.HomeBlock[definition];
        var index = home.Instructions.IndexOf(definition);
        if (ReferenceEquals(home, block) ? index >= before : !dominators.Dominates(home, block)) return null;
        if (definition is { OpCode: OpCode.Move, Operands: [_, var value] })
            return Class(value, context, home, index, dominators, seen);
        if (definition.OpCode != OpCode.Phi || definition.Operands.Count != home.Predecessors.Count + 1) return null;
        TypeAnalysisContext? common = null;
        for (var edge = 0; edge < home.Predecessors.Count; edge++)
        {
            var predecessor = home.Predecessors[edge];
            var candidate = Class(definition.Operands[edge + 1], context, predecessor, predecessor.Instructions.Count, dominators, new(seen));
            if (candidate == null || common != null && candidate.FullName != common.FullName) return null;
            common = candidate;
        }
        return common;
    }

    // An address retained by unknown code could be used to mutate this frame through an alias. Only
    // private address copies/phis and read-only boxing consumers are accepted, including other frame roots.
    private static bool PrivateAddresses(MatchContext context)
    {
        var pointers = new HashSet<LocalVariable>();
        bool Address(IOperand operand) => operand is AddressOf { Target: LocalVariable slot } && FrameSlots.OffsetOf(slot) != null
            || operand is AddressOf { Target: FieldReference { Local: { } owner } } && FrameSlots.OffsetOf(owner) != null
            || operand is LocalVariable local && pointers.Contains(local);
        bool Uses(IOperand? operand) => operand != null && (Address(operand) || operand switch
        {
            MemoryOperand memory => Uses(memory.Base) || Uses(memory.Index),
            FieldReference field => Uses(field.Local),
            AddressOf address => Uses(address.Target),
            ArrayAccess access => Uses(access.Array) || Uses(access.Index),
            ArrayLength length => Uses(length.Array),
            _ => false,
        });
        bool changed;
        do
        {
            changed = false;
            foreach (var instruction in context.Cfg.Instructions)
                if (instruction.Destination is LocalVariable local && instruction.OpCode is OpCode.Move or OpCode.Phi
                    && instruction.Operands.Skip(1).Any(Address)) changed |= pointers.Add(local);
        } while (changed);
        foreach (var instruction in context.Cfg.Instructions)
        for (var i = 0; i < instruction.Operands.Count; i++)
        {
            var operand = instruction.Operands[i];
            if (!Uses(operand) || i == 0 && operand is LocalVariable && instruction.Destination is LocalVariable) continue;
            if (Address(operand) && instruction.OpCode is OpCode.Move or OpCode.Phi
                && instruction.Destination is LocalVariable destination && FrameSlots.OffsetOf(destination) == null) continue;
            if (instruction.OpCode == OpCode.Box && i == 2 && (Address(operand)
                    || operand is MemoryOperand { Base: { } address, Index: null, Addend: 0, Scale: 0 } && Address(address))
                || IsBoxCall(instruction) && i == 3 && Address(operand)) continue;
            return false;
        }
        return true;
    }

    private sealed class Planner(MatchContext context, int width, TypeAnalysisContext boxedType)
    {
        private readonly HashSet<(Block, int, IOperand)> _pointerPath = [];
        private readonly HashSet<(Block, int, long)> _valuePath = [];
        private readonly DominatorInfo _dominators = new(context.Cfg);

        internal Plan? Pointer(IOperand pointer, Block block, int before, int depth)
        {
            if (depth > 64 || !_pointerPath.Add((block, before, pointer))) return null;
            try
            {
                if (pointer is AddressOf { Target: LocalVariable slot } && FrameSlots.OffsetOf(slot) is { } offset)
                    return Value(offset, block, before, depth + 1);
                if (pointer is not LocalVariable local || context.MultiplyDefined.Contains(local)
                    || !context.Definitions.TryGetValue(local, out var definition) || !Available(definition, block, before)) return null;
                if (definition is { OpCode: OpCode.Move, MemoryAccessSize: 0, Operands: [_, var source] })
                    return Pointer(source, block, before, depth + 1);
                if (definition.OpCode != OpCode.Phi) return null;
                var here = ReferenceEquals(context.HomeBlock[definition], block);
                var start = here ? block.Instructions.IndexOf(definition) + 1 : 0;
                if (block.Instructions.Skip(start).Take(before - start).Any(i => Barrier(i, null))) return null;
                if (here && definition.Operands.Count != block.Predecessors.Count + 1) return null;
                var inputs = new List<Plan>();
                for (var edge = 0; edge < block.Predecessors.Count; edge++)
                {
                    var predecessor = block.Predecessors[edge];
                    if (Pointer(here ? definition.Operands[edge + 1] : pointer, predecessor, predecessor.Instructions.Count, depth + 1) is not { } input) return null;
                    inputs.Add(input);
                }
                return inputs.Count == 0 ? null : new(block, null, null, inputs);
            }
            finally { _pointerPath.Remove((block, before, pointer)); }
        }

        private Plan? Value(long offset, Block block, int before, int depth)
        {
            if (depth > 64 || !_valuePath.Add((block, before, offset))) return null;
            try
            {
                for (var i = before - 1; i >= 0; i--)
                {
                    var instruction = block.Instructions[i];
                    if (instruction.OpCode is OpCode.Phi or OpCode.Nop) continue;
                    if (Barrier(instruction, offset)) return null;
                    if (instruction.Destination is LocalVariable written && FrameSlots.OffsetOf(written) is { } start)
                    {
                        var size = System.Math.Max(instruction.MemoryAccessSize, instruction.AggregateStoreSize);
                        if (size <= 0) return null;
                        if (!Overlap(start, size, offset, width)) continue;
                        if (start != offset || size != width || instruction is not { OpCode: OpCode.Move, Operands: [_, var source] }
                            || instruction.MemoryAccessSize != width || instruction.NativeMemoryAccess is { Ordered: true }
                            || instruction.NativeMemoryAccess is { } access && access.ByteCount != width || !Scalar(source, instruction)) return null;
                        return new(block, instruction, source, null);
                    }
                }
                var inputs = new List<Plan>();
                foreach (var predecessor in block.Predecessors)
                {
                    if (Value(offset, predecessor, predecessor.Instructions.Count, depth + 1) is not { } input) return null;
                    inputs.Add(input);
                }
                return inputs.Count == 0 ? null : new(block, null, null, inputs);
            }
            finally { _valuePath.Remove((block, before, offset)); }
        }

        private bool Scalar(IOperand value, Instruction store)
        {
            if (value is Immediate) return true;
            if (value is not LocalVariable { Type: { } type } local || !ScalarMemoryRecovery.IsScalar(type)
                || !ArrayElementAddressRecovery.Stable(local, context) || FrameSlots.OffsetOf(local) != null
                || context.Definitions.TryGetValue(local, out var definition) && !context.Dominates(definition, store)
                || !context.Definitions.ContainsKey(local) && !context.Method.ParameterLocals.Contains(local)) return false;
            var size = TypeSizes.SizeAndAlignment(type, context.Method.AppContext.Binary.PointerSizeBytes)?.Size ?? 0;
            return type.FullName is "System.Single" or "System.Double" || boxedType.FullName is "System.Single" or "System.Double"
                ? size == width : size >= width;
        }

        private bool Available(Instruction definition, Block block, int before)
        {
            var home = context.HomeBlock[definition];
            if (ReferenceEquals(home, block)) return block.Instructions.IndexOf(definition) < before;
            return _dominators.Dominates(home, block);
        }

        private static bool Barrier(Instruction instruction, long? offset)
        {
            if (instruction.OpCode is OpCode.Nop or OpCode.Phi or OpCode.Jump or OpCode.ConditionalJump) return false;
            if (instruction.IsCall || instruction.OpCode is OpCode.IndirectCall or OpCode.Box or OpCode.Newobj or OpCode.NewArr
                or OpCode.WriteMemory or OpCode.WriteLocal or OpCode.Throw || instruction.NativeMemoryAccess is { Ordered: true }) return true;
            if (instruction.OpCode == OpCode.Move && instruction.Operands[0] is not LocalVariable) return true;
            return offset == null && instruction.Destination is LocalVariable local && FrameSlots.OffsetOf(local) != null;
        }
        private static bool Overlap(long a, long length, long b, long size) => a <= b
            ? unchecked((ulong)b - (ulong)a) < (ulong)length : unchecked((ulong)a - (ulong)b) < (ulong)size;
    }
}
