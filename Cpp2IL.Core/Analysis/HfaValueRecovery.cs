using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Idioms;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Lower explicit floating ABI lanes without discarding members that a higher-level idiom did not recognize.</summary>
internal static class HfaValueRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var changed = false;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            if (instruction.OpCode is not (OpCode.PackFloatAggregate or OpCode.ExtractFloatAggregate)
                || instruction.Operands[0] is not LocalVariable destination
                || instruction.Operands[1] is not TypeAnalysisContext type || Arm64HfaLayout.Get(type) is not { } layout) continue;
            var inserted = new List<Instruction>();
            if (instruction.OpCode == OpCode.ExtractFloatAggregate)
            {
                if (instruction.Operands is not [_, _, var source, Immediate index] || index.Value < 0 || index.Value >= layout.Count) continue;
                destination.Type = layout[(int)index.Value].Type;
                var field = ReadLeaf(method, source, type, layout[(int)index.Value], inserted);
                var alias = instruction.NativeMemoryLane;
                instruction.OpCode = OpCode.Move; instruction.SetOperands(destination, field);
                instruction.NativeMemoryLane = alias;
                block.Instructions.InsertRange(block.Instructions.IndexOf(instruction), inserted);
                changed = true; continue;
            }
            if (instruction.Operands.Count != layout.Count + 2
                || !ConstructorArgumentPlacement.TryFind(method, instruction, out var placement, out var before)) continue;
            var context = new MatchContext(method) { Current = instruction };
            var parts = instruction.Operands.Skip(2).ToArray();
            RecoverFrameAggregateLeaves(method, context, layout, parts, inserted);
            for (var lane = 0; lane < parts.Length; lane++)
            {
                if (instruction.PreserveAggregateLanes) continue;
                if (context.TypeOf(parts[lane])?.FullName == type.FullName)
                    parts[lane] = ReadLeaf(method, parts[lane], type, layout[lane], inserted);
                else if (layout[lane].Type.FullName == "System.Single" && LaneAlgebra.Lane(parts[lane], 0, context, instruction) is { } value
                         && LaneAlgebra.Materialize(value, context, inserted) is { } materialized)
                    parts[lane] = materialized;
            }
            var whole = NewLocal(method, "hfaValue", type);
            for (var lane = 0; lane < layout.Count; lane++)
                inserted.Add(new(-1, OpCode.Move, ReadLeaf(method, whole, type, layout[lane], inserted), parts[lane]));
            destination.Type = type;
            instruction.OpCode = OpCode.Move; instruction.SetOperands(destination, whole);
            if (!ReferenceEquals(instruction, before))
            { block.Instructions.Remove(instruction); inserted.Add(instruction); }
            placement.Instructions.InsertRange(placement.Instructions.IndexOf(before), inserted);
            changed = true;
        }
        return changed;
    }

    // A managed struct returned through x8 can be read back as scalar ARM64 registers before returning an HFA.
    // For example, Renderer.get_bounds writes Bounds to the frame and LDP S0,S1; LDR S2 reads its m_Center.
    // Stack slot zero is the whole Bounds local; scalar lane zero must instead name Bounds.m_Center.x.
    private static void RecoverFrameAggregateLeaves(MethodAnalysisContext method, MatchContext context,
        IReadOnlyList<Arm64HfaLayout.Leaf> layout, IOperand[] parts, List<Instruction> inserted)
    {
        void Trace(string message)
        {
            if (System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_HFA_FRAME") == "1")
                System.Console.Error.WriteLine($"HFA frame {method.FullName}: {message}");
        }
        var offsets = parts.Select(part => FrameOffset(part, context)).ToArray();
        Trace("parts=" + string.Join(",", parts.Select(part => part.ToString())) + " offsets=" + string.Join(",", offsets));
        Trace("defs=" + string.Join(" || ", parts.Select(part => part is LocalVariable local && context.Definitions.TryGetValue(local, out var definition)
            ? definition.ToString() : "none")));
        if (offsets[0] is not { } firstOffset)
            return;

        var candidates = method.Locals.Where(local => FrameSlots.OffsetOf(local) == firstOffset
                && local.Type is { IsValueType: true } candidateType
                && candidateType.FullName != layout[0].Type.FullName
                && context.Definition(local) is { IsCall: true, Destination: LocalVariable result }
                && result.Type?.FullName == candidateType.FullName)
            .ToArray();
        Trace("candidates=" + string.Join(",", candidates.Select(local => local.ToString())));
        if (candidates.Length != 1 || candidates[0].Type is not { } ownerType)
            return;
        var owner = candidates[0];
        var fields = layout.Select(leaf => MetadataResolver.NestedValueTypeField(ownerType, leaf.Offset,
            method.AppContext.Binary.PointerSizeBytes)).ToArray();
        Trace("fields=" + string.Join(",", fields.Select(field => field?.ToString() ?? "null")));
        if (fields.Select((field, lane) => (field, lane)).Any(item => item.field is not { } pair
                || pair.Sub.FieldType.FullName != layout[item.lane].Type.FullName))
            return;

        var directFrameLanes = offsets.Select((offset, lane) => offset == firstOffset + layout[lane].Offset).All(match => match);
        if (!directFrameLanes)
        {
            // Field resolution may already have converted lane 1/2 to m_Center.y/z, while the
            // zero-offset lane still names the whole Bounds slot. Preserve the proven fields.
            for (var lane = 1; lane < parts.Length; lane++)
            {
                var resolved = parts[lane] is LocalVariable scalarLocal
                    && context.Definitions.TryGetValue(scalarLocal, out var scalarMove)
                    && scalarMove is { OpCode: OpCode.Move, Operands: [_, FieldReference movedField] }
                    ? movedField : parts[lane] as FieldReference;
                Trace("resolved lane=" + lane + " field=" + resolved + " holderDef=" +
                    (resolved?.Local is { } debugHolder ? context.Definition(debugHolder)?.ToString() ?? "none" : "not-field"));
                if (resolved is not FieldReference { Local: { } holder } scalar
                    || context.Definition(holder) is not { OpCode: OpCode.Move,
                        Operands: [_, AddressOf { Target: FieldReference parent }] }
                    || !ReferenceEquals(parent.Local, owner)
                    || parent.Field.Name != fields[lane]!.Value.Containing.Name
                    || parent.Field.DeclaringType.FullName != fields[lane]!.Value.Containing.DeclaringType.FullName
                    || scalar.Field.Name != fields[lane]!.Value.Sub.Name
                    || scalar.Field.DeclaringType.FullName != fields[lane]!.Value.Sub.DeclaringType.FullName)
                    return;
            }
        }

        for (var lane = 0; lane < (directFrameLanes ? parts.Length : 1); lane++)
        {
            var (containing, containingOffset, sub, subOffset) = fields[lane]!.Value;
            var holder = NewLocal(method, "frameAggregateField", new ByRefTypeAnalysisContext(containing.FieldType));
            inserted.Add(new Instruction(-1, OpCode.Move, holder,
                new AddressOf(new FieldReference(containing, owner, (int)containingOffset))));
            parts[lane] = new FieldReference(sub, holder, (int)subOffset);
        }
    }

    private static long? FrameOffset(IOperand operand, MatchContext context)
    {
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local && seen.Add(local))
        {
            if (FrameSlots.OffsetOf(local) is { } offset)
                return offset;
            if (!context.Definitions.TryGetValue(local, out var definition)
                || definition is not { OpCode: OpCode.Move, Operands: [_, LocalVariable source] })
                return null;
            operand = source;
        }
        return null;
    }

    internal static FieldReference ReadLeaf(MethodAnalysisContext method, IOperand source, TypeAnalysisContext type,
        Arm64HfaLayout.Leaf leaf, List<Instruction> inserted)
    {
        var owner = source as LocalVariable;
        if (owner == null)
        { owner = NewLocal(method, "hfaOwner", type); inserted.Add(new(-1, OpCode.Move, owner, source)); }
        foreach (var member in leaf.Path.Take(leaf.Path.Count - 1))
        {
            var address = NewLocal(method, "hfaMember", new ByRefTypeAnalysisContext(member.Field.FieldType));
            inserted.Add(new(-1, OpCode.Move, address, new AddressOf(new FieldReference(member.Field, owner, (int)member.Offset))));
            owner = address;
        }
        var final = leaf.Path[^1];
        return new FieldReference(final.Field, owner, (int)final.Offset);
    }

    private static LocalVariable NewLocal(MethodAnalysisContext method, string name, TypeAnalysisContext type)
    {
        var local = new LocalVariable(name, new Register(null, "HFA_" + method.Locals.Count), type);
        method.Locals.Add(local); return local;
    }
}
