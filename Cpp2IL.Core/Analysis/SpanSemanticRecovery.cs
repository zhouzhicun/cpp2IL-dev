using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Lift proven Span implementation operations to public managed semantics while native data-flow facts remain available.</summary>
internal static class SpanSemanticRecovery
{
    internal sealed record Member(IOperand Owner, GenericInstanceTypeAnalysisContext Type, string Name);

    internal static Member? Identify(FieldReference field, IReadOnlyDictionary<LocalVariable, Instruction> definitions)
    {
        if (field.Field.Name == "_length") return Owner(field.Local, "length", definitions);
        if (field.Field.Name != "_value" || Addressed(field.Local, definitions) is not FieldReference { Field.Name: "_pointer" } pointer) return null;
        return Owner(pointer.Local, "pointer", definitions);
    }

    private static Member? Owner(LocalVariable local, string name, IReadOnlyDictionary<LocalVariable, Instruction> definitions)
    {
        var value = Addressed(local, definitions) ?? local;
        var type = value switch { FieldReference f => f.Field.FieldType, LocalVariable l => l.Type, _ => null };
        if (type is ByRefTypeAnalysisContext byRef) type = byRef.ElementType;
        return type is GenericInstanceTypeAnalysisContext { GenericType.FullName: "System.Span`1" or "System.ReadOnlySpan`1" } span
            ? new Member(value, span, name) : null;
    }

    private static IOperand? Addressed(LocalVariable local, IReadOnlyDictionary<LocalVariable, Instruction> definitions)
    {
        var seen = new HashSet<LocalVariable>();
        while (seen.Add(local) && definitions.TryGetValue(local, out var definition))
        {
            if (definition is { OpCode: OpCode.Move, Operands: [_, AddressOf address] }) return address.Target;
            if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable copy] }) { local = copy; continue; }
            break;
        }
        return null;
    }

    private static bool Same(IOperand a, IOperand b) => ReferenceEquals(a, b)
        || a is Immediate x && b is Immediate y && x.Value == y.Value
        || a is FieldReference fa && b is FieldReference fb && ReferenceEquals(fa.Local, fb.Local)
            && fa.Offset == fb.Offset && fa.Field.Name == fb.Field.Name && fa.Field.FieldType.FullName == fb.Field.FieldType.FullName;

    private static Dictionary<LocalVariable, Instruction> Definitions(ISILControlFlowGraph cfg)
    {
        var result = new Dictionary<LocalVariable, Instruction>();
        var multiple = new HashSet<LocalVariable>();
        foreach (var instruction in cfg.Instructions)
            if (instruction.Destination is LocalVariable local)
            {
                if (result.ContainsKey(local)) multiple.Add(local);
                result[local] = instruction;
            }
        foreach (var local in multiple) result.Remove(local);
        return result;
    }

    private static MethodAnalysisContext? Method(Member span, string name, int count)
    {
        var method = span.Type.GenericType.Methods.FirstOrDefault(m => !m.IsStatic && m.Name == name && m.Parameters.Count == count
            && m.Parameters.All(p => p.ParameterType.FullName == "System.Int32"));
        return method == null ? null : MetadataQueryIndex.GetOrCreate(span.Type.AppContext).GetInstantiation(method, span.Type.GenericArguments, []);
    }

    private static IOperand Receiver(IOperand owner) => owner is LocalVariable { Type: ByRefTypeAnalysisContext } ? owner : new AddressOf(owner);

    public static bool RecoverSlices(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var definitions = Definitions(cfg);
        var homes = cfg.Blocks.SelectMany(b => b.Instructions.Select(i => (i, b))).ToDictionary(x => x.i, x => x.b);
        var changed = false;
        foreach (var block in cfg.Blocks)
        foreach (var store in block.Instructions.ToArray())
        {
            if (store is not { OpCode: OpCode.Move, Operands: [FieldReference field, LocalVariable pointerResult] }
                || Identify(field, definitions) is not { Name: "pointer", Owner: FieldReference } span
                || span.Type.GenericArguments is not [{ FullName: "System.Byte" or "System.SByte" }]
                || !definitions.TryGetValue(pointerResult, out var add)
                || add is not { OpCode: OpCode.Add, Operands: [_, var oldPointer, var start] }
                || !ValueIs(oldPointer, span, "pointer", definitions, [])
                || Uses(cfg, pointerResult) != 1) continue;
            var at = block.Instructions.IndexOf(store);
            var lengthStore = block.Instructions.Skip(at + 1).FirstOrDefault(i => !IsAddressSetup(i));
            if (lengthStore is not { OpCode: OpCode.Move, Operands: [FieldReference lengthField, LocalVariable lengthResult] }
                || Identify(lengthField, definitions) is not { Name: "length" } lengthMember || !Same(span.Owner, lengthMember.Owner)
                || !definitions.TryGetValue(lengthResult, out var subtract)
                || subtract is not { OpCode: OpCode.Subtract, Operands: [_, var oldLength, var lengthStart] }
                || !Same(start, lengthStart) || !ValueIs(oldLength, span, "length", definitions, [])
                || Uses(cfg, lengthResult) != 1 || !ReferenceEquals(homes[add], homes[subtract])) continue;
            var compute = homes[add];
            if (!ReferenceEquals(compute, block) && (compute.Successors.Count != 1 || !ReferenceEquals(compute.Successors[0], block)
                || block.Predecessors.Count != 1 || !ReferenceEquals(block.Predecessors[0], compute))) continue;
            if (!compute.Instructions.All(IsPureSetup)
                || block.Instructions.Take(at).Any(i => !IsPureSetup(i))
                || !ReadIn(oldPointer, new HashSet<Block> { compute }, definitions, homes, [])
                || !GuardProvesRange(compute, span, start, oldLength, definitions, homes)
                || Method(span, "Slice", 1) is not { } slice) continue;

            var result = new LocalVariable("slicedSpan", new Register(null, $"SPAN_SLICE_{add.Index}"), span.Type);
            // Compute the complete value where the native pointer arithmetic ran; retain the original exception path.
            add.OpCode = OpCode.Call;
            add.SetOperands(slice, result, Receiver(span.Owner), start);
            subtract.OpCode = OpCode.Nop; subtract.SetOperands();
            store.SetOperands(span.Owner, result);
            lengthStore.OpCode = OpCode.Nop; lengthStore.SetOperands();
            changed = true;
        }
        return changed;
    }

    private static int Uses(ISILControlFlowGraph cfg, LocalVariable local) => cfg.Instructions.Count(i =>
        i.SourcesAndConstants.Any(o => Reads(o, local))
        || i is { OpCode: OpCode.Move, Operands: [FieldReference or MemoryOperand or ArrayAccess, _] } && Reads(i.Operands[0], local));

    private static bool Reads(IOperand? operand, LocalVariable local) => ReferenceEquals(operand, local) || operand switch
    {
        FieldReference field => ReferenceEquals(field.Local, local),
        MemoryOperand memory => Reads(memory.Base, local) || Reads(memory.Index, local),
        AddressOf address => Reads(address.Target, local),
        ArrayAccess array => ReferenceEquals(array.Array, local) || Reads(array.Index, local),
        ArrayLength length => ReferenceEquals(length.Array, local),
        _ => false
    };
    private static bool IsAddressSetup(Instruction i) => i.OpCode == OpCode.Nop || i is { OpCode: OpCode.Move, Operands: [LocalVariable, AddressOf] };
    private static bool IsPureSetup(Instruction i) => i.OpCode is OpCode.Nop or OpCode.Jump or OpCode.Phi
        || i.Destination is LocalVariable && i.OpCode is OpCode.Move or OpCode.Add or OpCode.Subtract;

    private static bool ValueIs(IOperand value, Member span, string member, IReadOnlyDictionary<LocalVariable, Instruction> defs, HashSet<LocalVariable> seen)
    {
        if (value is FieldReference field) return Identify(field, defs) is { } found && found.Name == member && Same(found.Owner, span.Owner);
        if (value is not LocalVariable local || !seen.Add(local) || !defs.TryGetValue(local, out var def)) return false;
        if (def is { OpCode: OpCode.Move, Operands: [_, var source] }) return ValueIs(source, span, member, defs, seen);
        return def.OpCode == OpCode.Phi && def.Operands.Count > 1
            && def.Operands.Skip(1).All(o => ValueIs(o, span, member, defs, new HashSet<LocalVariable>(seen)));
    }

    private static bool GuardProvesRange(Block compute, Member span, IOperand start, IOperand oldLength, IReadOnlyDictionary<LocalVariable, Instruction> defs, Dictionary<Instruction, Block> homes)
    {
        foreach (var guard in compute.Predecessors)
        {
            if (guard.Successors.Count != 2 || guard.Instructions.LastOrDefault() is not { OpCode: OpCode.ConditionalJump, Operands: [Block taken, LocalVariable condition] }
                || !defs.TryGetValue(condition, out var comparison) || comparison.Operands.Count != 3) continue;
            var successTaken = ReferenceEquals(taken, compute);
            var other = guard.Successors.First(b => !ReferenceEquals(b, compute));
            if (other.Predecessors.Count != 1 || !ReferenceEquals(other.Predecessors[0], guard)
                || compute.Predecessors.Any(b => !ReferenceEquals(b, guard) && !ReferenceEquals(b, other))
                || !ThrowsOnlyOutOfRange(other)) continue;
            var lhs = comparison.Operands[1]; var rhs = comparison.Operands[2];
            // The native comparison is unsigned: negative start values are rejected too.
            var valid = comparison.OpCode switch
            {
                OpCode.CheckGreaterOrEqualUnsigned => successTaken && Same(rhs, start),
                OpCode.CheckLessUnsigned => !successTaken && Same(rhs, start),
                OpCode.CheckGreaterUnsigned => successTaken && start is Immediate { Value: > 0 } n && rhs is Immediate k && n.Value == k.Value + 1,
                OpCode.CheckLessOrEqualUnsigned => !successTaken && start is Immediate { Value: > 0 } n && rhs is Immediate k && n.Value == k.Value + 1,
                OpCode.CheckNotEqual => successTaken && start is Immediate { Value: 1 } && rhs is Immediate { Value: 0 },
                OpCode.CheckEqual => !successTaken && start is Immediate { Value: 1 } && rhs is Immediate { Value: 0 },
                _ => false
            };
            if (!ReadIn(oldLength, new HashSet<Block> { guard, other }, defs, homes, [])) continue;
            if (!valid || !ValueIs(lhs, span, "length", defs, []) || lhs is not LocalVariable length
                || !defs.TryGetValue(length, out var load) || !ReferenceEquals(homes[load], guard)) continue;
            // Nothing can change the checked Span between its length load and the branch.
            if (guard.Instructions.Skip(guard.Instructions.IndexOf(load) + 1).All(i => ReferenceEquals(i, comparison)
                || i.OpCode == OpCode.ConditionalJump || IsPureSetup(i))) return true;
        }
        return false;
    }

    // Copies/phis may forward the checked length, but stale loads from earlier blocks cannot stand in for it.
    private static bool ReadIn(IOperand value, HashSet<Block> allowed, IReadOnlyDictionary<LocalVariable, Instruction> defs,
        Dictionary<Instruction, Block> homes, HashSet<LocalVariable> seen)
    {
        if (value is FieldReference) return true;
        if (value is not LocalVariable local || !seen.Add(local) || !defs.TryGetValue(local, out var definition)) return false;
        if (definition is { OpCode: OpCode.Move, Operands: [_, FieldReference] }) return allowed.Contains(homes[definition]);
        if (definition is { OpCode: OpCode.Move, Operands: [_, var source] }) return ReadIn(source, allowed, defs, homes, seen);
        return definition.OpCode == OpCode.Phi && definition.Operands.Count > 1
            && definition.Operands.Skip(1).All(o => ReadIn(o, allowed, defs, homes, new HashSet<LocalVariable>(seen)));
    }

    private static bool ThrowsOnlyOutOfRange(Block block)
    {
        var found = false;
        foreach (var instruction in block.Instructions)
        {
            if (instruction is { OpCode: OpCode.CallVoid, Operands: [MethodAnalysisContext { Name: "ThrowArgumentOutOfRangeException", DeclaringType.FullName: "System.ThrowHelper" }] }) found = true;
            else if (!IsPureSetup(instruction) && instruction.OpCode != OpCode.Return) return false;
        }
        return found;
    }

    // Runs after slice folding so the native _length facts remain available to its range proof.
    public static bool RecoverLengths(MethodAnalysisContext method)
    {
        var defs = Definitions(method.ControlFlowGraph!);
        var changed = false;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            if (instruction.OpCode is OpCode.Phi or OpCode.Nop) continue;
            for (var p = 0; p < instruction.Operands.Count; p++)
            {
                if (instruction.Operands[p] is not FieldReference field
                    || p == 0 && instruction.OpCode == OpCode.Move
                    || !instruction.SourcesAndConstants.Any(source => ReferenceEquals(source, field))
                    || Identify(field, defs) is not { Name: "length" } span || Method(span, "get_Length", 0) is not { } getter) continue;
                var result = new LocalVariable("spanLength", new Register(null, $"SPAN_LENGTH_{instruction.Index}_{p}"), method.AppContext.SystemTypes.SystemInt32Type);
                block.Instructions.Insert(block.Instructions.IndexOf(instruction), new Instruction(-1, OpCode.Call, getter, result, Receiver(span.Owner)));
                instruction.SetOperand(p, result);
                changed = true;
            }
        }
        return changed;
    }
}
