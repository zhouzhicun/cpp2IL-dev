using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Separate disjoint definition/use webs after SSA destruction. A use connects ALL
/// its reaching definitions: a consumer's desired type never removes a candidate.
/// Only complete producer proofs can replace the old storage-wide type.
/// </summary>
internal static class ScopedValueRecovery
{
    internal static int Run(MethodAnalysisContext method)
    {
        var graph = method.ControlFlowGraph;
        if (graph == null || graph.Instructions.Any(i => i.OpCode == OpCode.Phi)) return 0;
        var candidates = new ReachingValueCandidates(graph);
        var multiple = candidates.Definitions.Where(p => p.Value.Count > 1 && p.Value.Count <= 128
            && !p.Key.IsThis && !p.Key.IsMethodInfo && !p.Key.IsReturn && p.Key.ParameterIndex < 0
            && !method.ParameterLocals.Contains(p.Key) && FrameSlots.OffsetOf(p.Key) == null).ToArray();
        if (multiple.Length == 0) return 0;
        var mutable = MutableValueStorage.Collect(graph);
        var barriers = CopyProvenanceBarriers.Collect(graph, method.ParameterLocals);
        var numbers = candidates.Definitions.Keys.Concat(candidates.Uses.Keys).Concat(method.ParameterLocals)
            .Select(l => l.Register.Number).ToHashSet();
        var nextNumber = int.MinValue;
        var replacements = new Dictionary<(Instruction, LocalVariable), LocalVariable>();
        var destinations = new Dictionary<Instruction, LocalVariable>();
        var newLocals = new List<LocalVariable>();
        var splitCount = 0;
        foreach (var (local, definitions) in multiple)
        {
            // A bounded optional recovery must never introduce a new method failure.
            if (candidates.TraversedBlocks > 100_000) break;
            if (mutable.Contains(local) || !candidates.Uses.TryGetValue(local, out var uses)) continue;
            var parents = definitions.ToDictionary(i => i, i => i);
            Instruction Root(Instruction i)
            {
                while (!ReferenceEquals(parents[i], i)) { parents[i] = parents[parents[i]]; i = parents[i]; }
                return i;
            }
            var reached = new Dictionary<Instruction, ReachingValueCandidates.Set>();
            var complete = true;
            foreach (var use in uses)
            {
                var set = candidates.Before(local, use);
                if (set.HasUnknown) { complete = false; break; }
                reached.Add(use, set);
                var root = Root(set.Definitions[0]);
                foreach (var definition in set.Definitions) parents[Root(definition)] = root;
            }
            if (!complete) continue;
            var groups = definitions.GroupBy(Root).ToArray();
            if (groups.Length < 2) continue;
            var types = groups.Select(g => ProducerType(g)).ToArray();
            // Unknown/conflicting origins remain untouched; absence of a warning is not proof.
            if (types.Any(t => t == null) || types.Distinct(TypeIdentity.Comparer).Count() < 2) continue;
            var locals = new Dictionary<Instruction, LocalVariable>();
            for (var index = 0; index < groups.Length; index++)
            {
                while (!numbers.Add(nextNumber)) nextNumber++;
                var name = local.Name + "_scope" + index;
                var replacement = new LocalVariable(name, new Register(nextNumber++, name), types[index]);
                locals.Add(groups[index].Key, replacement); newLocals.Add(replacement);
                foreach (var definition in groups[index]) destinations.Add(definition, replacement);
            }
            foreach (var (use, set) in reached) replacements.Add((use, local), locals[Root(set.Definitions[0])]);
            splitCount++;
        }
        // All queries and producer facts above refer to the same immutable graph epoch.
        foreach (var instruction in graph.Instructions)
        {
            var oldDestination = instruction.Destination;
            var destinationIndex = instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
            for (var index = 0; index < instruction.Operands.Count; index++)
            {
                if (index == destinationIndex && instruction.Operands[index] is LocalVariable
                    && ReferenceEquals(instruction.Operands[index], oldDestination)) continue;
                var operand = instruction.Operands[index];
                if (OperandLocals.Read(operand).Any(l => replacements.ContainsKey((instruction, l))))
                    instruction.SetOperand(index, OperandLocals.Rewrite(operand, l => replacements.GetValueOrDefault((instruction, l), l)));
            }
            if (destinations.TryGetValue(instruction, out var destination)) instruction.Destination = destination;
        }
        method.Locals.AddRange(newLocals);
        return splitCount;

        TypeAnalysisContext? ProducerType(IEnumerable<Instruction> origins)
        {
            var work = new Queue<Instruction>(origins);
            var visited = new HashSet<Instruction>();
            var found = new List<TypeAnalysisContext>();
            var hasZero = false;
            while (work.TryDequeue(out var origin))
            {
                if (!visited.Add(origin)) continue;
                if (visited.Count > 256 || barriers.Contains(origin)) return null;
                TypeAnalysisContext? type = null;
                if (origin is { OpCode: OpCode.Move, Operands: [_, LocalVariable source] })
                {
                    if (mutable.Contains(source)) return null;
                    if (method.ParameterLocals.Contains(source) && !candidates.Definitions.ContainsKey(source)) type = source.Type;
                    else
                    {
                        var set = candidates.Before(source, origin);
                        if (set.HasUnknown) return null;
                        foreach (var definition in set.Definitions) work.Enqueue(definition);
                        continue;
                    }
                }
                else if (origin is { OpCode: OpCode.Move, Operands: [_, StringLiteral] }) type = method.AppContext.SystemTypes.SystemStringType;
                else if (origin is { OpCode: OpCode.Move, Operands: [_, TypeAnalysisContext constant] })
                    type = LocalVariables.IsMetadataHandle(constant) ? constant : new RuntimeClassTypeAnalysisContext(constant, constant.DeclaringAssembly);
                else if (origin is { OpCode: OpCode.Move, Operands: [_, Immediate immediate] })
                {
                    if (immediate.Value == 0) { hasZero = true; continue; } // Zero alone proves no reference type.
                    type = immediate.Value is >= int.MinValue and <= int.MaxValue ? method.AppContext.SystemTypes.SystemInt32Type
                        : method.AppContext.SystemTypes.SystemInt64Type;
                }
                else if (origin is { OpCode: OpCode.ConstructObject, Operands: [_, MethodAnalysisContext constructor, ..] }) type = constructor.DeclaringType;
                else if (origin is { OpCode: OpCode.Newobj, Operands: [_, var klass, ..] })
                {
                    // Query this allocation's class evidence, never the reused
                    // destination's storage-wide (possibly stale consumer) type.
                    type = klass switch
                    {
                        RuntimeClassTypeAnalysisContext runtime => runtime.RepresentedType,
                        LocalVariable { Type: RuntimeClassTypeAnalysisContext runtime } => runtime.RepresentedType,
                        TypeAnalysisContext concrete when !LocalVariables.IsMetadataHandle(concrete) => concrete,
                        _ => null
                    };
                    if (type?.IsValueType != false) return null;
                }
                else if (origin is { OpCode: OpCode.NewArr, Operands: [_, SzArrayTypeAnalysisContext array, ..] }) type = array;
                else if (origin.OpCode == OpCode.Call && origin.Operands[0] is MethodAnalysisContext called
                    && called.DeclaringType?.Namespace != "Cpp2ILInjected") type = CallSiteSignature.Read(origin)?.ResultType;
                else if (origin is { OpCode: OpCode.Move, Operands: [_, FieldReference field], NativeMemoryAccess: null, MemoryAccessSize: 0 }) type = field.Field.FieldType;
                // Native memory lanes, unchecked casts and unbound generic results are deliberately not exact producer evidence.
                if (type == null || type is GenericParameterTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext) return null;
                found.Add(type);
            }
            if (found.Count == 0) return null;
            if (hasZero && found.All(LocalVariables.IsMetadataHandle)) return method.AppContext.SystemTypes.SystemIntPtrType;
            if (hasZero && found.Any(t => t.IsValueType && t.FullName is not ("System.Int32" or "System.Int64"))) return null;
            if (found.All(t => TypeIdentity.Same(t, found[0]))) return found[0];
            if (found.All(ReferenceTypeConstraints.IsReference)) return ReferenceTypeConstraints.CommonType(found, method.AppContext.SystemTypes.SystemObjectType);
            if (found.All(LocalVariables.IsMetadataHandle)) return method.AppContext.SystemTypes.SystemIntPtrType;
            return null;
        }
    }
}
