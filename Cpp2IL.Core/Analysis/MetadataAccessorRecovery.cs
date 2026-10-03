using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// The value-returning runtime metadata accessor resolves a usage slot and returns its contents.
/// Only a known accessor and a proven slot address may become a managed metadata value.
/// Ordinary calls receiving metadata addresses must retain their own behavior.
/// </summary>
internal static class MetadataAccessorRecovery
{
    internal static bool Run(MethodAnalysisContext method) => Run(method,
        address => MetadataResolver.ResolveUsageValue(method.AppContext, address),
        address => MetadataResolver.ResolveGotIndirection(method.AppContext.LibCpp2IlContext, address));

    internal static bool Run(MethodAnalysisContext method, Func<ulong, IOperand?> resolveValue, Func<ulong, ulong?> resolveGot)
    {
        var calls = method.ControlFlowGraph!.Instructions.Where(i => i is { OpCode: OpCode.Call,
            Operands: [StringLiteral { Value: "il2cpp_codegen_initialize_runtime_metadata_inline" }, LocalVariable, _, ..] }).ToArray();
        if (calls.Length == 0) return false;
        var context = new MatchContext(method);
        var dominators = new DominatorInfo(context.Cfg);
        var pointerSize = method.AppContext.Binary.is32Bit ? 4 : 8;
        var names = method.Locals.Select(l => l.Name).ToHashSet();
        var serial = 0;
        var changed = false;
        foreach (var call in calls)
        {
            // Build the complete proof before inserting anything. A bad leaf must not partially rewrite its phi.
            var pending = new Dictionary<Instruction, (LocalVariable Value, Instruction Phi)>();
            var result = (LocalVariable)call.Operands[1]; var handle = call.Operands[2];
            var value = Value(handle, call, null, []);
            if (value == null) continue;
            foreach (var pair in pending)
            {
                context.InsertBefore(pair.Key, pair.Value.Phi);
                method.Locals.Add(pair.Value.Value);
            }
            call.OpCode = OpCode.Move;
            call.SetOperands(result, value);
            changed = true;

            IOperand? Value(IOperand operand, Instruction use, Block? edge, HashSet<LocalVariable> visiting)
            {
                if (operand is Immediate immediate) return resolveValue(immediate.UnsignedValue);
                if (operand is not LocalVariable local || !visiting.Add(local)) return null;
                try
                {
                    if (context.MultiplyDefined.Contains(local) || !context.Definitions.TryGetValue(local, out var definition)
                        || !context.HomeBlock.TryGetValue(definition, out var home)
                        || (edge == null ? !context.Dominates(definition, use) : !dominators.Dominates(home, edge))) return null;
                    if (definition.OpCode == OpCode.Move)
                    {
                        if (definition.Operands[1] is Immediate address
                            && (definition.IntegerMoveWidth == 0 || definition.IntegerMoveWidth == pointerSize * 8))
                            return resolveValue(address.UnsignedValue);
                        if (definition.Operands[1] is LocalVariable copy && definition.IntegerMoveWidth == pointerSize * 8)
                            return Value(copy, definition, null, visiting);
                        if (definition is { Operands: [_, MemoryOperand { Base: null, Index: null, Scale: 0 } memory],
                            NativeMemoryAccess: { Ordered: false, Floating: false, Signed: false } access }
                            && definition.MemoryAccessSize == pointerSize && access.ByteCount == pointerSize && access.RegisterWidth == pointerSize * 8
                            && resolveGot(unchecked((ulong)memory.Addend)) is { } slot)
                            return resolveValue(slot);
                        return null;
                    }
                    if (definition.OpCode != OpCode.Phi || home.Predecessors.Count < 2
                        || definition.Operands.Count != home.Predecessors.Count + 1
                        || home.Predecessors.Distinct().Count() != home.Predecessors.Count
                        || home.Predecessors.Any(p => p.Successors.Count(s => ReferenceEquals(s, home)) != 1)) return null;
                    if (pending.TryGetValue(definition, out var known)) return known.Value;
                    var inputs = new List<IOperand>();
                    for (var i = 0; i < home.Predecessors.Count; i++)
                    {
                        var input = Value(definition.Operands[i + 1], definition, home.Predecessors[i], visiting);
                        // String literals share a managed value representation. Mixed metadata kinds and
                        // differing runtime class/method handles need a separate typed join representation.
                        if (input is not StringLiteral && input is not LocalVariable { Type.FullName: "System.String" }) return null;
                        inputs.Add(input);
                    }
                    string name;
                    do { name = "metadataValue" + serial++; } while (!names.Add(name));
                    var selected = new LocalVariable(name, new Register(null, "METADATA_VALUE_" + name), method.AppContext.SystemTypes.SystemStringType);
                    pending[definition] = (selected, new(-1, OpCode.Phi, [selected, ..inputs]) { Address = definition.Address });
                    return selected;
                }
                finally { visiting.Remove(local); }
            }
        }
        return changed;
    }
}
