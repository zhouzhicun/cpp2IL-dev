using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// A GOT load yields a string literal slot's address, not its string. When distinct slot addresses join before
/// LDR [slot], resolve each edge's literal and join the values. Run while GOT address facts are still available,
/// before direct metadata resolution can erase the extra indirection.
/// </summary>
internal static class LiteralSlotPhiRecovery
{
    public static bool Run(MethodAnalysisContext method, IReadOnlyDictionary<LocalVariable, string> literalSlots)
    {
        if (literalSlots.Count == 0)
            return false;
        var context = new MatchContext(method);
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        var dominators = new DominatorInfo(context.Cfg);
        var resolved = new Dictionary<Instruction, LocalVariable>();
        var changed = false;
        foreach (var load in method.ControlFlowGraph!.Instructions.ToList())
        {
            if (load is not { OpCode: OpCode.Move, Operands: [LocalVariable result, MemoryOperand { Base: LocalVariable pointer, Index: null, Addend: 0, Scale: 0 }] }
                || load.MemoryAccessSize != 0 && load.MemoryAccessSize != pointerSize
                || load.NativeMemoryAccess is { } access && (access.Ordered || access.Signed || access.Floating || access.ByteCount != pointerSize)
                || load.NativeMemoryLane is { Ordered: true })
                continue;

            // The address can pass through copies and several joins before its one
            // dereference. Build the complete value web before changing any instruction.
            var pending = new Dictionary<Instruction, (LocalVariable Local, Instruction Phi)>();
            var value = Value(pointer, load, null, []);
            if (value != null)
            {
                foreach (var pair in pending)
                {
                    method.Locals.Add(pair.Value.Local);
                    context.InsertBefore(pair.Key, pair.Value.Phi);
                    resolved[pair.Key] = pair.Value.Local;
                }
                load.SetOperands(result, value);
                result.Type = method.AppContext.SystemTypes.SystemStringType;
                context.Rewrote(load);
                changed = true;
            }
            else if (!context.MultiplyDefined.Contains(pointer)
                && context.Definitions.TryGetValue(pointer, out var phi) && phi.OpCode == OpCode.Phi
                && context.HomeBlock.TryGetValue(phi, out var join) && ReferenceEquals(join, context.HomeBlock[load])
                && join.Predecessors.Count >= 2 && phi.Operands.Count == join.Predecessors.Count + 1)
            {
                changed |= MixedLiteralPointerLoadRecovery.TryRewrite(method, load, phi, join, context, literalSlots);
            }

            IOperand? Value(IOperand operand, Instruction use, Block? edge, HashSet<LocalVariable> visiting)
            {
                if (operand is not LocalVariable local || context.MultiplyDefined.Contains(local)
                    || visiting.Count >= 64 || !visiting.Add(local)) return null;
                try
                {
                    context.Definitions.TryGetValue(local, out var definition);
                    if (definition != null && (!context.HomeBlock.TryGetValue(definition, out var home)
                        || (edge == null ? !context.Dominates(definition, use) : !dominators.Dominates(home, edge)))) return null;
                    if (literalSlots.TryGetValue(local, out var literal)) return new StringLiteral(literal);
                    if (definition == null) return null;
                    if (definition is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                        IntegerMoveWidth: 0 or 64, Operands: [_, LocalVariable copy] })
                        return Value(copy, definition, null, visiting);
                    var block = context.HomeBlock[definition];
                    if (definition.OpCode != OpCode.Phi || block.Predecessors.Count < 2
                        || definition.Operands.Count != block.Predecessors.Count + 1
                        || block.Predecessors.Distinct().Count() != block.Predecessors.Count
                        || block.Predecessors.Any(p => p.Successors.Count(s => ReferenceEquals(s, block)) != 1)) return null;
                    if (resolved.TryGetValue(definition, out var prior)) return prior;
                    if (pending.TryGetValue(definition, out var provisional)) return provisional.Local;
                    var inputs = new List<IOperand>();
                    for (var i = 0; i < block.Predecessors.Count; i++)
                    {
                        var input = Value(definition.Operands[i + 1], definition, block.Predecessors[i], visiting);
                        if (input == null) return null;
                        inputs.Add(input);
                    }
                    var selected = new LocalVariable("literal", new Register(null, "LITERAL_VALUE_" + (method.Locals.Count + pending.Count)),
                        method.AppContext.SystemTypes.SystemStringType);
                    pending[definition] = (selected, new Instruction(-1, OpCode.Phi, [selected, .. inputs]) { Address = definition.Address });
                    return selected;
                }
                finally { visiting.Remove(local); }
            }
        }
        return changed;
    }
}
