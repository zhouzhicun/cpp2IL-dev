using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>A shared LDR after a literal-slot/computed-address join must join loaded strings, not addresses.</summary>
internal static class MixedLiteralPointerLoadRecovery
{
    public static bool TryRewrite(MethodAnalysisContext method, Instruction load, Instruction phi, Block join,
        MatchContext context, IReadOnlyDictionary<LocalVariable, string> literalSlots)
    {
        if (method.ReturnType.FullName != "System.String"
            || join.Instructions.TakeWhile(i => !ReferenceEquals(i, load)).Any(i => i.OpCode is not (OpCode.Phi or OpCode.Nop))
            || join.Predecessors.Any(p => p.Successors.Count != 1)) return false;
        var values = new List<IOperand>();
        var loads = new List<(Block Block, Instruction Load)>();
        var literalCount = 0;
        for (var edge = 0; edge < join.Predecessors.Count; edge++)
        {
            if (phi.Operands[edge + 1] is not LocalVariable input || context.MultiplyDefined.Contains(input)) return false;
            if (literalSlots.TryGetValue(input, out var literal)) { values.Add(new StringLiteral(literal)); literalCount++; continue; }
            if (!context.Definitions.TryGetValue(input, out var definition) || definition.OpCode != OpCode.Add) return false;
            var loaded = new LocalVariable("selectedString", new Register(null, $"LITERALPTR_{load.Index}_{edge}"), method.AppContext.SystemTypes.SystemStringType);
            values.Add(loaded);
            loads.Add((join.Predecessors[edge], new Instruction(-1, OpCode.Move, loaded, new MemoryOperand(input))));
        }
        if (literalCount == 0 || loads.Count == 0) return false;
        foreach (var (block, read) in loads)
        {
            var at = block.Instructions.Count;
            if (at > 0 && block.Instructions[at - 1].OpCode == OpCode.Jump) at--;
            block.Instructions.Insert(at, read);
            method.Locals.Add((LocalVariable)read.Operands[0]);
        }
        var selected = context.NewLocal("selectedString", method.AppContext.SystemTypes.SystemStringType);
        context.InsertBefore(phi, new Instruction(-1, OpCode.Phi, [selected, .. values]));
        var result = (LocalVariable)load.Operands[0];
        load.SetOperands(result, selected);
        result.Type = method.AppContext.SystemTypes.SystemStringType;
        context.Rewrote(load);
        return true;
    }
}
