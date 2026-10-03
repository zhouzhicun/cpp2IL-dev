using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis;

/// <summary>Recover unsigned <= and > from carry and zero flags of the same native comparison.</summary>
internal static class UnsignedConditionRecovery
{
    internal static void Run(ISILControlFlowGraph cfg)
    {
        var definitions = new Dictionary<LocalVariable, Instruction?>();
        var sites = new Dictionary<Instruction, (Block Block, int Position)>();
        foreach (var block in cfg.Blocks)
        for (var i = 0; i < block.Instructions.Count; i++)
        {
            var instruction = block.Instructions[i]; sites[instruction] = (block, i);
            if (instruction.Destination is LocalVariable local)
                definitions[local] = definitions.ContainsKey(local) ? null : instruction;
        }
        var storage = MutableValueStorage.Collect(cfg);
        DominatorInfo? dominators = null;
        bool Before(Instruction first, Instruction last) => sites.TryGetValue(first, out var a) && sites.TryGetValue(last, out var b)
            && (a.Block == b.Block ? a.Position < b.Position : (dominators ??= new(cfg)).Dominates(a.Block, b.Block));
        bool Operand(IOperand value, Instruction at) => value is Immediate || value is LocalVariable local && !storage.Contains(local)
            && (!definitions.TryGetValue(local, out var definition) || definition != null && Before(definition, at));

        Instruction? Unwrap(IOperand value, Instruction at, out bool negated)
        {
            negated = false; var seen = new HashSet<LocalVariable>();
            while (value is LocalVariable local && seen.Add(local) && seen.Count <= 32
                && !storage.Contains(local) && definitions.TryGetValue(local, out var definition)
                && definition != null && Before(definition, at))
            {
                if (definition is { OpCode: OpCode.Not, Operands: [_, var inner] })
                { negated = !negated; value = inner; at = definition; continue; }
                if (definition is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                        NativeMemoryLane: null, FloatingMoveWidth: 0, IntegerToFloatBitMoveWidth: 0,
                        Operands: [_, LocalVariable copied] })
                { value = copied; at = definition; continue; }
                return definition;
            }
            return null;
        }

        foreach (var combined in cfg.Instructions.ToArray())
        {
            if (combined is not { OpCode: OpCode.Or or OpCode.And, Operands: [LocalVariable result, var a, var b] }
                || !definitions.TryGetValue(result, out var defining) || !ReferenceEquals(defining, combined)) continue;
            foreach (var (carryValue, zeroValue) in new[] { (a, b), (b, a) })
            {
                if (Unwrap(carryValue, combined, out var carryNegated) is not
                    { OpCode: OpCode.CheckLessUnsigned, IntegerComparisonWidth: 32 or 64,
                        Operands: [_, var left, var right] } carry || !Operand(left, carry) || !Operand(right, carry)) continue;
                if (Unwrap(zeroValue, combined, out var zeroNegated) is not
                    { OpCode: OpCode.CheckEqual, Operands: [_, var eqLeft, var eqRight] } zero) continue;
                var same = zero.IntegerComparisonWidth == carry.IntegerComparisonWidth && Operand(left, zero) && Operand(right, zero)
                    && (Equals(eqLeft, left) && Equals(eqRight, right) || Equals(eqLeft, right) && Equals(eqRight, left));
                if (!same && zero.IntegerComparisonWidth == carry.IntegerComparisonWidth
                    && eqRight is Immediate { Value: 0 } && Unwrap(eqLeft, zero, out var differenceNegated) is
                    { OpCode: OpCode.Subtract, Operands: [_, var subLeft, var subRight] } difference
                    && !differenceNegated && difference.IntegerArithmeticWidth == carry.IntegerComparisonWidth
                    && Operand(left, difference) && Operand(right, difference)
                    && Equals(subLeft, left) && Equals(subRight, right)) same = true;
                if (!same || combined.OpCode == OpCode.Or && (carryNegated || zeroNegated)
                    || combined.OpCode == OpCode.And && (!carryNegated || !zeroNegated)) continue;
                var width = carry.IntegerComparisonWidth;
                combined.OpCode = combined.OpCode == OpCode.Or ? OpCode.CheckLessOrEqualUnsigned : OpCode.CheckGreaterUnsigned;
                combined.SetOperands(result, left, right); combined.IntegerComparisonWidth = width;
                break;
            }
        }
    }
}
