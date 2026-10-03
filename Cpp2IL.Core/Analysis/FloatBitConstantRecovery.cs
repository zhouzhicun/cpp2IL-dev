using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

// FMOV S,W / D,X reinterprets bits. Constant propagation must not erase that boundary
// and turn an infinity bit pattern into the integer 2139095040 at an FCMP consumer.
internal static class FloatBitConstantRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var context = new MatchContext(method); var changed = false;
        foreach (var instruction in context.Cfg.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, IntegerToFloatBitMoveWidth: 32 or 64,
                    Operands: [LocalVariable result, var source] }) continue;
            var single = instruction.IntegerToFloatBitMoveWidth == 32;
            var bits = Bits(source, instruction, []);
            if (bits == null && (source is not LocalVariable local || (single
                ? local.Type?.FullName is not ("System.Int32" or "System.UInt32")
                : local.Type?.FullName is not ("System.Int64" or "System.UInt64")))) continue;
            var type = single ? method.AppContext.SystemTypes.SystemSingleType : method.AppContext.SystemTypes.SystemDoubleType;
            var integer = single ? method.AppContext.SystemTypes.SystemInt32Type : method.AppContext.SystemTypes.SystemInt64Type;
            instruction.OpCode = OpCode.BitCast;
            instruction.SetOperands(result, type, bits is { } raw ? new Immediate(single ? unchecked((int)raw) : raw) : source, integer);
            result.Type = type;
            changed = true;
        }
        return changed;

        long? Bits(IOperand value, Instruction at, HashSet<LocalVariable> seen)
        {
            if (value is Immediate immediate) return immediate.Value;
            if (value is not LocalVariable local || seen.Count >= 16 || !seen.Add(local)
                || !ArrayElementAddressRecovery.Stable(local, context)
                || !context.Definitions.TryGetValue(local, out var definition) || !context.Dominates(definition, at)) return null;
            // Repeated SSA rounds can expose a loop-invariant constant at a merge. Require
            // every incoming value to be the very same bits; unknown/conflicting edges stay native.
            if (definition.OpCode == OpCode.Phi && definition.Operands.Count > 1
                && definition.Operands[1] is Immediate first
                && definition.Operands.Skip(1).All(p => p is Immediate value && value.Value == first.Value)) return first.Value;
            if (definition is not { OpCode: OpCode.Move, MemoryAccessSize: 0, FloatingMoveWidth: 0,
                    IntegerToFloatBitMoveWidth: 0, Operands: [_, var copied] }) return null;
            var bits = Bits(copied, definition, seen);
            return bits is { } raw && definition.IntegerMoveWidth == 32 ? unchecked((uint)raw) : bits;
        }
    }
}
