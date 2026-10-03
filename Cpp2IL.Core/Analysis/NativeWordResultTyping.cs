using System.Collections.Generic;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>A W arithmetic result is an unsigned word when a later managed consumer widens it.</summary>
internal static class NativeWordResultTyping
{
    internal static bool Run(MethodAnalysisContext method)
    {
        MatchContext? context = null;
        HashSet<LocalVariable>? mutable = null;
        var changed = false;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            var word = instruction.OpCode is OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                ? instruction.IntegerShiftWidth == 32
                : instruction.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.DivideUnsigned
                    or OpCode.Modulo or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Negate && instruction.IntegerArithmeticWidth == 32;
            if (!word || instruction.NativeMemoryAccess != null || instruction.MemoryAccessSize != 0
                || instruction.Destination is not LocalVariable { Type.FullName: "System.Int32" } result) continue;
            context ??= new MatchContext(method);
            mutable ??= MutableValueStorage.Collect(method.ControlFlowGraph);
            if (method.ParameterLocals.Contains(result) || context.MultiplyDefined.Contains(result)
                || mutable.Contains(result) || FrameSlots.OffsetOf(result) != null) continue;
            // I4 signed consumers still see the same bits. X/Int64 consumers must see 0..2^32-1.
            // Preserve the affine operation itself for array/address recovery.
            // Do not invalidate downstream types: two word operations on a loop back-edge
            // would repeatedly erase each other's proof, and phi entry types are independent.
            result.Type = method.AppContext.SystemTypes.SystemUInt32Type;
            changed = true;
        }
        return changed;
    }
}
