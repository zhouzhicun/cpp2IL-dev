using System.Collections.Generic;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Recover a runtime element class only from an exact array allocation, never its covariant signature.</summary>
internal static class ExactArrayElementType
{
    internal static TypeAnalysisContext? Resolve(MethodAnalysisContext method, Instruction use, IOperand klass, MatchContext context)
    {
        var elementOffset = RuntimeLayoutContract.Offset(method.AppContext, "Il2CppClass.element_class", method.AppContext.Binary.is32Bit ? 0x20 : 0x40);
        if (Value(klass, use, context, []) is not MemoryOperand { Index: null, Scale: 0, Base: { } classPointer } element
            || element.Addend != elementOffset
            || Value(classPointer, use, context, []) is not MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable array }) return null;
        return ArrayElementCheckRecovery.ExactArray(array, use, context, [])?.ElementType;
    }

    private static IOperand? Value(IOperand operand, Instruction use, MatchContext context, HashSet<LocalVariable> seen)
    {
        if (operand is not LocalVariable local) return operand;
        if (seen.Count >= 32 || !seen.Add(local) || !ArrayElementAddressRecovery.Stable(local, context)
            || !context.Definitions.TryGetValue(local, out var definition) || !context.Dominates(definition, use)
            || definition is not { OpCode: OpCode.Move, IntegerMoveWidth: 0 or 64, Operands: [_, var source] }
            || definition.NativeMemoryAccess is { Ordered: true }) return null;
        return Value(source, definition, context, seen);
    }
}
