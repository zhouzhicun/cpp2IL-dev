using System;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Prove array + header + index * sizeof(T) without guessing an open generic's stride.</summary>
internal static class RuntimeArrayElementProbe
{
    private readonly record struct Parts(LocalVariable? Array, LocalVariable? Index, long Constant);

    internal static ArrayAccess? Probe(IOperand address, Instruction use, TypeAnalysisContext element, MatchContext context)
    {
        if (context.Method.AppContext.Binary.PointerSizeBytes != 8
            || Parse(address, use, element, context, 0) is not { Array: { } array, Index: { } index, Constant: 32 }
            || !ArrayElementAddressRecovery.CheckedElementStore(use, array, index, context)) return null;
        return new ArrayAccess(array, index);
    }

    private static Parts? Parse(IOperand value, Instruction use, TypeAnalysisContext element, MatchContext context, int depth)
    {
        if (depth > 16) return null;
        if (value is Immediate constant) return new(null, null, constant.Value);
        if (value is not LocalVariable local || !ArrayElementAddressRecovery.Stable(local, context)) return null;
        context.Definitions.TryGetValue(local, out var definition);
        if (definition != null && !context.Dominates(definition, use)) return null;
        if (local.Type is SzArrayTypeAnalysisContext array && ReferenceTypeConstraints.Same(array.ElementType, element))
            return new(local, null, 0);
        if (definition == null) return null;
        if (RuntimeInvokerRecovery.PlainPointerMove(definition))
            return Parse(definition.Operands[1], definition, element, context, depth + 1);
        if (definition is { OpCode: OpCode.Multiply, IntegerArithmeticWidth: 64, Operands: [_, var left, var right] })
        {
            if (RuntimeSizedCopyRecovery.ResolveSize(right, definition, context) is { } size
                && ReferenceTypeConstraints.Same(size.Type, element)
                && left is LocalVariable index && ArrayElementAddressRecovery.Stable(index, context))
                return new(null, index, 0);
            if (RuntimeSizedCopyRecovery.ResolveSize(left, definition, context) is { } reversedSize
                && ReferenceTypeConstraints.Same(reversedSize.Type, element)
                && right is LocalVariable reversedIndex && ArrayElementAddressRecovery.Stable(reversedIndex, context))
                return new(null, reversedIndex, 0);
            return null;
        }
        if (definition is not { OpCode: OpCode.Add, IntegerArithmeticWidth: 64, Operands: [_, var a, var b] }
            || Parse(a, definition, element, context, depth + 1) is not { } lhs
            || Parse(b, definition, element, context, depth + 1) is not { } rhs
            || lhs.Array != null && rhs.Array != null || lhs.Index != null && rhs.Index != null) return null;
        try { return new(lhs.Array ?? rhs.Array, lhs.Index ?? rhs.Index, checked(lhs.Constant + rhs.Constant)); }
        catch (OverflowException) { return null; }
    }
}
