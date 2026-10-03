using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>
/// A reference compared with a typed object is that type: a stack-slot copy of a <c>T</c> tested against the
/// <c>T</c> local. Only for locals the code dereferences, so a compare of unrelated register garbage types nothing.
/// </summary>
public sealed class ComparisonTypeInferrer : ITypeInferrer
{
    public string Name => "comparison";

    public bool Infer(Instruction instruction, InferenceContext context)
    {
        if (instruction is not { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, LocalVariable left, LocalVariable right] })
            return false;

        if (left.Type is { IsValueType: false } leftType && !LocalVariables.IsMetadataHandle(leftType) && right.Type == null && context.Dereferenced.Contains(right))
            return LocalVariables.SetTypeIfUnknown(right, leftType);
        if (right.Type is { IsValueType: false } rightType && !LocalVariables.IsMetadataHandle(rightType) && left.Type == null && context.Dereferenced.Contains(left))
            return LocalVariables.SetTypeIfUnknown(left, rightType);
        return false;
    }
}
