using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.ISIL;

/// <summary>Unboxed value size, or pointer size for a reference: Il2CppClass.stack_slot_size.
/// The represented type is part of the evidence; unknown T is never replaced with zero.</summary>
public sealed record RuntimeTypeSize(TypeAnalysisContext Type) : IOperand
{
    public override string ToString() => $"sizeof({Type.FullName})";
}
