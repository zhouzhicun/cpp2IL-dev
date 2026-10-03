using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>
/// One rule of type inference, keyed on the shape of a single instruction. Rules are monotonic: they only fill an
/// unknown type or refine one (object to a class, interface to a class), never widen or drop one.
/// </summary>
public interface ITypeInferrer
{
    string Name { get; }

    /// <summary>Applies the rule to <paramref name="instruction"/>; true when a type was set or refined.</summary>
    bool Infer(Instruction instruction, InferenceContext context);
}
