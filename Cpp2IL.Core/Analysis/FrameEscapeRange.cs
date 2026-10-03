using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Bound a frame address by an exact managed argument contract; unknown native consumers keep the conservative range.</summary>
internal static class FrameEscapeRange
{
    internal static long? Size(MethodAnalysisContext method, Instruction instruction, int operandIndex, LocalVariable slot)
    {
        if (!instruction.HasSignatureArguments || instruction.Operands[0] is not MethodAnalysisContext target) return null;
        var argument = operandIndex - (instruction.OpCode == OpCode.Call ? 2 : 1);
        TypeAnalysisContext? expected;
        if (!target.IsStatic && argument == 0)
            expected = target.Name == ".ctor" && target.DeclaringType is { IsValueType: true } owner ? owner : null;
        else
        {
            argument -= target.IsStatic ? 0 : 1;
            if (argument < 0 || argument >= target.Parameters.Count) return null;
            var parameter = target.Parameters[argument].ParameterType;
            // ref T can be the first element of a counted native buffer. Its
            // prototype alone does not prove a one-element memory footprint.
            expected = parameter is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
                && parameter.IsValueType && TypeSizes.UnboxedSize(parameter, method.AppContext.Binary.PointerSizeBytes) > 16 ? parameter : null;
        }
        if (expected == null || expected.HasAnyGenericParameters()
            || !Inference.ReferenceTypeConstraints.Same(expected, slot.Type)) return null;
        var size = expected.IsValueType ? TypeSizes.UnboxedSize(expected, method.AppContext.Binary.PointerSizeBytes)
            : method.AppContext.Binary.PointerSizeBytes;
        return size is > 0 and <= 4096 ? size : null;
    }
}
