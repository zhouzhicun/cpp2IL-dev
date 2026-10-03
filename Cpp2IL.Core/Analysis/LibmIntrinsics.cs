using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Calls into libm through the PLT (<c>sinf</c>, <c>powf</c>, ...) are what <c>MathF.Sin</c>/<c>Math.Pow</c> compile
/// to, so they lift straight to those calls, with the float argument and result registers instead of the integer
/// ones an unknown callee would get.
/// </summary>
public static class LibmIntrinsics
{
    internal static Instruction? Remainder(string? import)
    {
        var width = import switch { "fmodf" => 32, "fmod" => 64, _ => 0 };
        return width == 0 ? null : new Instruction(-1, OpCode.Modulo,
            new Register(null, "V0"), new Register(null, "V0"), new Register(null, "V1")) { FloatingArithmeticWidth = width };
    }

    private static readonly Dictionary<string, (string Name, int Arity)> Map = new()
    {
        ["sinf"] = ("Sin", 1), ["cosf"] = ("Cos", 1), ["tanf"] = ("Tan", 1),
        ["asinf"] = ("Asin", 1), ["acosf"] = ("Acos", 1), ["atanf"] = ("Atan", 1), ["atan2f"] = ("Atan2", 2),
        ["sinhf"] = ("Sinh", 1), ["coshf"] = ("Cosh", 1), ["tanhf"] = ("Tanh", 1),
        ["powf"] = ("Pow", 2), ["sqrtf"] = ("Sqrt", 1), ["cbrtf"] = ("Cbrt", 1),
        ["expf"] = ("Exp", 1), ["logf"] = ("Log", 1), ["log10f"] = ("Log10", 1), ["log2f"] = ("Log2", 1),
        ["floorf"] = ("Floor", 1), ["ceilf"] = ("Ceiling", 1), ["truncf"] = ("Truncate", 1),
        ["fabsf"] = ("Abs", 1),
        ["sin"] = ("Sin", 1), ["cos"] = ("Cos", 1), ["tan"] = ("Tan", 1),
        ["asin"] = ("Asin", 1), ["acos"] = ("Acos", 1), ["atan"] = ("Atan", 1), ["atan2"] = ("Atan2", 2),
        ["sinh"] = ("Sinh", 1), ["cosh"] = ("Cosh", 1), ["tanh"] = ("Tanh", 1),
        ["pow"] = ("Pow", 2), ["sqrt"] = ("Sqrt", 1), ["cbrt"] = ("Cbrt", 1),
        ["exp"] = ("Exp", 1), ["log"] = ("Log", 1), ["log10"] = ("Log10", 1), ["log2"] = ("Log2", 1),
        ["floor"] = ("Floor", 1), ["ceil"] = ("Ceiling", 1), ["trunc"] = ("Truncate", 1),
        ["fabs"] = ("Abs", 1),
    };

    // round uses away-from-zero ties, whereas the one-argument Math.Round
    // uses ties-to-even. fmin/fmax have different single-NaN semantics from
    // Math.Min/Max. These imports need dedicated contracts, not name aliases.

    /// <summary>The Math/MathF method a libm import stands for, with whether it is the single-precision variant.</summary>
    public static (string Name, int Arity, bool IsSingle)? Describe(MethodAnalysisContext context, ulong target)
    {
        if (Arm64ImportResolver.GetImportName(context.AppContext, target) is not { } import || !Map.TryGetValue(import, out var entry))
            return null;

        return (entry.Name, entry.Arity, import.EndsWith('f'));
    }
}
