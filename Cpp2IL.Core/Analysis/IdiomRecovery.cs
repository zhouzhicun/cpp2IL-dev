using Cpp2IL.Core.Analysis.Idioms;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Runs the declarative idioms (see <see cref="IdiomEngine"/>) that restore managed operations from their IL2CPP shapes.</summary>
public static class IdiomRecovery
{
    private static readonly System.Collections.Generic.List<Idiom> Idioms = [.. VectorIdioms.All, .. RuntimeIdioms.All, .. ArrayIdioms.All, .. ArithmeticIdioms.All];

    public static bool Run(MethodAnalysisContext method) => IdiomEngine.Run(method, Idioms, "Idiom");
}
