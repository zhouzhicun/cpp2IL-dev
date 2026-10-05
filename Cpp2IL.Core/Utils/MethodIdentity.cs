using System.Collections.Generic;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

internal static class MethodIdentity
{
    internal static bool Same(MethodAnalysisContext a, MethodAnalysisContext b)
        => TypeIdentity.SameMethod(a, b);

    internal static bool SameArguments(IReadOnlyList<TypeAnalysisContext> a, IReadOnlyList<TypeAnalysisContext> b)
    {
        if (a.Count != b.Count)
            return false;
        for (var i = 0; i < a.Count; i++)
            if (!SameType(a[i], b[i]))
                return false;
        return true;
    }

    internal static bool SameType(TypeAnalysisContext? a, TypeAnalysisContext? b)
        => TypeIdentity.Same(a, b);
}
