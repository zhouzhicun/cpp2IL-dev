using System.Linq;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

internal static class NativeExceptionDiagnostics
{
    // Ordinary CFG reachability is not exception reachability. Keep the native contract
    // visible even if the working graph has already discarded every landing-pad block.
    internal static string? Describe(MethodAnalysisContext method)
    {
        var diagnostic = Describe(method.UnderlyingPointer, method.NativeExceptionFlow?.Frame ?? method.NativeUnwindInfo,
            method.NativeExceptionFlow?.UnwindIssue ?? method.NativeUnwindIssue);
        if (diagnostic != null && method.NativeExceptionFlow?.Regions is { IsComplete: false } graph)
            diagnostic += "; exception control flow unresolved: " + string.Join("; ", graph.Issues.Take(4));
        return diagnostic;
    }

    internal static string? Describe(ulong method, ElfUnwindIndex.Frame? frame, string? unwindIssue)
    {
        if (unwindIssue != null)
            return $"offset: 0x{method:X}(method) => Native unwind coverage unresolved: {unwindIssue}";
        if (frame == null) return null;
        if (frame.ExceptionDataIssue != null)
            return $"offset: 0x{frame.Start:X}(method) => Native exception table unresolved at LSDA 0x{frame.Lsda:X}: {frame.ExceptionDataIssue}";
        var regions = frame.CallSites.Where(s => s.LandingPad != 0 && s.End > s.Start).ToArray();
        if (regions.Length == 0) return null; // unwind metadata alone does not imply a managed handler.
        var ranges = string.Join(", ", regions.Take(8).Select(s => $"[0x{s.Start:X},0x{s.End:X})->0x{s.LandingPad:X} action={s.Action}"));
        var rest = regions.Length > 8 ? $", +{regions.Length - 8} regions" : "";
        return $"offset: 0x{regions[0].LandingPad:X} => Native exception handling not recovered: LSDA 0x{frame.Lsda:X}; {ranges}{rest}";
    }
}
