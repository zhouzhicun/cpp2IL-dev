using System.Linq;
namespace Cpp2IL.Core.Analysis.Pipeline;

/// <summary>
/// A per-thread count of mutations to the analysis model (instructions created or rewritten, local types set). The
/// pass manager compares it before and after a pass to learn whether the pass did anything, without snapshotting.
/// </summary>
public static class AnalysisMutation
{
    [System.ThreadStatic] private static long _count;

    public static long Count => _count;

    /// <summary>While set, the first few callers of <see cref="Note"/> are recorded (pass debugging).</summary>
    [System.ThreadStatic] public static System.Collections.Generic.List<string>? Capture;

    public static void Note()
    {
        _count++;
        if (Capture is { Count: < 6 } capture)
        {
            var trace = new System.Diagnostics.StackTrace(1, false);
            capture.Add(string.Join(" <- ", System.Linq.Enumerable.Range(0, System.Math.Min(5, trace.FrameCount)).Select(i => trace.GetFrame(i)?.GetMethod() is { } f ? f.DeclaringType?.Name + "." + f.Name : "?")));
        }
    }
}
