using System;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Pipeline;

/// <summary>Where in a method's analysis a pass may run. The boundaries (SSA build, SSA removal) are one-shot.</summary>
public enum AnalysisPhase
{
    Ssa,
    PostSsa,
}

/// <summary>
/// The kinds of facts a pass reads and writes. The manager re-runs a pass only when a fact it reads was written since
/// it last ran. <see cref="All"/> is the safe default for a pass that has not been classified yet.
/// </summary>
[Flags]
public enum AnalysisFacts
{
    None = 0,
    /// <summary>Local variable types.</summary>
    Types = 1 << 0,
    /// <summary>Field references resolved from memory operands.</summary>
    Fields = 1 << 1,
    /// <summary>Call targets (direct, virtual, interface, delegate) and their arguments.</summary>
    Calls = 1 << 2,
    /// <summary>Instructions rewritten, inserted or removed inside blocks.</summary>
    Instructions = 1 << 3,
    /// <summary>Blocks and edges.</summary>
    Cfg = 1 << 4,
    All = Types | Fields | Calls | Instructions | Cfg,
}

/// <summary>One step of the analysis: runs on a method and reports whether it changed anything.</summary>
public interface IAnalysisPass
{
    string Name { get; }
    AnalysisPhase Phase { get; }
    AnalysisFacts Reads { get; }
    AnalysisFacts Writes { get; }

    /// <summary>Runs the pass. The return value is advisory: the manager also detects changes itself.</summary>
    bool Run(MethodAnalysisContext method);
}

/// <summary>A pass over an existing static entry point, for the migration of the hand-ordered pipeline.</summary>
public sealed class DelegatePass(string name, AnalysisPhase phase, Func<MethodAnalysisContext, bool> run, AnalysisFacts reads = AnalysisFacts.All, AnalysisFacts writes = AnalysisFacts.All) : IAnalysisPass
{
    public string Name { get; } = name;
    public AnalysisPhase Phase { get; } = phase;
    public AnalysisFacts Reads { get; } = reads;
    public AnalysisFacts Writes { get; } = writes;

    public bool Run(MethodAnalysisContext method) => run(method);

    /// <summary>Wraps a void entry point; the manager's own change detection decides whether it did anything.</summary>
    public static DelegatePass Of(string name, AnalysisPhase phase, Action<MethodAnalysisContext> run, AnalysisFacts reads = AnalysisFacts.All, AnalysisFacts writes = AnalysisFacts.All)
        => new(name, phase, m => { run(m); return false; }, reads, writes);
}
