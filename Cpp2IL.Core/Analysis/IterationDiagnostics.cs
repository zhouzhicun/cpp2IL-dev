using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Text;
using System.Threading;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Counts completed fixed-point sweeps, including the final unchanged sweep.
/// Nested solvers have separate records: their rounds and inclusive timings must not be added to their parents.</summary>
internal sealed class IterationDiagnostics : IDisposable
{
    private static readonly string? ProfilePath = Environment.GetEnvironmentVariable("CPP2IL_ITERATION_PROFILE");
    internal static readonly bool Sampling = Environment.GetEnvironmentVariable("CPP2IL_ITERATION_SAMPLING") == "1";
    [ThreadStatic] internal static string? Stage;
    [ThreadStatic] private static IterationDiagnostics? _current;
    private static readonly object Gate = new();
    private static StreamWriter? _writer;
    private static long _nextId;
    private static int _methodsSinceFlush;
    private readonly IterationDiagnostics? _parent;
    private readonly MethodAnalysisContext _method;
    private readonly string _kind, _stage;
    private readonly int _limit;
    private readonly long _started, _id;
    private readonly Dictionary<string, int>? _changes;
    private readonly List<string> _last = [];
    private readonly Queue<string>? _tail;
    private string _status = "aborted";
    private bool _disposed;
    internal int Rounds { get; private set; }
    internal int ChangedRounds { get; private set; }

    internal static int Limit(string variable, int fallback)
    {
        var value = Environment.GetEnvironmentVariable(variable);
        if (string.IsNullOrWhiteSpace(value)) return fallback;
        if (int.TryParse(value, out var limit) && limit > 0) return limit;
        throw new ArgumentException($"{variable} must be a positive number of complete sweeps, got '{value}'.");
    }

    internal IterationDiagnostics(MethodAnalysisContext method, string kind, int limit)
    {
        _method = method; _kind = kind; _limit = limit; _stage = Stage ?? "direct";
        _parent = _current; _current = this;
        if (ProfilePath != null)
        {
            _id = Interlocked.Increment(ref _nextId);
            _started = Stopwatch.GetTimestamp();
            _changes = new(StringComparer.Ordinal); _tail = new();
        }
    }

    internal void BeginRound()
    {
        if (_limit >= 0 && Rounds >= _limit) Fail();
        Rounds++;
        _last.Clear();
    }

    internal bool Rule(bool changed, string rule)
    {
        if (!changed) return false;
        if (!_last.Contains(rule)) _last.Add(rule);
        if (_changes != null) _changes[rule] = _changes.TryGetValue(rule, out var count) ? count + 1 : 1;
        return true;
    }

    // Called only for rules that report changes, including the inferrer's surrounding load/word passes.
    internal static void Changed(string rule) => _current?.Rule(true, rule);

    internal void EndRound(bool changed)
    {
        if (changed) ChangedRounds++;
        else _status = "converged";
        if (_tail != null)
        {
            if (_tail.Count == 8) _tail.Dequeue();
            _tail.Enqueue($"{Rounds}:{string.Join(",", _last)}");
        }
    }

    internal void AtExistingCap()
    {
        if (_status == "converged") return;
        // These are the pre-existing 6/16/8 traversal budgets, not the calibrated type-fields
        // failure threshold. Keep their historical behavior for an isolated 5000 -> 30 A/B test;
        // report the unfinished traversal explicitly instead of claiming convergence.
        _status = Sampling ? "sample-cap" : "existing-cap";
    }

    private void Fail()
    {
        _status = "limit";
        throw new DecompilerException($"Iteration limit reached: {_kind}, stage={_stage}, method entry: 0x{_method.UnderlyingPointer:X}; " +
            $"completed {Rounds} sweeps (limit {_limit}), still changing: {string.Join(",", _last)}. Recovery failed; no partial body accepted.");
    }

    public void Dispose()
    {
        if (_disposed) return;
        _disposed = true; _current = _parent;
        if (ProfilePath == null) return;
        Write(_method, _id, _parent?._id ?? 0, _kind, _stage, Rounds, ChangedRounds, _limit, _status,
            (Stopwatch.GetTimestamp() - _started) * 1000d / Stopwatch.Frequency,
            string.Join(",", _last), string.Join(";", _changes!.OrderBy(p => p.Key).Select(p => $"{p.Key}={p.Value}")),
            string.Join("|", _tail!), false);
    }

    internal static void MethodFinished(MethodAnalysisContext method, bool emitted)
    {
        if (ProfilePath != null)
            Write(method, 0, 0, "method", "output", 0, 0, 0, emitted ? "emitted" : "failed", 0, "", "", "", true);
    }

    private static string Escape(string text) => text.Replace("\\", "\\\\").Replace("\t", "\\t").Replace("\r", "\\r").Replace("\n", "\\n");

    private static void Write(MethodAnalysisContext method, long id, long parent, string kind, string stage,
        int rounds, int changed, int limit, string status, double milliseconds, string last, string changes, string tail, bool methodEnd)
    {
        lock (Gate)
        {
            if (_writer == null)
            {
                Directory.CreateDirectory(Path.GetDirectoryName(Path.GetFullPath(ProfilePath!))!);
                _writer = new(new FileStream(ProfilePath!, FileMode.CreateNew, FileAccess.Write, FileShare.Read), new UTF8Encoding(false), 65536);
                _writer.WriteLine("assembly\tmethod\tnative_va\tid\tparent\tkind\tstage\trounds\tchanged_rounds\tlimit\tstatus\tinclusive_ms\tlast_changed\tchange_counts\ttail");
                AppDomain.CurrentDomain.ProcessExit += (_, _) => { lock (Gate) _writer?.Flush(); };
            }
            _writer.WriteLine(string.Join("\t", Escape(method.DeclaringType?.DeclaringAssembly.CleanAssemblyName ?? ""),
                Escape(method.FullNameWithSignature), $"0x{method.UnderlyingPointer:X}", id, parent, Escape(kind), Escape(stage),
                rounds, changed, limit, status, milliseconds.ToString("F3", CultureInfo.InvariantCulture), Escape(last), Escape(changes), Escape(tail)));
            if (status == "limit" || methodEnd && ++_methodsSinceFlush >= 64)
            { _writer.Flush(); _methodsSinceFlush = 0; }
        }
    }
}
