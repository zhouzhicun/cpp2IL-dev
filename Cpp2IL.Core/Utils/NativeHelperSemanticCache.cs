using System;
using System.Collections.Generic;

namespace Cpp2IL.Core.Utils;

/// <summary>Per-input immutable native proofs; a deferred lookup is retried when new evidence is registered.</summary>
internal sealed class NativeHelperSemanticCache
{
    private sealed record Entry(NativeHelperSummary? Summary, long Revision);
    private readonly Dictionary<ulong, Entry> _entries = new();
    private readonly HashSet<ulong> _active = new();
    private readonly object _gate = new();
    private object? _layout;
    private long _revision;

    internal NativeHelperSummary? Resolve(ulong address, object? layout, Func<ulong, NativeHelperSummary?> analyze)
    {
        // Reentrant locking allows a proof to resolve its children, and prevents duplicate analysis
        // by parallel callers. Cycles defer rather than recursively inventing a semantic fact.
        lock (_gate)
        {
            if (!ReferenceEquals(layout, _layout))
            {
                if (_active.Count != 0) return null;
                _layout = layout; _entries.Clear(); _revision++;
            }
            if (_entries.TryGetValue(address, out var entry) && (entry.Summary != null || entry.Revision == _revision)) return entry.Summary;
            if (!_active.Add(address)) return null;
            var revisionBefore = _revision;
            try
            {
                var summary = analyze(address);
                if (summary != null)
                {
                    summary = summary with
                    {
                        EvidenceAddresses = Array.AsReadOnly(System.Linq.Enumerable.ToArray(summary.EvidenceAddresses)),
                        Dependencies = Array.AsReadOnly(System.Linq.Enumerable.ToArray(summary.Dependencies))
                    };
                    _revision++;
                }
                // If a child added evidence during this attempt, allow the parent to retry on its next visit.
                _entries[address] = new(summary, summary == null ? revisionBefore : _revision);
                return summary;
            }
            finally { _active.Remove(address); }
        }
    }
}
