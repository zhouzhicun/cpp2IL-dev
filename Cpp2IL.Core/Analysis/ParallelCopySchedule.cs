using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis;

/// <summary>Lower simultaneous edge values without destroying an input still needed by another copy.</summary>
internal static class ParallelCopySchedule
{
    internal readonly record struct Transfer(LocalVariable Destination, IOperand Source);

    internal static List<Transfer> Build(IReadOnlyList<Transfer> transfers, Func<LocalVariable, LocalVariable> snapshot)
    {
        var pending = new Dictionary<LocalVariable, IOperand>();
        foreach (var transfer in transfers)
            if (!ReferenceEquals(transfer.Destination, transfer.Source)) pending.Add(transfer.Destination, transfer.Source);
        if (pending.Count < 2) return pending.Select(p => new Transfer(p.Key, p.Value)).ToList();

        // Reverse dependencies avoid repeatedly scanning every copy for every ready value.
        var readers = new Dictionary<LocalVariable, HashSet<LocalVariable>>();
        var inputs = new Dictionary<LocalVariable, HashSet<LocalVariable>>();
        foreach (var (destination, source) in pending)
        {
            inputs[destination] = OperandLocals.Read(source).Where(pending.ContainsKey).ToHashSet();
            foreach (var input in inputs[destination])
            {
                if (!readers.TryGetValue(input, out var uses)) readers[input] = uses = [];
                uses.Add(destination);
            }
        }
        var ready = new Queue<LocalVariable>(pending.Keys.Where(d => !readers.ContainsKey(d)));
        var cycleCandidates = new Queue<LocalVariable>(pending.Keys);
        var result = new List<Transfer>(pending.Count);
        while (pending.Count != 0)
        {
            if (!ready.TryDequeue(out var destination))
            {
                // A cycle needs one snapshot of the OLD value, not of its incoming
                // source. Substitute every nested read of that value before writing it.
                // Do not restart a dictionary scan over earlier removed entries
                // for every disjoint cycle in a wide phi bundle.
                while (!pending.ContainsKey(cycleCandidates.Peek())) cycleCandidates.Dequeue();
                destination = cycleCandidates.Dequeue();
                var saved = snapshot(destination);
                result.Add(new(saved, destination));
                foreach (var user in readers[destination])
                {
                    pending[user] = OperandLocals.Rewrite(pending[user], value => ReferenceEquals(value, destination) ? saved : value);
                    inputs[user].Remove(destination);
                }
                readers.Remove(destination);
            }
            if (!pending.Remove(destination, out var source)) continue;
            result.Add(new(destination, source));
            foreach (var input in inputs[destination])
                if (readers.TryGetValue(input, out var uses))
                {
                    uses.Remove(destination);
                    if (uses.Count == 0) { readers.Remove(input); ready.Enqueue(input); }
                }
        }
        return result;
    }
}
