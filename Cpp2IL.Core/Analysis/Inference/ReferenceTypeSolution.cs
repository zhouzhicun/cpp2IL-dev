using System;
using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>
/// One reference-inference epoch. Collecting and solving facts does not mutate the
/// working graph. Commit validates all input locals before projecting any decision.
/// Instances are method-local and short lived; they do not retain a previous CFG.
/// </summary>
internal sealed class ReferenceTypeSolution
{
    private sealed record State(TypeAnalysisContext? Type, TypeAnalysisContext? Seed, ReferenceTypeResolution? Resolution);
    private readonly Dictionary<LocalVariable, State> _inputs = new();
    private readonly Dictionary<LocalVariable, State> _outputs = new();
    private bool _committed;

    internal ReferenceTypeSolution(IEnumerable<LocalVariable> locals)
    {
        foreach (var local in locals)
            _inputs.TryAdd(local, new(local.Type, local.ReferenceTypeSeed, local.ReferenceTypeResolution));
    }

    internal TypeAnalysisContext? Seed(LocalVariable local) => Output(local).Seed;

    internal void SetSeed(LocalVariable local, TypeAnalysisContext? seed)
        => _outputs[local] = Output(local) with { Seed = seed };

    internal void Resolve(LocalVariable local, ReferenceTypeResolution resolution, TypeAnalysisContext? type)
        => _outputs[local] = Output(local) with { Type = type, Resolution = resolution };

    internal void Release(LocalVariable local)
    {
        var state = Output(local);
        if (state.Resolution is not { } previous) return;
        _outputs[local] = state with
        {
            Type = ReferenceTypeConstraints.Same(state.Type, previous.Type) ? state.Seed : state.Type,
            Resolution = null,
        };
    }

    private State Output(LocalVariable local) => _outputs.TryGetValue(local, out var state) ? state : _inputs[local];

    // This batch is committed immediately by the solver, before another rule can
    // rewrite the CFG. It is not a persistent cache or a cross-thread transaction.
    internal bool Commit()
    {
        if (_committed) throw new InvalidOperationException("Reference solution has already been committed.");
        foreach (var (local, expected) in _inputs)
            if (!ReferenceEquals(local.Type, expected.Type) || !ReferenceEquals(local.ReferenceTypeSeed, expected.Seed)
                || !ReferenceEquals(local.ReferenceTypeResolution, expected.Resolution))
                throw new InvalidOperationException("Reference inference inputs changed before commit.");
        _committed = true;
        var changed = false;
        foreach (var (local, state) in _outputs)
        {
            local.ReferenceTypeSeed = state.Seed;
            local.ReferenceTypeResolution = state.Resolution;
            if (ReferenceTypeConstraints.Same(local.Type, state.Type)) continue;
            local.Type = state.Type;
            changed = true;
        }
        return changed;
    }
}
