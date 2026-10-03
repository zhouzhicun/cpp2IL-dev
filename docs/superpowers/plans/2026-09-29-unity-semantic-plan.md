# Unity semantics and Roslyn pilot implementation plan

> **For agentic workers:** Use superpowers:executing-plans and test-driven-development. This is an existing non-git workspace; preserve backups, diffs and test logs instead of commits. Execute locally, with one final independent code review.

**Goal:** Recover Unity member semantics, expose typed high-level expressions, then test a C# compiler backend in the user-requested copy.

**Architecture:** Metadata layout + bounded native accessor proofs feed a read-only high-level method snapshot. Existing CIL output remains available. Roslyn consumes that snapshot in the copied tree only.

**Tech Stack:** C#, Disarm ARM64, existing Cpp2IL contexts/CFG, Microsoft.CodeAnalysis from the installed .NET SDK, AsmResolver references for comparison.

**Spec:** ../specs/2026-09-29-unity-semantic-design.md

## Constraints and review focus

- Exact managed identities and real input-specific layouts; no offset-only global table or guesses for native engine storage.
- Do not replace an address with a property value; preserve setter mutation, byref receiver, instruction order and possible exceptions.
- Accessor proof covers the whole bounded body; no ignoring extra instructions or accepting a getter as a setter.
- Unknown operations block the C# pilot, not silently generate default/throw bodies counted as success.
- Copy only after the original stage is tested; Roslyn dependencies and code stay exclusively in 0929.

## Tasks

1. `Cpp2IL.Core/Analysis/Unity/UnityMemberMap.cs`, `Arm64AccessorProof.cs`; tests `UnityMemberMapTests.cs`.
   - [x] Write failing tests for exact scalar loads/stores, reference/native separation, rejected computed/partial/ambiguous/virtual accessors and correct register use.
   - [x] Implement `UnityMemberMap.GetOrCreate(app)`, `Fields(type)`, `Accessor(method)`, `EquivalentAccessor(field,write)` backed by TypeMemoryLayoutIndex and actual property metadata.
   - [x] Run tests and export real Unity mappings using `tools/semantic-audit`.
2. `Cpp2IL.Core/Analysis/HighLevel/HighLevelModel.cs`, `HighLevelBuilder.cs`; tests `HighLevelExpressionTests.cs`.
   - [x] Pin typed nested addresses, call/accessor identities, effect order, scalar widths, CFG edges and unsupported propagation in failing tests.
   - [x] Implement `HighLevelBuilder.Build(method)` after analysis; attach no mutable optimizer state and preserve all provenance.
   - [x] Capture game samples and full core test results; write phase-one report.
3. `0929/Cpp2IL-development` snapshot and `0929/snapshot-manifest.json`.
   - [x] Copy all latest original code after phase-one verification; verify hashes before adding pilot code.
4. Copy-only `Cpp2IL.RoslynPilot` and tests/tool.
   - [x] Test compile/execute supported scalar/ref examples and blocked native/unknown/private/address cases.
   - [x] Generate Roslyn SyntaxNodes directly from high-level nodes; explicit type names/argument modes and structured diagnostics; compile with recorded reference assemblies.
   - [x] Run against Unity/game samples, save generated C#, per-method diagnostics, supported-method pilot DLL and coverage summary.
5. Verification and handoff.
   - [x] Independent review; reproduce and fix concrete findings with tests.
   - [x] Verify original tree has no Roslyn dependency, copied tree is complete, final artifacts match tested builds; document supported cases, exclusions and existing test failures.
