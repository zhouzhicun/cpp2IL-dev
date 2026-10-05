using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

internal static class AggregateArrayLoadRecovery
{
    internal readonly record struct Piece(LocalVariable Value, long Offset, int Width);
    private sealed record Capture(LocalVariable Value, IOperand Access, Instruction First, long Size, IReadOnlyList<Instruction> Covered, string Detector);

    // Keep lane reads native: an eight-byte SIMD lane is not a four-byte float field. Only consumers
    // proving a complete copy may use this transient provenance, and only used snapshots are emitted.
    internal static bool Run(MethodAnalysisContext method)
    {
        var context = new MatchContext(method);
        var pieces = new Dictionary<Instruction, Piece>();
        var captures = new List<Capture>();
        var detector = new StructValueReadDetector(context);
        var fields = new StructFieldReadDetector(context);
        var archive = method.InstructionEvidence;
        var fingerprint = archive?.HasRecognitionCache == true ? archive.Fingerprint(context.Cfg) : null;
        foreach (var block in context.Cfg.Blocks)
        for (var at = 0; at < block.Instructions.Count; at++)
        {
            if (fingerprint != null && archive!.IsRecognized(block.Instructions[at], fingerprint)) continue;
            IOperand access; TypeAnalysisContext type; long size; IReadOnlyList<StructValueReadDetector.Part> parts; int last; string name;
            if (detector.Probe(block, at) is { } evidence)
            {
                access = evidence.Source; type = evidence.Type; size = evidence.Size; parts = evidence.Parts;
                last = evidence.LastPosition; name = nameof(StructValueReadDetector);
            }
            else if (fields.Probe(block, at) is { } fieldEvidence)
            {
                access = fieldEvidence.Source; type = fieldEvidence.Type; size = fieldEvidence.Size; parts = fieldEvidence.Parts;
                last = fieldEvidence.LastPosition; name = nameof(StructFieldReadDetector);
            }
            else continue;
            var value = new LocalVariable("valueSnapshot", new Register(null, "AGGREGATE_VALUE_" + captures.Count), type);
            captures.Add(new(value, access, parts[0].Read, size, parts.Select(p => p.Read).ToArray(), name));
            foreach (var part in parts) pieces.Add(part.Read, new(value, part.Offset, part.Width));
            at = last;
        }
        if (pieces.Count == 0) return false;
        var changed = FrameValueArgumentCopyRecovery.Run(method, pieces);
        changed |= AggregateLaneStoreRecovery.Run(method, pieces);
        changed |= GenericHfaSnapshotRecovery.Run(method, pieces);
        if (!changed) return false;
        // Consumers have now committed their proofs. Materialize at the original read, never at the
        // later call/store: source array contents may have changed in between.
        var used = context.Cfg.Instructions.SelectMany(MatchContext.ReadLocals).ToHashSet();
        foreach (var capture in captures.Where(c => used.Contains(c.Value)))
        {
            method.Locals.Add(capture.Value);
            var access = capture.Access is ArrayAccess array ? AggregateArrayStoreRecovery.ManagedIndex(array, capture.First, context) : capture.Access;
            var recovered = new Instruction(-1, OpCode.Move, capture.Value, access)
                { Address = capture.First.Address, AggregateStoreSize = capture.Size };
            context.InsertBefore(capture.First, recovered);
            foreach (var read in capture.Covered) read.ReadEffectsRepresentedBy = recovered;
            archive?.RecordRecognition(capture.Detector, capture.Covered, recovered, context.Cfg);
        }
        return true;
    }
}
