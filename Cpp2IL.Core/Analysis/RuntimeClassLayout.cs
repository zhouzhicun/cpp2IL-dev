using System;
using System.Buffers.Binary;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Application-local evidence for runtime fields, which are absent from managed field metadata.</summary>
public sealed class RuntimeClassLayout
{
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, RuntimeClassLayout> Cache = new();
    private readonly (int Table, int Depth)? _detected;
    private readonly HashSet<(int Table, int Depth)> _observed = new();
    public int? DetectedDepth => _detected?.Depth;
    public int? DetectedTable => _detected?.Table;
    public string Source { get; }
    public int EvidenceCount { get; }
    public static RuntimeClassLayout For(ApplicationAnalysisContext app) => Cache.GetValue(app, a => new(a));
    private RuntimeClassLayout(ApplicationAnalysisContext app)
    {
        var counts = new Dictionary<(int Table, int Depth), int>();
        if (app.Binary.PointerSizeBytes == 8 && app.Binary.IsLittleEndian)
        {
            var raw = app.Binary.GetEntirePrimaryExecutableSection();
            for (var offset = 0; offset <= raw.Length - 36; offset += 4)
            {
                if ((BinaryPrimitives.ReadUInt32LittleEndian(raw.Slice(offset, 4)) & 0xFFC00000U) != 0x39400000U) continue;
                if (Decode(raw.Slice(offset, 36)) is { } pair) counts[pair] = counts.GetValueOrDefault(pair) + 1;
            }
        }
        var supported = counts.Where(p => p.Value >= 2).ToArray();
        foreach (var pair in counts.Keys) _observed.Add(pair);
        if (counts.Count == 1 && supported.Length == 1) { _detected = supported[0].Key; EvidenceCount = supported[0].Value; }
        Source = _detected.HasValue ? "native hierarchy-check consensus" : "unresolved";
        Logging.Logger.InfoNewline($"Il2CppClass hierarchy layout: depth={_detected?.Depth.ToString("X") ?? "unknown"}, table={_detected?.Table.ToString("X") ?? "unknown"}, source={Source}, matching native sequences={EvidenceCount}", "RuntimeClassLayout");
    }
    internal bool Allows(long table, long depth) => _detected.HasValue && table == _detected.Value.Table && depth == _detected.Value.Depth;
    public bool Contradicts(int table, int depth) => _observed.Any(pair => pair.Table != table || pair.Depth != depth);

    // LDRB depth/object, LDRB depth/target, CMP, B.LO failure,
    // LDR hierarchy/object, SUB targetDepth,1, LDR hierarchy[index*8], CMP target, B.NE same failure.
    // Decode register dependencies and both branch destinations, not just nearby offset constants.
    internal static (int Table, int Depth)? Decode(ReadOnlySpan<byte> bytes)
    {
        if (bytes.Length < 36) return null;
        var w = new uint[9]; for (var i = 0; i < w.Length; i++) w[i] = BinaryPrimitives.ReadUInt32LittleEndian(bytes.Slice(i * 4, 4));
        int Rd(int i) => (int)(w[i] & 31); int Rn(int i) => (int)((w[i] >> 5) & 31); int Rm(int i) => (int)((w[i] >> 16) & 31);
        int Target(int i) => i * 4 + ((int)(w[i] << 8) >> 13) * 4;
        if ((w[0] & 0xFFC00000U) != 0x39400000U || (w[1] & 0xFFC00000U) != 0x39400000U
            || ((w[0] >> 10) & 4095) != ((w[1] >> 10) & 4095)
            || (w[2] & 0xFFE0FC1FU) != 0x6B00001FU || Rn(2) != Rd(0) || Rm(2) != Rd(1)
            || (w[3] & 0xFF00001FU) != 0x54000003U
            || (w[4] & 0xFFC00000U) != 0xF9400000U || Rn(4) != Rn(0)
            || (w[5] & 0xFFFFFC00U) != 0xD1000400U || Rn(5) != Rd(1)
            || (w[6] & 0xFFE0FC00U) != 0xF8607800U || Rn(6) != Rd(4) || Rm(6) != Rd(5)
            || (w[7] & 0xFFE0FC1FU) != 0xEB00001FU || Rn(7) != Rd(6) || Rm(7) != Rn(1)
            || (w[8] & 0xFF00001FU) != 0x54000001U || Target(3) != Target(8)
            || Rd(0) == Rn(0) || Rd(0) == Rn(1) || Rd(1) == Rn(0) || Rd(1) == Rn(1) || Rd(0) == Rd(1)
            || Rd(4) == Rn(1) || Rd(4) == Rd(1) || Rd(5) == Rn(1) || Rd(5) == Rd(4) || Rd(6) == Rn(1)
            || Rn(0) == Rn(1) || Rn(0) == 31 || Rn(1) == 31
            || new[] { 0, 1, 4, 5, 6 }.Any(i => Rd(i) == 31)) return null;
        var depth = (int)((w[0] >> 10) & 4095); var table = (int)((w[4] >> 10) & 4095) * 8;
        return depth > 0 && table > 0 ? (table, depth) : null;
    }
}
