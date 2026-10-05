using System;
using System.Collections.Generic;
using System.Collections.ObjectModel;
using System.IO;
using System.Linq;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using System.Text.Json.Serialization;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Pipeline;

/// <summary>Immutable source evidence, separate from the mutable analysis/emission graph.
/// The initial evidence is always retained; verbose rewrite history is optional.</summary>
public sealed class InstructionEvidenceArchive
{
    public sealed record OperandEvidence(string Kind, string Text, string? Type, long? Offset,
        int? Scale, IReadOnlyList<OperandEvidence> Children);
    public sealed record Version(int Id, int Index, ulong Address, string Opcode,
        IReadOnlyList<OperandEvidence> Operands, int MemoryWidth, NativeMemoryAccess? Memory,
        NativeMemoryLane? Lane, NativeSimdOperation? Simd, int MoveWidth, int ShiftWidth,
        int ArithmeticWidth, int ComparisonWidth, int FloatingWidth, int FloatingMoveWidth, int SimdMoveWidth,
        int BitMoveWidth, long AggregateSize, string CallLayout, int? StackPointerOffset,
        IReadOnlyList<NativeStackArgument> StackArguments, string? CallName, string? ResolvedMethod);
    public sealed record Retirement(string Stage, Version Before);
    public sealed record Recognition(string Rule, IReadOnlyList<int> Covered, int Result,
        string ContextFingerprint, string State);
    public sealed record GraphEvidence(int Id, int[] Successors, Version[] Instructions);
    public sealed record SummaryReport(string Method, string Address, int Original, int Introduced,
        int Retired, int Recognitions, int CacheHits, int CacheInvalidations, int Active);
    public sealed record ArchiveReport(string Method, string Address, string NativeBytesHex,
        ReadOnlyCollection<Version> Original, ReadOnlyCollection<Version> Introduced,
        ReadOnlyCollection<Retirement> Retired, ReadOnlyCollection<Recognition> Recognitions,
        Version[] WorkingInstructions);

    private readonly Dictionary<Instruction, int> _ids = new();
    private readonly List<Version> _introduced = [];
    private readonly List<Retirement> _retired = [];
    private readonly List<Recognition> _recognitions = [];
    private readonly Dictionary<Instruction, (int Record, string Fingerprint)> _recognized = new();
    private static readonly object ExportLock = new();
    private bool _capturedOriginal;
    public ReadOnlyCollection<Version> Original { get; }
    public ReadOnlyCollection<Version> Introduced => _introduced.AsReadOnly();
    public ReadOnlyCollection<Retirement> Retired => _retired.AsReadOnly();
    public ReadOnlyCollection<Recognition> Recognitions => _recognitions.AsReadOnly();
    private readonly byte[] _nativeBytes;
    private readonly bool _recordHistory;
    private readonly Dictionary<Instruction, Version> _originalByInstruction = new();
    public string NativeBytesHex => Hex(_nativeBytes);
    public string Stage { get; private set; } = "initial-graph";
    public int CacheHits { get; private set; }
    public int CacheInvalidations { get; private set; }

    public InstructionEvidenceArchive(IEnumerable<Instruction> instructions, byte[]? nativeBytes = null, bool recordHistory = true)
    {
        _recordHistory = recordHistory;
        var source = instructions.ToArray();
        foreach (var instruction in source) Attach(instruction);
        var original = source.Select(Snapshot).ToArray();
        for (var n = 0; n < source.Length; n++) _originalByInstruction.Add(source[n], original[n]);
        Original = Array.AsReadOnly(original);
        _capturedOriginal = true;
        _nativeBytes = nativeBytes?.ToArray() ?? [];
    }

    /// <summary>Original lifting evidence, independent of the instruction's current semantic form.</summary>
    public Version? OriginalOf(Instruction instruction) => _originalByInstruction.GetValueOrDefault(instruction);

    private int Attach(Instruction instruction)
    {
        if (_ids.TryGetValue(instruction, out var id)) return id;
        id = _ids.Count + 1;
        _ids.Add(instruction, id);
        instruction.EvidenceArchive = this;
        if (_capturedOriginal && _recordHistory) _introduced.Add(Snapshot(instruction));
        return id;
    }

    public void BeginStage(ISILControlFlowGraph cfg, string stage)
    {
        Stage = stage;
        foreach (var instruction in cfg.Blocks.SelectMany(b => b.Instructions))
        {
            if (_ids.ContainsKey(instruction)) continue;
            Attach(instruction);
        }
    }

    public void EndStage() => Stage = "outside-pass";

    internal void BeforeRetirement(Instruction instruction)
    {
        if (_recordHistory) _retired.Add(new(Stage, Snapshot(instruction)));
    }

    public Version Snapshot(Instruction instruction)
        => new(Attach(instruction), instruction.Index, instruction.Address, instruction.OpCode.ToString(),
            Array.AsReadOnly(instruction.Operands.Select(o => Freeze(o, 0)).ToArray()),
            instruction.MemoryAccessSize, instruction.NativeMemoryAccess, instruction.NativeMemoryLane,
            instruction.NativeSimdOperation, instruction.IntegerMoveWidth, instruction.IntegerShiftWidth,
            instruction.IntegerArithmeticWidth, instruction.IntegerComparisonWidth, instruction.FloatingArithmeticWidth,
            instruction.FloatingMoveWidth, instruction.SimdMoveWidth, instruction.IntegerToFloatBitMoveWidth, instruction.AggregateStoreSize,
            instruction.CallArgumentLayout.ToString(), instruction.NativeStackPointerOffset,
            Array.AsReadOnly(instruction.NativeStackArguments.ToArray()), instruction.ResolvedCallName,
            instruction.PreResolvedMethod?.FullName);

    private OperandEvidence Freeze(IOperand operand, int depth)
    {
        if (depth > 12) return new("depth-limit", operand.GetType().Name, null, null, null, Array.Empty<OperandEvidence>());
        OperandEvidence Node(string text, string? type = null, long? offset = null, int? scale = null, params IOperand?[] children)
            => new(operand.GetType().Name, text, type, offset, scale,
                Array.AsReadOnly(children.Where(c => c != null).Select(c => Freeze(c!, depth + 1)).ToArray()));
        return operand switch
        {
            Instruction target => Node("instruction:" + Attach(target)),
            Block block => Node("block:" + block.ID),
            LocalVariable local => Node(local.Name + " @ " + local.Register, local.Type?.FullName),
            MemoryOperand memory => Node("memory", null, memory.Addend, memory.Scale, memory.Base, memory.Index),
            FieldReference field => Node(field.Field.Name, field.Field.FieldType.FullName, field.Offset, null, field.Local),
            ArrayAccess array => Node("array-element", array.Array.Type?.FullName, null, null, array.Array, array.Index),
            ArrayLength length => Node("array-length", null, null, null, length.Array),
            AddressOf address => Node("address-of", null, null, null, address.Target),
            MethodAnalysisContext method => Node(method.FullName),
            TypeAnalysisContext type => Node(type.FullName, type.FullName),
            _ => Node(operand.ToString() ?? operand.GetType().Name),
        };
    }

    // A conservative cache: any graph, operand, width or local-type change causes a
    // miss. Failed attempts are never permanently marked. This does not suppress
    // shared definitions for other detectors and never controls CIL emission.
    public string Fingerprint(ISILControlFlowGraph cfg)
    {
        var graph = cfg.Blocks.Select(b => new GraphEvidence(b.ID, b.Successors.Select(s => s.ID).ToArray(),
            b.Instructions.Select(Snapshot).ToArray())).ToArray();
        return Hash(JsonSerializer.Serialize(graph, InstructionEvidenceJsonContext.Default.GraphEvidenceArray));
    }

    private static string Hex(byte[] bytes) => BitConverter.ToString(bytes).Replace("-", "");
    private static string Hash(string value)
    {
        using var sha = SHA256.Create();
        return Hex(sha.ComputeHash(Encoding.UTF8.GetBytes(value)));
    }

    public bool IsRecognized(Instruction first, string fingerprint)
    {
        if (!_recognized.TryGetValue(first, out var entry)) return false;
        if (entry.Fingerprint == fingerprint) { CacheHits++; return true; }
        _recognitions[entry.Record] = _recognitions[entry.Record] with { State = "cache-invalidated" };
        _recognized.Remove(first);
        CacheInvalidations++;
        return false;
    }

    public bool HasRecognitionCache => _recognized.Count > 0;

    public void RecordRecognition(string rule, IReadOnlyList<Instruction> covered, Instruction result,
        ISILControlFlowGraph cfg)
    {
        if (covered.Count == 0) return;
        var fingerprint = Fingerprint(cfg);
        _recognized[covered[0]] = (_recognitions.Count, fingerprint);
        _recognitions.Add(new(rule, Array.AsReadOnly(covered.Select(Attach).ToArray()), Attach(result), fingerprint, "committed"));
    }

    public void ExportIfRequested(MethodAnalysisContext method)
    {
        var directory = Environment.GetEnvironmentVariable("CPP2IL_EVIDENCE_DIRECTORY");
        if (string.IsNullOrEmpty(directory)) return;
        BeginStage(method.ControlFlowGraph!, "final");
        var active = method.ControlFlowGraph!.Blocks.SelectMany(b => b.Instructions).ToArray();
        var selected = (Environment.GetEnvironmentVariable("CPP2IL_EVIDENCE_METHODS") ?? "")
            .Split(',', StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries);
        var address = "0x" + method.UnderlyingPointer.ToString("X");
        lock (ExportLock)
        {
            Directory.CreateDirectory(directory);
            var summary = new SummaryReport(method.FullName, address, Original.Count, _introduced.Count,
                _retired.Count, _recognitions.Count, CacheHits, CacheInvalidations, active.Count(i => i.OpCode != OpCode.Nop));
            File.AppendAllText(Path.Combine(directory, "summary.jsonl"),
                JsonSerializer.Serialize(summary, InstructionEvidenceJsonContext.Default.SummaryReport) + Environment.NewLine);
            if (selected.Contains("*") || selected.Any(s => string.Equals(s, address, StringComparison.OrdinalIgnoreCase) || s == method.FullName))
            {
                var nameHash = Hash(method.FullName)[..12];
                var report = new ArchiveReport(method.FullName, address, NativeBytesHex, Original, Introduced,
                    Retired, Recognitions, active.Select(Snapshot).ToArray());
                File.WriteAllText(Path.Combine(directory, address + "_" + nameHash + ".json"),
                    JsonSerializer.Serialize(report, InstructionEvidenceJsonContext.Default.ArchiveReport));
            }
        }
    }
}

[JsonSourceGenerationOptions(PropertyNamingPolicy = JsonKnownNamingPolicy.CamelCase)]
[JsonSerializable(typeof(InstructionEvidenceArchive.GraphEvidence[]))]
[JsonSerializable(typeof(InstructionEvidenceArchive.ArchiveReport))]
[JsonSerializable(typeof(InstructionEvidenceArchive.SummaryReport))]
internal partial class InstructionEvidenceJsonContext : JsonSerializerContext;
