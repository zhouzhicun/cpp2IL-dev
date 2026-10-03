using System;
using System.Collections.Generic;
using System.Collections.ObjectModel;
using System.Linq;
using LibCpp2IL.Elf;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

/// <summary>Unwind coverage is evidence, not a list of independently owned managed functions.</summary>
public sealed class ElfUnwindIndex
{
    public sealed record Region(string Name, ulong Address, int Raw, int Size, bool Executable);
    public sealed record CallSite(ulong Start, ulong End, ulong LandingPad, ulong Action)
    {
        public bool IsCleanupOnly => LandingPad != 0 && Action == 0;
    }
    public sealed record ExceptionAction(ulong Address, long TypeFilter, long NextDisplacement, ulong? TypeInfo)
    {
        public bool IsCleanup => TypeFilter == 0;
        public bool IsCatchAll => TypeFilter > 0 && TypeInfo == 0;
    }
    public sealed record ExceptionPersonality(ulong Address, ulong IndirectSlot, string? Issue);
    private static readonly IReadOnlyDictionary<ulong, IReadOnlyList<ExceptionAction>> EmptyActions =
        new ReadOnlyDictionary<ulong, IReadOnlyList<ExceptionAction>>(new Dictionary<ulong, IReadOnlyList<ExceptionAction>>());
    public sealed record Frame(ulong RecordAddress, ulong Start, ulong End, ulong Lsda,
        IReadOnlyList<CallSite> CallSites, string? ExceptionDataIssue)
    {
        // These are C++ ABI actions and RTTI pointers, not C# catch types. Keep failures
        // separate: an unreadable action must not erase already validated call-site edges.
        public IReadOnlyDictionary<ulong, IReadOnlyList<ExceptionAction>> ActionChains { get; init; } = EmptyActions;
        public string? ActionDataIssue { get; init; }
        public ExceptionPersonality? Personality { get; init; }
    }
    private sealed record ExceptionTable(IReadOnlyList<CallSite> Sites,
        IReadOnlyDictionary<ulong, IReadOnlyList<ExceptionAction>> Actions, string? ActionIssue);
    private sealed record Cie(byte PointerEncoding, byte LsdaEncoding, bool Augmented, ExceptionPersonality? Personality);
    public IReadOnlyList<Frame> Frames { get; }
    public IReadOnlyList<string> Issues { get; }
    private readonly ulong[] _maxEnds;
    private ElfUnwindIndex(List<Frame> frames, List<string> issues)
    {
        Frames = frames.OrderBy(f => f.Start).ThenBy(f => f.End).ToArray(); Issues = issues;
        _maxEnds = new ulong[Frames.Count];
        ulong max = 0;
        for (var i = 0; i < Frames.Count; i++) _maxEnds[i] = max = Math.Max(max, Frames[i].End);
    }

    public static ElfUnwindIndex GetOrCreate(ApplicationAnalysisContext app)
    {
        const string key = nameof(ElfUnwindIndex);
        lock (app)
        {
            if (app.GetExtraData<ElfUnwindIndex>(key) is { } cached) return cached;
            var index = app.Binary is ElfFile elf && elf.GetRawBinaryContent()[5] == 1 && elf.PointerSizeBytes == 8
                ? Parse(elf.GetRawBinaryContent(), elf.SectionHeaders
                    .Where(s => s.Type != ElfSectionEntryType.SHT_NOBITS && s.RawAddress <= int.MaxValue && s.Size <= int.MaxValue)
                    .Select(s => new Region(s.Name ?? "", s.VirtualAddress, (int)s.RawAddress, (int)s.Size, ((ulong)s.Flags & 4) != 0)).ToArray())
                : new ElfUnwindIndex([], []);
            app.PutExtraData(key, index);
            return index;
        }
    }

    public IReadOnlyList<Frame> Covering(ulong address)
    {
        var lo = 0; var hi = Frames.Count;
        while (lo < hi) { var mid = lo + (hi - lo) / 2; if (Frames[mid].Start <= address) lo = mid + 1; else hi = mid; }
        var result = new List<Frame>();
        for (var i = lo - 1; i >= 0 && _maxEnds[i] > address; i--)
            if (Frames[i].End > address) result.Add(Frames[i]);
        return result;
    }

    /// <summary>Only an exact, nonoverlapping, metadata-consistent anchor can supply an extent.</summary>
    public Frame? Select(ulong start, ulong nextKnown, out string? issue)
    {
        issue = null;
        var covering = Covering(start);
        if (covering.Count == 0) return null;
        if (covering.Count != 1) { issue = "overlapping FDE coverage"; return null; }
        var frame = covering[0];
        if (frame.Start != start) { issue = $"entry inside FDE [0x{frame.Start:X},0x{frame.End:X})"; return null; }
        var at = LowerBound(start);
        if (at + 1 < Frames.Count && Frames[at + 1].Start < frame.End) { issue = "overlapping FDE coverage"; return null; }
        if (nextKnown > start && nextKnown < frame.End) { issue = $"known entry 0x{nextKnown:X} inside FDE"; return null; }
        return frame;
    }

    private int LowerBound(ulong start)
    {
        var lo = 0; var hi = Frames.Count;
        while (lo < hi) { var mid = lo + (hi - lo) / 2; if (Frames[mid].Start < start) lo = mid + 1; else hi = mid; }
        return lo;
    }

    public static ElfUnwindIndex Parse(ReadOnlySpan<byte> bytes, IReadOnlyList<Region> regions)
    {
        var fileLength = bytes.Length;
        var frames = new List<Frame>(); var issues = new List<string>();
        var section = regions.FirstOrDefault(s => s.Name == ".eh_frame");
        if (section == null) return new(frames, [".eh_frame section unavailable"]);
        if (!Valid(section, bytes.Length)) return new(frames, [".eh_frame outside file"]);
        var cies = new Dictionary<int, Cie>();
        var cursor = section.Raw; var limit = checked(section.Raw + section.Size);
        while (cursor < limit)
        {
            var record = cursor; int end;
            try
            {
                var header = new Reader(bytes, regions, section, cursor, limit);
                var length = header.Unsigned(4);
                if (length == 0) break;
                if (length == uint.MaxValue) length = header.Unsigned(8);
                if (length < 4 || length > (ulong)(limit - header.Position)) throw new FormatException("invalid record length");
                end = header.Position + (int)length;
                cursor = end;
                var r = new Reader(bytes, regions, section, header.Position, end);
                var cieField = r.Position; var back = r.Unsigned(4);
                if (back == 0) cies[record] = ReadCie(ref r);
                else
                {
                    if (back > (ulong)(cieField - section.Raw) || !cies.TryGetValue(cieField - (int)back, out var cie))
                        throw new FormatException("invalid CIE reference");
                    var start = r.Pointer(cie.PointerEncoding);
                    var size = r.Pointer((byte)(cie.PointerEncoding & 15));
                    if (size == 0 || start > ulong.MaxValue - size || (start & 3) != 0 || (size & 3) != 0
                        || !regions.Any(s => s.Executable && Contains(s, start, size) && Valid(s, fileLength)))
                        throw new FormatException("invalid executable FDE range");
                    ulong lsda = 0;
                    IReadOnlyList<CallSite> sites = []; string? lsdaIssue = null;
                    ExceptionTable? table = null;
                    // Optional exception data can fail without erasing already proven coverage. Otherwise a
                    // malformed overlapping FDE would disappear and falsely make another range unambiguous.
                    try
                    {
                        if (cie.Augmented)
                        {
                            var augEnd = r.BoundedEnd(r.Uleb());
                            var aug = new Reader(bytes, regions, section, r.Position, augEnd);
                            if (cie.LsdaEncoding != 0xff) lsda = aug.Pointer(cie.LsdaEncoding, start);
                        }
                        if (lsda != 0)
                        {
                            table = ReadLsda(bytes, regions, lsda, start, start + size);
                            sites = table.Sites;
                        }
                    }
                    catch (Exception e) when (e is FormatException or OverflowException) { lsdaIssue = e.Message; }
                    frames.Add(new(section.Address + (ulong)(record - section.Raw), start, start + size, lsda, sites, lsdaIssue)
                    { ActionChains = table?.Actions ?? EmptyActions, ActionDataIssue = table?.ActionIssue, Personality = cie.Personality });
                }
            }
            catch (Exception e) when (e is FormatException or OverflowException)
            {
                issues.Add($"0x{section.Address + (ulong)(record - section.Raw):X}: {e.Message}");
                if (cursor == record) break; // cannot resynchronize a corrupt length
            }
        }
        return new(frames, issues);
    }

    private static Cie ReadCie(ref Reader r)
    {
        var version = r.Byte();
        if (version is not (1 or 3 or 4)) throw new FormatException("unsupported CIE version");
        var augmentation = "";
        for (var i = 0; ; i++) { var c = r.Byte(); if (c == 0) break; if (i >= 32) throw new FormatException("long augmentation"); augmentation += (char)c; }
        if (version == 4 && (r.Byte() != 8 || r.Byte() != 0)) throw new FormatException("unsupported address/segment size");
        r.Uleb(); r.Sleb(); if (version == 1) r.Byte(); else r.Uleb();
        byte pointer = 0, lsda = 0xff;
        ExceptionPersonality? personality = null;
        if (augmentation.Length == 0) return new(pointer, lsda, false, null);
        if (augmentation[0] != 'z') throw new FormatException("unsupported non-z augmentation");
        var end = r.BoundedEnd(r.Uleb());
        var aug = r; aug.End = end;
        foreach (var c in augmentation.Skip(1))
            switch (c)
            {
                case 'L': lsda = aug.Byte(); break;
                case 'R': pointer = aug.Byte(); break;
                case 'P':
                    var encoding = aug.Byte();
                    var indirect = aug;
                    var encoded = aug.Pointer((byte)(encoding & 0x7f));
                    if ((encoding & 0x80) == 0) personality = new(encoded, 0, null);
                    else
                    {
                        // A dynamic import may remain zero in the relocated image. Retain its GOT
                        // slot so the caller can resolve the symbol. Missing optional identity must
                        // never discard otherwise valid FDE coverage.
                        try { personality = new(indirect.Pointer(encoding), encoded, null); }
                        catch (Exception e) when (e is FormatException or OverflowException)
                        { personality = new(0, encoded, e.Message); }
                    }
                    break;
                case 'S': break;
                default: throw new FormatException("unsupported CIE augmentation " + c);
            }
        if (pointer == 0xff) throw new FormatException("omitted FDE pointer");
        return new(pointer, lsda, true, personality);
    }

    private static ExceptionTable ReadLsda(ReadOnlySpan<byte> bytes, IReadOnlyList<Region> regions, ulong address, ulong start, ulong end)
    {
        var fileLength = bytes.Length;
        var section = regions.FirstOrDefault(s => Contains(s, address, 1) && Valid(s, fileLength))
            ?? throw new FormatException("unmapped LSDA");
        var r = new Reader(bytes, regions, section, section.Raw + checked((int)(address - section.Address)), section.Raw + section.Size);
        var lpEncoding = r.Byte(); var lpBase = lpEncoding == 0xff ? start : r.Pointer(lpEncoding, start);
        var typeEncoding = r.Byte();
        var typeBase = typeEncoding == 0xff ? r.End : r.BoundedEnd(r.Uleb());
        var encoding = r.Byte();
        if (encoding == 0xff || (encoding & 0xf0) != 0) throw new FormatException("unsupported call-site encoding");
        r.End = r.BoundedEnd(r.Uleb());
        var result = new List<CallSite>(); ulong previousEnd = start;
        while (r.Position < r.End)
        {
            var from = checked(lpBase + r.Pointer(encoding)); var length = r.Pointer(encoding);
            var landing = r.Pointer(encoding); var action = r.Uleb(); var to = checked(from + length);
            landing = landing == 0 ? 0 : checked(lpBase + landing);
            if (from < start || from < previousEnd || to > end || (from & 3) != 0 || (to & 3) != 0
                || landing != 0 && ((landing & 3) != 0 || landing < start || landing >= end))
                throw new FormatException("call site or landing pad outside FDE / unaligned / overlapping");
            result.Add(new(from, to, landing, action)); previousEnd = to;
        }
        try
        {
            return new(result.AsReadOnly(), ReadActions(bytes, regions, section, r.End, typeBase,
                typeEncoding, start, result), null);
        }
        catch (Exception e) when (e is FormatException or OverflowException)
        {
            return new(result.AsReadOnly(), EmptyActions, e.Message);
        }
    }

    private static IReadOnlyDictionary<ulong, IReadOnlyList<ExceptionAction>> ReadActions(ReadOnlySpan<byte> bytes,
        IReadOnlyList<Region> regions, Region section, int actionStart, int typeBase, byte typeEncoding,
        ulong function, IReadOnlyList<CallSite> sites)
    {
        var actions = sites.Where(s => s.LandingPad != 0 && s.Action != 0).Select(s => s.Action).Distinct().ToArray();
        if (actions.Length == 0) return EmptyActions;
        if (typeBase < actionStart || actions.Length > 256) throw new FormatException("invalid or excessive LSDA actions");
        var output = new Dictionary<ulong, IReadOnlyList<ExceptionAction>>();
        var lowestTypeEntry = typeBase;
        var actionEnds = new List<int>();
        foreach (var action in actions)
        {
            var at = checked(actionStart + checked((int)(action - 1)));
            var seen = new HashSet<int>(); var chain = new List<ExceptionAction>();
            while (true)
            {
                if (at < actionStart || at >= typeBase || !seen.Add(at) || seen.Count > 64)
                    throw new FormatException("LSDA action chain outside bounds, cyclic or excessive");
                var r = new Reader(bytes, regions, section, at, typeBase);
                var filter = r.Sleb(); var nextField = r.Position; var next = r.Sleb();
                actionEnds.Add(r.Position);
                ulong? typeInfo = null;
                if (filter > 0)
                {
                    // Type entries are reverse-indexed fixed-width encoded pointers.
                    var width = (typeEncoding & 15) switch
                    {
                        0 or 4 or 12 => 8, 2 or 10 => 2, 3 or 11 => 4,
                        _ => throw new FormatException("unsupported LSDA type table encoding")
                    };
                    if (typeEncoding == 0xff) throw new FormatException("LSDA catch action has no type table");
                    var entry = checked(typeBase - checked((int)filter * width));
                    if (entry < actionStart) throw new FormatException("LSDA type index outside table");
                    lowestTypeEntry = Math.Min(lowestTypeEntry, entry);
                    var typeReader = new Reader(bytes, regions, section, entry, checked(entry + width));
                    typeInfo = typeReader.Pointer(typeEncoding, function);
                }
                chain.Add(new(section.Address + checked((ulong)(at - section.Raw)), filter, next, typeInfo));
                if (next == 0) break;
                // libcxxabi: next is relative to the displacement field, not its end.
                at = checked(nextField + checked((int)next));
            }
            output.Add(action, chain.AsReadOnly());
        }
        if (actionEnds.Any(end => end > lowestTypeEntry))
            throw new FormatException("LSDA actions overlap type table entries");
        return new ReadOnlyDictionary<ulong, IReadOnlyList<ExceptionAction>>(output);
    }

    private static bool Contains(Region r, ulong address, ulong size) => address >= r.Address && address - r.Address <= (ulong)r.Size && size <= (ulong)r.Size - (address - r.Address);
    private static bool Valid(Region r, int length) => r.Raw >= 0 && r.Size >= 0 && r.Raw <= length && r.Size <= length - r.Raw;

    private ref struct Reader
    {
        private readonly ReadOnlySpan<byte> bytes;
        private readonly IReadOnlyList<Region> regions;
        private readonly Region section;
        public int Position;
        public int End;
        public Reader(ReadOnlySpan<byte> data, IReadOnlyList<Region> maps, Region mapping, int position, int end)
        { bytes = data; regions = maps; section = mapping; Position = position; End = end; }
        public byte Byte() { if (Position >= End) throw new FormatException("truncated unwind data"); return bytes[Position++]; }
        public int BoundedEnd(ulong size) => size <= (ulong)(End - Position) ? Position + (int)size : throw new FormatException("truncated unwind payload");
        public ulong Unsigned(int size) { ulong v = 0; for (var i = 0; i < size; i++) v |= (ulong)Byte() << (8 * i); return v; }
        public ulong Uleb()
        {
            ulong v = 0;
            for (var shift = 0; shift < 70; shift += 7) { var b = Byte(); if (shift == 63 && b > 1) throw new FormatException("ULEB overflow"); v |= (ulong)(b & 127) << shift; if ((b & 128) == 0) return v; }
            throw new FormatException("ULEB overflow");
        }
        public long Sleb()
        {
            ulong v = 0;
            for (var shift = 0; shift < 70; shift += 7)
            {
                var b = Byte(); if (shift == 63 && b is not (0 or 127)) throw new FormatException("SLEB overflow");
                v |= (ulong)(b & 127) << shift;
                if ((b & 128) == 0) { if (shift < 57 && (b & 64) != 0) v |= ulong.MaxValue << (shift + 7); return unchecked((long)v); }
            }
            throw new FormatException("SLEB overflow");
        }
        public ulong Pointer(byte encoding, ulong function = 0)
        {
            if (encoding == 0xff) return 0;
            var pc = section.Address + (ulong)(Position - section.Raw);
            ulong value; bool signed = false;
            switch (encoding & 15)
            {
                case 0: case 4: value = Unsigned(8); break;
                case 1: value = Uleb(); break;
                case 2: value = Unsigned(2); break;
                case 3: value = Unsigned(4); break;
                case 9: value = unchecked((ulong)Sleb()); signed = true; break;
                case 10: value = unchecked((ulong)(short)Unsigned(2)); signed = true; break;
                case 11: value = unchecked((ulong)(int)Unsigned(4)); signed = true; break;
                case 12: value = Unsigned(8); signed = true; break;
                default: throw new FormatException("unsupported DW_EH_PE format");
            }
            if (value == 0) return 0;
            var basis = (encoding & 0x70) switch
            {
                0 => 0UL, 0x10 => pc, 0x40 when function != 0 => function,
                _ => throw new FormatException("unsupported DW_EH_PE relative base")
            };
            if (signed && (long)value < 0) { var magnitude = unchecked(0UL - value); if (basis < magnitude) throw new FormatException("negative encoded address/range"); value = basis - magnitude; }
            else value = checked(basis + value);
            if ((encoding & 0x80) != 0)
            {
                var fileLength = bytes.Length;
                var region = regions.FirstOrDefault(s => Contains(s, value, 8) && Valid(s, fileLength)) ?? throw new FormatException("unmapped indirect pointer");
                var indirect = new Reader(bytes, regions, region, region.Raw + (int)(value - region.Address), region.Raw + region.Size);
                value = indirect.Unsigned(8);
            }
            return value;
        }
    }
}
