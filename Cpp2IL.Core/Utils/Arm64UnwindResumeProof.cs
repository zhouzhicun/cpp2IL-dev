using System;
using System.Buffers.Binary;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.Elf;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// Recognizes an LLVM/Android AArch64 libunwind implementation contract. This is runtime
/// identity/ABI evidence, not a formal proof of the complete DWARF interpreter or a managed
/// catch/finally proof. In particular, Resume is NOT __cxa_rethrow and must not become CIL throw.
///
/// The unnamed implementation requires complete exact FDEs for the C/C++ routines, complete
/// architecture-defined register save/restore leaf bodies, both phase-2 CFGs, their shared
/// primitives and the initialized cursor's immutable vtable. No function address, game name,
/// metadata type or diagnostic string alone establishes identity. Unsupported code generation
/// is deliberately rejected. Only external relocations vary in this initial verified SDK idiom;
/// all register widths, field offsets, internal branches, stores and other effects are checked.
///
/// Source contracts: LLVM libunwind/src/UnwindLevel1.c (_Unwind_Resume, unwind_phase2 and
/// unwind_phase2_forced), UnwindCursor.hpp, UnwindRegistersSave.S and UnwindRegistersRestore.S.
/// https://llvm.googlesource.com/llvm-project.git/+/507e413a2d85fb25f70caa9ef843f7c7cffb94c6/libunwind/src/UnwindLevel1.c
/// The pattern uses the Android ARM64 Itanium _Unwind_Exception layout (private_1/+16,
/// private_2/+24), separate 0x270-byte cursor and 0x210-byte register context. These are
/// libunwind ABI facts, not configurable Unity Il2CppClass offsets.
/// </summary>
internal static partial class Arm64UnwindResumeProof
{
    internal sealed record Readers(
        Func<ulong, uint[]?> Complete,
        Func<ulong, int, uint[]?> Leaf,
        Func<ulong, string?> FunctionName,
        Func<ulong, string?> CString,
        Func<ulong, ulong?> ReadOnlyPointer,
        Func<ulong, string?> GotImport,
        Func<ulong, bool> HasExactFunction);

    private static readonly ConditionalWeakTable<ApplicationAnalysisContext,
        ConcurrentDictionary<ulong, bool>> Cache = new();

    internal static bool IsResume(ApplicationAnalysisContext app, ulong address)
    {
        if (app.Binary is not ElfFile elf || !elf.IsLittleEndian || elf.PointerSizeBytes != 8
            || app.InstructionSet is not NewArmV8InstructionSet
            || !IsExecutableRange(elf.GetRawBinaryContent(), address, 4)) return false;
        // All source readers, including the boundary index, describe one immutable application snapshot.
        return Cache.GetValue(app, _ => new()).GetOrAdd(address, at =>
        {
            try { return Describe(at, new(Complete, Words,
                p => elf.TryGetExportedFunctionName(p, out var name) ? name : Arm64ImportResolver.GetImportName(app, p),
                CString, Pointer, elf.GetImportNameForGotEntry, HasExact)); }
            catch (Exception) { return false; } // Missing/bad native evidence must never erase an EH diagnostic.
        });

        ElfUnwindIndex.Frame? Boundary(ulong at)
        {
            if (at == 0 || (at & 3) != 0) return null;
            // This evidence must not depend on learned terminal targets: the
            // no-return CFG proof itself needs Resume's independent identity.
            // Select checks exact ownership, overlap and interior metadata starts.
            var next = app.GetAddressOfNextFunctionStart(at);
            var frame = ElfUnwindIndex.GetOrCreate(app).Select(at, next, out var issue);
            if (issue != null || frame == null || frame.Start != at || frame.End <= at || (frame.End & 3) != 0
                || frame.End - at > 1024 * 1024 || frame.ExceptionDataIssue != null || frame.ActionDataIssue != null
                || frame.Lsda != 0 || !IsExecutableRange(elf.GetRawBinaryContent(), at, (uint)(frame.End - at))) return null;
            return frame;
        }
        bool HasExact(ulong at) => Boundary(at) != null;
        uint[]? Complete(ulong at)
        {
            var b = Boundary(at);
            return b is { } found && found.End - found.Start <= 4096
                ? Words(at, (int)(found.End - found.Start) / 4) : null;
        }
        uint[]? Words(ulong at, int count)
        {
            if (count <= 0 || count > 1024 || (at & 3) != 0 || at > ulong.MaxValue - (uint)count * 4
                || !IsExecutableRange(elf.GetRawBinaryContent(), at, (uint)count * 4)
                || !elf.TryMapVirtualAddressToRaw(at, out var raw) || raw < 0 || raw > elf.RawLength - count * 4
                || !elf.TryMapVirtualAddressToRaw(at + (uint)count * 4 - 1, out var last)
                || last != raw + count * 4 - 1) return null;
            var bytes = elf.GetRawBinaryContent();
            var result = new uint[count];
            for (var i = 0; i < count; i++) result[i] = BinaryPrimitives.ReadUInt32LittleEndian(bytes.Slice((int)raw + i * 4, 4));
            return result;
        }
        string? CString(ulong at)
        {
            if (at == 0 || !elf.TryMapVirtualAddressToRaw(at, out var raw) || raw < 0 || raw >= elf.RawLength) return null;
            var available = (int)Math.Min(161, elf.RawLength - raw);
            var text = ReadDiagnosticCString(elf.GetRawBinaryContent().Slice((int)raw, available));
            if (text == null || at > ulong.MaxValue - (uint)text.Length) return null;
            // Include the NUL: neither a segment boundary, a hole nor writable data may
            // contribute to the literal identity, even when the first byte is read-only.
            for (var n = 0; n <= text.Length; n++)
                if (!elf.IsReadOnlyVirtualAddress(at + (uint)n)
                    || !elf.TryMapVirtualAddressToRaw(at + (uint)n, out var mapped) || mapped != raw + n) return null;
            return text;
        }
        ulong? Pointer(ulong at)
        {
            if ((at & 7) != 0 || !elf.IsRelocationReadOnlyRange(at, 8)
                || !elf.TryMapVirtualAddressToRaw(at, out var raw) || raw < 0 || raw > elf.RawLength - 8) return null;
            return BinaryPrimitives.ReadUInt64LittleEndian(elf.GetRawBinaryContent().Slice((int)raw, 8));
        }
    }

    internal static bool Describe(ulong entry, Readers read)
    {
        if (entry == 0 || (entry & 3) != 0) return false;
        var seen = new HashSet<ulong>();
        for (var depth = 0; depth < 5 && seen.Add(entry); depth++)
        {
            if (read.FunctionName(entry) == "_Unwind_Resume") return true;
            var body = read.Complete(entry);
            if (body is { Length: 1 } && Arm64ManagedThunkResolver.TryBranchTarget(entry, body[0], out var target))
            { entry = target; continue; }
            if (!Match(entry, body, Resume, out var resume)) return DescribeNdk29(entry, body, read);
            if (!Match(resume.Calls[1], read.Complete(resume.Calls[1]), Phase2, out var normal)
                || !Match(resume.Calls[2], read.Complete(resume.Calls[2]), Forced, out var forced)
                || !Leaf(resume.Calls[0], Capture, read)) return false;
            // The original exception is X19 -> X2 on both branches. Its private_1 is the
            // forced stop function; private_2 is the stop argument. Both use the SAME cursor.
            if (normal.Calls[0] != forced.Calls[0] || normal.Calls[1] != normal.Calls[2]
                || normal.Calls[1] != forced.Calls[1] || normal.Calls[4] != forced.Calls[2]
                || normal.Calls[8] != forced.Calls[3]) return false;
            if (!Diagnostic(resume, 3, "_Unwind_Resume", "_Unwind_Resume() can't return", read)
                || !Diagnostic(normal, 5, "unwind_phase2",
                    "during phase1 personality function said it would stop here, but now in phase2 it did not stop here", read)) return false;
            // No arbitrary virtual call is assumed to unwind. Verify the cursor constructor,
            // exact dispatch wrappers, its read-only vtable and the concrete slot bodies.
            if (!Match(normal.Calls[0], read.Complete(normal.Calls[0]), Initialize, out var init)
                || read.FunctionName(init.Calls[0]) != "memcpy"
                || !Match(normal.Calls[3], read.Complete(normal.Calls[3]), GetRegister, out _)
                || !Match(normal.Calls[1], read.Complete(normal.Calls[1]), Step, out _)
                || !Match(normal.Calls[4], read.Complete(normal.Calls[4]), GetInfo, out _)
                || !Match(normal.Calls[8], read.Complete(normal.Calls[8]), ResumeCursor, out _)) return false;
            var table = init.Addresses[0];
            if (table == 0 || init.Addresses[1] == 0 || table > ulong.MaxValue - 0x68) return false;
            bool Slot(uint offset, Pattern pattern, out Matched matched)
            {
                matched = default;
                return read.ReadOnlyPointer(table + offset) is { } at && at != 0
                    && Match(at, read.Complete(at), pattern, out matched);
            }
            if (!Slot(0x10, ValidRegister, out _) || !Slot(0x18, RegisterValue, out var reg)
                || !Slot(0x40, StepCursor, out var step) || !Slot(0x48, InfoCursor, out _)
                || !Slot(0x50, JumpCursor, out var jump)
                || !Diagnostic(reg, 0, "getRegister", "unsupported arm64 register", read)
                || !Leaf(jump.Calls[0], Restore, read)
                || read.ReadOnlyPointer(table + 0x68) != init.Calls[1]
                || read.FunctionName(step.Calls[0]) != "memset") return false;
            // Entry roles need independent identities, not just three distinct FDEs: swapping
            // signal-step(cursor, context) with DWARF-step(addressSpace, IP, FDE, regs, flag)
            // is ABI-incompatible. Each FULL body is compared to its named NDK object section.
            // Callees inside these three source-backed SDK bodies remain the explicit runtime
            // implementation trust boundary; this does not recursively prove all DWARF code.
            return read.HasExactFunction(init.Calls[1]) && read.HasExactFunction(step.Calls[1])
                && read.HasExactFunction(step.Calls[2])
                && init.Calls[1] != step.Calls[1] && init.Calls[1] != step.Calls[2]
                && step.Calls[1] != step.Calls[2]
                && Match(init.Calls[1], read.Complete(init.Calls[1]), SetInfo, out _)
                && Match(step.Calls[1], read.Complete(step.Calls[1]), SignalStep, out _)
                && Match(step.Calls[2], read.Complete(step.Calls[2]), DwarfStep, out _);
        }
        return false;
    }

    // ElfFile does not expose its program-header table. Keep this small reader local to
    // the proof instead of treating readable data or a section named .text as executable.
    // Require one unambiguous PF_X/PT_LOAD mapping for the ENTIRE file-backed byte range.
    internal static bool IsExecutableRange(ReadOnlySpan<byte> elf, ulong address, uint width)
    {
        if (width == 0 || address > ulong.MaxValue - width || elf.Length < 64
            || BinaryPrimitives.ReadUInt32LittleEndian(elf) != 0x464C457F
            || elf[4] != 2 || elf[5] != 1 || elf[6] != 1
            || BinaryPrimitives.ReadUInt16LittleEndian(elf.Slice(18)) != 183) return false;
        var ph = BinaryPrimitives.ReadUInt64LittleEndian(elf.Slice(32));
        var stride = BinaryPrimitives.ReadUInt16LittleEndian(elf.Slice(54));
        var count = BinaryPrimitives.ReadUInt16LittleEndian(elf.Slice(56));
        if (stride != 56 || count == 0 || count == ushort.MaxValue || ph > (ulong)elf.Length
            || (ulong)count * stride > (ulong)elf.Length - ph) return false;
        var found = false; var end = address + width;
        for (var n = 0; n < count; n++)
        {
            var h = elf.Slice((int)ph + n * stride, stride);
            if (BinaryPrimitives.ReadUInt32LittleEndian(h) != 1) continue; // PT_LOAD
            var flags = BinaryPrimitives.ReadUInt32LittleEndian(h.Slice(4));
            var raw = BinaryPrimitives.ReadUInt64LittleEndian(h.Slice(8));
            var start = BinaryPrimitives.ReadUInt64LittleEndian(h.Slice(16));
            var bytes = BinaryPrimitives.ReadUInt64LittleEndian(h.Slice(32));
            var memory = BinaryPrimitives.ReadUInt64LittleEndian(h.Slice(40));
            if (start > ulong.MaxValue - memory || bytes > memory || raw > (ulong)elf.Length
                || bytes > (ulong)elf.Length - raw) return false;
            if (address >= start + memory || end <= start) continue;
            if (found || (flags & 1) == 0 || address < start || end > start + bytes) return false;
            found = true;
        }
        return found;
    }

    // A diagnostic format may contain normal line breaks/tabs; the exception-type-name
    // reader intentionally rejects these and is not suitable here. Exact string comparison
    // remains mandatory at each consumer; this reader never identifies a helper by itself.
    internal static string? ReadDiagnosticCString(ReadOnlySpan<byte> bytes, int maxLength = 160)
    {
        if (maxLength <= 0) return null;
        for (var n = 0; n < bytes.Length && n <= maxLength; n++)
        {
            var c = bytes[n];
            if (c == 0) return n == 0 ? null : System.Text.Encoding.ASCII.GetString(bytes[..n]);
            if (n == maxLength || c >= 127 || c < 32 && c != 9 && c != 10 && c != 13) return null;
        }
        return null; // A readable prefix without its bounded terminating NUL is not a string fact.
    }

    private static bool Leaf(ulong at, Pattern pattern, Readers read)
    {
        // These assembly routines do not necessarily have FDEs. Their entire reachable
        // control flow is the verified straight-line architecture sequence ending in RET;
        // not one instruction after that RET contributes evidence.
        return at != 0 && Match(at, read.Leaf(at, pattern.Words.Length), pattern, out _);
    }

    private static bool Diagnostic(Matched code, int firstCall, string name, string message, Readers read) =>
        read.GotImport(code.Addresses[0]) == "__sF"
        && read.CString(code.Addresses[1]) == "libunwind: %s - %s\n"
        && read.CString(code.Addresses[2]) == name && read.CString(code.Addresses[3]) == message
        && read.FunctionName(code.Calls[firstCall]) == "fprintf"
        && read.FunctionName(code.Calls[firstCall + 1]) == "fflush"
        && read.FunctionName(code.Calls[firstCall + 2]) == "abort";

    private sealed record Pattern(uint[] Words, int[] Calls, (int Page, int Low, bool Load)[] Addresses,
        (int Instruction, uint Mask)[]? SdkRelocations = null);
    private readonly record struct Matched(ulong[] Calls, ulong[] Addresses);

    private static bool Match(ulong at, uint[]? body, Pattern shape, out Matched match)
    {
        match = default;
        if (at == 0 || (at & 3) != 0 || body == null || body.Length != shape.Words.Length
            || at > ulong.MaxValue - (uint)body.Length * 4) return false;
        var masks = new uint[body.Length]; Array.Fill(masks, uint.MaxValue);
        foreach (var i in shape.Calls) masks[i] = 0xFC000000;
        foreach (var (page, low, _) in shape.Addresses)
        { masks[page] = 0x9F00001F; masks[low] = 0xFFC003FF; }
        if (shape.SdkRelocations is { } relocations)
            foreach (var (instruction, mask) in relocations) masks[instruction] = mask;
        // LLD can replace an adjacent ADRP+ADD address calculation with NOP+ADR.
        // Decode the same address; retain both exact instruction positions and Rd.
        // This never applies to a load, an internal branch, or an arbitrary NOP.
        var relaxed = new Dictionary<int, ulong>();
        foreach (var (page, low, load) in shape.Addresses)
        {
            if (load || low != page + 1 || body[page] != 0xD503201F) continue;
            var rd = shape.Words[page] & 31;
            if ((shape.Words[low] & 0xFFC003FF) != (0x91000000 | rd << 5 | rd)
                || (body[low] & 0x9F00001F) != (0x10000000 | rd)
                || !DecodeAdr(at + (uint)low * 4, body[low], out var target)) return false;
            relaxed.Add(page, target);
        }
        for (var i = 0; i < body.Length; i++)
        {
            if (relaxed.ContainsKey(i) || relaxed.ContainsKey(i - 1)) continue;
            if ((body[i] & masks[i]) != shape.Words[i]) return false;
        }
        var calls = new ulong[shape.Calls.Length];
        for (var i = 0; i < calls.Length; i++)
        {
            var n = shape.Calls[i];
            // Preserve B versus BL while decoding the signed PC-relative displacement.
            if (!Arm64ManagedThunkResolver.TryBranchTarget(at + (uint)n * 4,
                    (body[n] & 0x03FFFFFF) | 0x14000000, out calls[i]) || calls[i] == 0) return false;
        }
        var addresses = new ulong[shape.Addresses.Length];
        for (var i = 0; i < addresses.Length; i++)
        {
            var (page, low, load) = shape.Addresses[i]; var word = body[page];
            if (relaxed.TryGetValue(page, out var target)) { addresses[i] = target; continue; }
            var immediate = ((word >> 29) & 3) | (((word >> 5) & 0x7FFFF) << 2);
            var displacement = ((long)(unchecked((int)(immediate << 11)) >> 11)) << 12;
            if (!Add((at + (uint)page * 4) & ~0xFFFUL, displacement, out var basis)
                || !Add(basis, ((body[low] >> 10) & 0xFFF) * (load ? 8L : 1L), out addresses[i])) return false;
        }
        match = new(calls, addresses);
        return true;
    }

    private static bool Add(ulong basis, long delta, out ulong result)
    {
        result = 0;
        if (delta < 0) { if (basis < (ulong)-delta) return false; result = basis - (ulong)-delta; }
        else { if (basis > ulong.MaxValue - (ulong)delta) return false; result = basis + (ulong)delta; }
        return true;
    }

    // Fully accounted SDK code-generation profiles. Each comment describes the proof role;
    // zeroed immediate bits below are ONLY external relocations decoded and checked above.
    // Internal branches are exact relative offsets, so changing a branch/condition never matches.
    // Original X0 saved; context capture; private_1 != 0 selects forced phase2; all returning paths abort.
    private static readonly Pattern Resume = new(
    [
        0xD503233F, 0xA9BE7BFD, 0xA9014FFC, 0x910003FD, 0xD11203FF, 0xAA0003F3,
        0x9109C3E0, 0x94000000, 0xF9400A63, 0xB50000C3, 0x9109C3E0, 0x910003E1,
        0xAA1303E2, 0x94000000, 0x14000006, 0xF9400E64, 0x9109C3E0, 0x910003E1,
        0xAA1303E2, 0x94000000, 0x90000008, 0xF9400108, 0x90000001, 0x90000002,
        0x90000003, 0x9104C113, 0x91000021, 0x91000042, 0x91000063, 0xAA1303E0,
        0x94000000, 0xAA1303E0, 0x94000000, 0x94000000,
    ], [7, 13, 19, 30, 32, 33], [(20, 21, true), (22, 26, false), (23, 27, false), (24, 28, false)]);

    // Initialize cursor; step loop; SP/private_2 chooses action 2 or 6; personality receives original exception; 8 continues, 7 resumes.
    private static readonly Pattern Phase2 = new(
    [
        0xD503233F, 0xD10203FF, 0xA9057BFD, 0xA90657F6, 0xA9074FF4, 0x910143FD,
        0xAA0103F3, 0xAA0003E1, 0xAA1303E0, 0xAA0203F4, 0x94000000, 0xAA1303E0,
        0x94000000, 0x340005E0, 0x52800055, 0x528000D6, 0x14000004, 0xAA1303E0,
        0x94000000, 0x34000520, 0x37F805C0, 0xD10023A2, 0x12800021, 0xAA1303E0,
        0x94000000, 0x910003E1, 0xAA1303E0, 0x94000000, 0x350004C0, 0xF9400FE8,
        0xB4FFFE68, 0xF85F83A9, 0xF9400E8A, 0xF9400282, 0x52800020, 0xAA1403E3,
        0xEB0A013F, 0x1A9502C1, 0xAA1303E4, 0xD63F0100, 0x7100201F, 0x540002A1,
        0xF85F83A8, 0xF9400E89, 0xEB09011F, 0x54FFFC81, 0x90000008, 0xF9400108,
        0x90000001, 0x90000002, 0x90000003, 0x9104C113, 0x91000021, 0x91000042,
        0x91000063, 0xAA1303E0, 0x94000000, 0xAA1303E0, 0x94000000, 0x94000000,
        0x528000A0, 0x14000006, 0x71001C1F, 0x54000061, 0xAA1303E0, 0x94000000,
        0x52800040, 0xA9474FF4, 0xA94657F6, 0xA9457BFD, 0x910203FF, 0xD50323BF,
        0xD65F03C0,
    ], [10, 12, 18, 24, 27, 56, 58, 59, 65], [(46, 47, true), (48, 52, false), (49, 53, false), (50, 54, false)]);

    // Stop callback receives original exception and private_2: action 10 per frame, action 26 at end; personality shares cursor/exception.
    private static readonly Pattern Forced = new(
    [
        0xD503233F, 0xD10203FF, 0xA9057BFD, 0xA90657F6, 0xA9074FF4, 0x910143FD,
        0xAA0103F5, 0xAA0003E1, 0xAA1503E0, 0xAA0403F4, 0xAA0303F3, 0xAA0203F6,
        0x94000000, 0xAA1503E0, 0x94000000, 0x7100001F, 0x5400038D, 0x910023E1,
        0xAA1503E0, 0x94000000, 0x350003E0, 0xF94002C2, 0x52800020, 0x52800141,
        0xAA1603E3, 0xAA1503E4, 0xAA1403E5, 0xD63F0260, 0x350002E0, 0xF94013E8,
        0xB4FFFDE8, 0xF94002C2, 0x52800020, 0x52800141, 0xAA1603E3, 0xAA1503E4,
        0xD63F0100, 0x7100201F, 0x54FFFCE0, 0x71001C1F, 0x54000161, 0xAA1503E0,
        0x94000000, 0x17FFFFE2, 0xF94002C2, 0x52800020, 0x52800341, 0xAA1603E3,
        0xAA1503E4, 0xAA1403E5, 0xD63F0260, 0xA9474FF4, 0xA94657F6, 0xA9457BFD,
        0x910203FF, 0xD50323BF, 0xD65F03C0,
    ], [12, 14, 19, 42], []);

    // Cursor vptr/address-space stored; memcpy 0x110 integer bytes then full SIMD context copied; procinfo cleared; setInfoBasedOnIP called.
    private static readonly Pattern Initialize = new(
    [
        0xD503233F, 0xA9BE7BFD, 0xA9014FF4, 0x910003FD, 0x90000008, 0x90000009,
        0x91000108, 0x91000129, 0xAA0003F4, 0xA8812408, 0x52802202, 0xAA0103F3,
        0x94000000, 0xAD498261, 0xAD488E62, 0x91088288, 0x6F00E404, 0xAD0A0281,
        0xAD090E82, 0xAD4B8261, 0xAD4A8E62, 0xAA1403E0, 0x2A1F03E1, 0xAD0C0281,
        0xAD0B0E82, 0xAD4D8261, 0xAD4C8E62, 0xAD0E0281, 0xAD0D0E82, 0xAD4F8660,
        0xAD4E8A63, 0xAD111284, 0xAD100680, 0xAD0F0A83, 0x3C83B104, 0xAD121284,
        0x94000000, 0xA9414FF4, 0x2A1F03E0, 0xA8C27BFD, 0xD50323BF, 0xD65F03C0,
    ], [12, 36], [(4, 6, false), (5, 7, false)]);

    // Validate register with cursor vtable+0x10, fetch via +0x18, store exactly 8 bytes to output or return UNW_EBADREG.
    private static readonly Pattern GetRegister = new(
    [
        0xD503233F, 0xA9BD7BFD, 0xF9000BF5, 0xA9024FF4, 0x910003FD, 0xF9400008,
        0xAA0203F3, 0xAA0003F4, 0x2A0103F5, 0xF9400908, 0xD63F0100, 0x36000140,
        0xF9400288, 0xAA1403E0, 0x2A1503E1, 0xF9400D08, 0xD63F0100, 0xAA0003E8,
        0x2A1F03E0, 0xF9000268, 0x14000002, 0x128331A0, 0xA9424FF4, 0xF9400BF5,
        0xA8C37BFD, 0xD50323BF, 0xD65F03C0,
    ], [], []);

    // Tail dispatch to initialized cursor vtable+0x40 with unchanged X0.
    private static readonly Pattern Step = new(
    [
        0xD503245F, 0xF9400008, 0xF9402110, 0xD61F0200,
    ], [], []);

    // Dispatch cursor vtable+0x48 then check returned end_ip; return UNW_ENOINFO when zero.
    private static readonly Pattern GetInfo = new(
    [
        0xD503233F, 0xA9BE7BFD, 0xF9000BF3, 0x910003FD, 0xF9400008, 0xAA0103F3,
        0xF9402508, 0xD63F0100, 0xF9400668, 0xF9400BF3, 0xF100011F, 0x12833288,
        0x1A9F0100, 0xA8C27BFD, 0xD50323BF, 0xD65F03C0,
    ], [], []);

    // Dispatch cursor vtable+0x50; return UNW_EUNSPEC only if register restoration unexpectedly returns.
    private static readonly Pattern ResumeCursor = new(
    [
        0xD503233F, 0xA9BF7BFD, 0x910003FD, 0xF9400008, 0xF9402908, 0xD63F0100,
        0x12833160, 0xA8C17BFD, 0xD50323BF, 0xD65F03C0,
    ], [], []);

    // ARM64 register-domain validation includes SP(-2), IP(-1), RA(-3), X/D and RA-sign state.
    private static readonly Pattern ValidRegister = new(
    [
        0xD503245F, 0x31000C3F, 0x54000069, 0x52800020, 0xD65F03C0, 0x71017C3F,
        0x54000069, 0x2A1F03E0, 0xD65F03C0, 0x7100883F, 0x54000061, 0x52800020,
        0xD65F03C0, 0x121B6828, 0x7100811F, 0x1A9F07E0, 0xD65F03C0,
    ], [], []);

    // SP reads cursor+0x108, IP +0x110, ordinary Xn from +0x10+n*8; unsupported register terminates.
    private static readonly Pattern RegisterValue = new(
    [
        0xD503233F, 0xA9BE7BFD, 0xF9000BF3, 0x910003FD, 0x3100083F, 0x540000E0,
        0x7100883F, 0x540000E0, 0x3100043F, 0x540000E1, 0x91044008, 0x14000009,
        0x91042008, 0x14000007, 0x91046008, 0x14000005, 0x71007C3F, 0x54000108,
        0x8B214C08, 0x91004108, 0xF9400100, 0xF9400BF3, 0xA8C27BFD, 0xD50323BF,
        0xD65F03C0, 0x90000008, 0xF9400108, 0x90000001, 0x90000002, 0x90000003,
        0x9104C113, 0x91000021, 0x91000042, 0x91000063, 0xAA1303E0, 0x94000000,
        0xAA1303E0, 0x94000000, 0x94000000,
    ], [35, 37, 38], [(25, 26, true), (27, 31, false), (28, 32, false), (29, 33, false)]);

    // Complete step CFG: missing-info, signal-frame and DWARF paths; common setInfoBasedOnIP virtual slot+0x68.
    private static readonly Pattern StepCursor = new(
    [
        0xD503233F, 0xA9BD7BFD, 0xF9000BFC, 0xA9024FF4, 0x910003FD, 0xD10843FF,
        0x3949A008, 0x34000128, 0x2A1F03F4, 0x2A1403E0, 0x910843FF, 0xA9424FF4,
        0xF9400BFC, 0xA8C37BFD, 0xD50323BF, 0xD65F03C0, 0x3949A808, 0xAA0003F3,
        0x34000188, 0x910003E0, 0x52804202, 0x2A1F03E1, 0x94000000, 0x910003E1,
        0xAA1303E0, 0x94000000, 0x2A0003F4, 0x7100041F, 0x54FFFDA1, 0x1400000F,
        0xA9405268, 0x12800001, 0xAA1303E0, 0xF9400D08, 0xD63F0100, 0xF9412E62,
        0xAA0003E1, 0x91004263, 0x9109A664, 0xAA1403E0, 0x94000000, 0x2A0003F4,
        0x7100041F, 0x54FFFBC1, 0xF9400268, 0x52800021, 0xAA1303E0, 0xF9403508,
        0xD63F0100, 0x3949A268, 0x35FFFAC8, 0x17FFFFD6,
    ], [22, 25, 40], []);

    // Copy complete 72-byte procinfo from cursor+0x220, or zero all 72 bytes for missing info.
    private static readonly Pattern InfoCursor = new(
    [
        0xD503245F, 0x3949A008, 0x340000C8, 0x6F00E400, 0xF900203F, 0xAD010020,
        0xAD000020, 0xD65F03C0, 0x3DC08800, 0x3D800020, 0xF9413008, 0xAD520001,
        0x3DC08C02, 0xF9002028, 0xAD010021, 0x3D800422, 0xD65F03C0,
    ], [], []);

    // Pass cursor register context at +0x10 directly to the architecture restore leaf.
    private static readonly Pattern JumpCursor = new(
    [
        0xD503245F, 0x91004000, 0x14000000,
    ], [2], []);

    // All X0..X30, SP, PC and D0..D31 saved at architecture ABI offsets; no extra store/call/branch; return zero.
    private static readonly Pattern Capture = new(
    [
        0xD503245F, 0xA9000400, 0xA9010C02, 0xA9021404, 0xA9031C06, 0xA9042408,
        0xA9052C0A, 0xA906340C, 0xA9073C0E, 0xA9084410, 0xA9094C12, 0xA90A5414,
        0xA90B5C16, 0xA90C6418, 0xA90D6C1A, 0xA90E741C, 0xF900781E, 0x910003E1,
        0xF9007C01, 0xF900801E, 0x6D110400, 0x6D120C02, 0x6D131404, 0x6D141C06,
        0x6D152408, 0x6D162C0A, 0x6D17340C, 0x6D183C0E, 0x6D194410, 0x6D1A4C12,
        0x6D1B5414, 0x6D1C5C16, 0x6D1D6418, 0x6D1E6C1A, 0x6D1F741C, 0xFD01001E,
        0xFD01041F, 0xD2800000, 0xD65F03C0,
    ], [], []);

    // Restore X/D registers, saved SP and PC; return to that PC. X16 is the temporary restored-SP carrier.
    private static readonly Pattern Restore = new(
    [
        0xD503245F, 0xA9410C02, 0xA9421404, 0xA9431C06, 0xA9442408, 0xA9452C0A,
        0xA946340C, 0xA9473C0E, 0xA9494C12, 0xA94A5414, 0xA94B5C16, 0xA94C6418,
        0xA94D6C1A, 0xA94E741C, 0xF940801E, 0x6D510400, 0x6D520C02, 0x6D531404,
        0x6D541C06, 0x6D552408, 0x6D562C0A, 0x6D57340C, 0x6D583C0E, 0x6D594410,
        0x6D5A4C12, 0x6D5B5414, 0x6D5C5C16, 0x6D5D6418, 0x6D5E6C1A, 0x6D5F741C,
        0xFD41001E, 0xFD41041F, 0xF9407C10, 0xA9400400, 0x9100021F, 0xD65F03C0,
    ], [], []);


    // The following independent role profiles come from the named libunwind.cpp.o sections in
    // Android NDK r23 clang/12.0.8 aarch64/libunwind.a, not from game address selection.
    // Complete linked FDE sizes and ALL non-relocation bits also match the observed runtime.
    // _ZN9libunwind12UnwindCursorINS_17LocalAddressSpaceENS_15Registers_arm64EE24setInfoBasedOnIPRegisterEb (496 bytes).
    private static readonly Pattern SetInfo = new(
    [
        0xD503233F, 0xA9BD7BFD, 0xA90157FC, 0xA9024FF4, 0x910003FD, 0xD11AC3FF,
        0xF9400008, 0x3909A81F, 0x2A0103F4, 0x12800001, 0xF9400D08, 0xAA0003F3,
        0xD63F0100, 0xB4000CE0, 0xF9400668, 0x92400289, 0xCB090014, 0x90000000,
        0x9101A3EA, 0x91000000, 0x910263E1, 0xA909ABE8, 0xF90057F4, 0x94000000,
        0x34000120, 0xF9403FE8, 0xB40000E8, 0x9101A3E2, 0xAA1303E0, 0xAA1403E1,
        0x2A1F03E3, 0x94000000, 0x37000AC0, 0x90000000, 0x91000000, 0x94000000,
        0x90000008, 0x90000009, 0xF9400108, 0xF9400129, 0x14000002, 0x91008108,
        0xEB09011F, 0x54000602, 0xF940050A, 0xEB14015F, 0x54FFFF68, 0xF940090A,
        0xEB14015F, 0x54FFFF09, 0xF9400D15, 0x90000000, 0x91000000, 0x94000000,
        0xB4000515, 0xF9400660, 0x9100E3E2, 0x910003E3, 0xAA1503E1, 0x94000000,
        0xB5000440, 0x910263E0, 0x5280C302, 0x2A1F03E1, 0x94000000, 0xF9400660,
        0x9100E3E1, 0x910003E2, 0x910263E5, 0x52800084, 0xAA1403E3, 0x94000000,
        0x360002C0, 0x3CC503E0, 0x91088269, 0x3D808A60, 0xF94033E8, 0xF9011A68,
        0xF94013E8, 0xF9000D28, 0xB940ABE8, 0xF9012268, 0x52A06008, 0xF900153F,
        0xB9025268, 0xF9401FE8, 0xF9001D28, 0xF94023E8, 0xB9003528, 0xF901327F,
        0x1400001C, 0x90000000, 0x91000000, 0x94000000, 0xF9400268, 0x12800001,
        0xAA1303E0, 0xF9400D08, 0xD63F0100, 0xB9400008, 0x52822D09, 0x72BA5009,
        0x6B09011F, 0x540001A1, 0xB9400408, 0x52800029, 0x72BA8009, 0x6B09011F,
        0x54000101, 0x6F00E400, 0x52800028, 0xF901327F, 0xAD120260, 0xAD110260,
        0x3909AA68, 0x14000003, 0x52800028, 0x3909A268, 0x911AC3FF, 0xA9424FF4,
        0xA94157FC, 0xA8C37BFD, 0xD50323BF, 0xD65F03C0,
    ], [], [], [(17, 0x9F00001FU), (19, 0xFFC003FFU), (23, 0xFC000000U), (31, 0xFC000000U), (33, 0x9F00001FU), (34, 0xFFC003FFU), (35, 0xFC000000U), (36, 0x9F00001FU), (37, 0x9F00001FU), (38, 0xFFC003FFU), (39, 0xFFC003FFU), (51, 0x9F00001FU), (52, 0xFFC003FFU), (53, 0xFC000000U), (59, 0xFC000000U), (64, 0xFC000000U), (71, 0xFC000000U), (91, 0x9F00001FU), (92, 0xFFC003FFU), (93, 0xFC000000U)]);

    // _ZN9libunwind12UnwindCursorINS_17LocalAddressSpaceENS_15Registers_arm64EE20stepThroughSigReturnERS2_ (292 bytes).
    private static readonly Pattern SignalStep = new(
    [
        0xD503245F, 0xF9408409, 0xAA0003E8, 0xF9409D2A, 0xF900080A, 0xF940A12A,
        0xF9000C0A, 0xF940A52A, 0xF900100A, 0xF940A92A, 0xF900140A, 0xF940AD2A,
        0xF900180A, 0xF940B12A, 0xF9001C0A, 0xF940B52A, 0xF900200A, 0xF940B92A,
        0xF900240A, 0xF940BD2A, 0xF900280A, 0xF940C12A, 0xF9002C0A, 0xF940C52A,
        0xF900300A, 0xF940C92A, 0xF900340A, 0xF940CD2A, 0xF900380A, 0xF940D12A,
        0xF9003C0A, 0xF940D52A, 0xF900400A, 0xF940D92A, 0xF900440A, 0xF940DD2A,
        0xF900480A, 0xF940E12A, 0xF9004C0A, 0xF940E52A, 0xF900500A, 0xF940E92A,
        0xF900540A, 0xF940ED2A, 0xF900580A, 0xF940F12A, 0xF9005C0A, 0xF940F52A,
        0xF900600A, 0xF940F92A, 0xF900640A, 0xF940FD2A, 0xF900680A, 0xF941012A,
        0xF9006C0A, 0xF941052A, 0xF900700A, 0xF941092A, 0xF900740A, 0xF9410D2A,
        0xF900780A, 0xF941112A, 0xF9007C0A, 0xF941152A, 0xF900800A, 0xF941192A,
        0xF900840A, 0xF9411D29, 0x5280002A, 0xF9008809, 0x52800020, 0x3909A50A,
        0xD65F03C0,
    ], [], [], []);

    // _ZN9libunwind17DwarfInstructionsINS_17LocalAddressSpaceENS_15Registers_arm64EE13stepWithDwarfERS1_mmRS2_Rb (716 bytes).
    private static readonly Pattern DwarfStep = new(
    [
        0xD503233F, 0xA9BA7BFD, 0xA9016FFC, 0xA90267FA, 0xA9035FF8, 0xA90457F6,
        0xA9054FF4, 0x910003FD, 0xD12243FF, 0xAA0203E8, 0xAA0303F3, 0xAA0103F6,
        0xD100C3A2, 0xD101A3A3, 0xAA0803E1, 0xAA0403F4, 0xAA0003F5, 0x94000000,
        0xB50003A0, 0x910843E0, 0x5280C302, 0x2A1F03E1, 0x910843F8, 0x94000000,
        0xD100C3A1, 0xD101A3A2, 0x910843E5, 0x52800084, 0xAA1503E0, 0xAA1603E3,
        0x94000000, 0x36000200, 0x910843E1, 0xAA1503E0, 0xAA1303E2, 0x94000000,
        0xAA0003F6, 0x910003E0, 0x52804202, 0xAA1303E1, 0x910003F9, 0x94000000,
        0xAA1F03FA, 0xAA1F03F7, 0x9104227B, 0x91006318, 0x14000011, 0x12833220,
        0x912243FF, 0xA9454FF4, 0xA94457F6, 0xA9435FF8, 0xA94267FA, 0xA9416FFC,
        0xA8C67BFD, 0xD50323BF, 0xD65F03C0, 0x8B080E69, 0xF9400137, 0x9100075A,
        0xF101835F, 0x91004318, 0x540007A0, 0xB9400309, 0x34000169, 0x121B6748,
        0x7101011F, 0x54000221, 0x7100153F, 0x54000440, 0x7100093F, 0x540009A1,
        0xF9400708, 0x8B160100, 0x14000022, 0x385CA3A8, 0xEB08035F, 0x54FFFDC1,
        0x7100891F, 0xAA1B03E9, 0x54FFFD40, 0x71007D1F, 0x54FFFCE9, 0x1400004B,
        0x385CA3A9, 0xEB09035F, 0x54000101, 0xAA1503E0, 0xAA1303E1, 0xAA1603E2,
        0xAA1803E3, 0x94000000, 0xAA0003F7, 0x17FFFFDE, 0xF1008B5F, 0x54000221,
        0xAA1503E0, 0xAA1303E1, 0xAA1603E2, 0xAA1803E3, 0x94000000, 0xF90087E0,
        0x17FFFFD5, 0xF9400700, 0xAA1503E1, 0xAA1303E2, 0xAA1603E3, 0x94000000,
        0xFD400000, 0x8B1A0F28, 0xFC110100, 0x17FFFFCC, 0x7100811F, 0x54000420,
        0xAA1503E0, 0xAA1303E1, 0xAA1603E2, 0xAA1803E3, 0x94000000, 0xF1007F5F,
        0x540005A8, 0xF83A7B20, 0x17FFFFC1, 0x385C83A8, 0xF9007FF6, 0x39000288,
        0xB40001B7, 0xF9422BE8, 0xB4000168, 0x385CB3A8, 0x340000A8, 0xAA1703F1,
        0xAA1603F0, 0xD50321DF, 0x14000004, 0xAA1703F1, 0xAA1603F0, 0xD503219F,
        0xAA1103F7, 0x910003E1, 0x52804202, 0xAA1303E0, 0xF90083F7, 0x94000000,
        0x52800020, 0x17FFFF9F, 0x128331A0, 0x17FFFF9D, 0x90000008, 0xF9400108,
        0x90000001, 0x90000002, 0x90000003, 0x91000021, 0x91000042, 0x9104C113,
        0x91000063, 0x14000011, 0x90000008, 0xF9400108, 0x90000001, 0x90000002,
        0x91000021, 0x91000042, 0x14000007, 0x90000008, 0xF9400108, 0x90000001,
        0x90000002, 0x91000021, 0x91000042, 0x90000003, 0x9104C113, 0x91000063,
        0xAA1303E0, 0x94000000, 0xAA1303E0, 0x94000000, 0x94000000,
    ], [], [], [(17, 0xFC000000U), (23, 0xFC000000U), (30, 0xFC000000U), (35, 0xFC000000U), (41, 0xFC000000U), (91, 0xFC000000U), (100, 0xFC000000U), (107, 0xFC000000U), (118, 0xFC000000U), (143, 0xFC000000U), (148, 0x9F00001FU), (149, 0xFFC003FFU), (150, 0x9F00001FU), (151, 0x9F00001FU), (152, 0x9F00001FU), (153, 0xFFC003FFU), (154, 0xFFC003FFU), (156, 0xFFC003FFU), (158, 0x9F00001FU), (159, 0xFFC003FFU), (160, 0x9F00001FU), (161, 0x9F00001FU), (162, 0xFFC003FFU), (163, 0xFFC003FFU), (165, 0x9F00001FU), (166, 0xFFC003FFU), (167, 0x9F00001FU), (168, 0x9F00001FU), (169, 0xFFC003FFU), (170, 0xFFC003FFU), (171, 0x9F00001FU), (173, 0xFFC003FFU), (175, 0xFC000000U), (177, 0xFC000000U), (178, 0xFC000000U)]);

}
