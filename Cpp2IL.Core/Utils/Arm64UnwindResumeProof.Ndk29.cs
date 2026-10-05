using System;

namespace Cpp2IL.Core.Utils;

internal static partial class Arm64UnwindResumeProof
{
    // Runtime identity/ABI evidence from the official NDK r29 object, independently
    // checked against complete application FDEs. This is not a managed catch proof.
    // Source: llvm-project 5e96669f06077099aa41290cdb4c5e6fa0f59349,
    // libunwind/src/UnwindLevel1.c, libunwind.cpp, UnwindCursor.hpp and ARM64 .S files.
    // The complete SetInfo/DwarfStep SDK bodies are the same explicit lower-runtime
    // trust boundary as the older profile; this does not prove the entire DWARF VM.
    private static bool DescribeNdk29(ulong entry, uint[]? body, Readers read)
    {
        if (!Match(entry, body, Ndk29Resume, out var resume)
            || !Match(resume.Calls[1], read.Complete(resume.Calls[1]), Ndk29Phase2, out var normal)
            || !Match(resume.Calls[2], read.Complete(resume.Calls[2]), Ndk29Forced, out var forced)
            || !Leaf(resume.Calls[0], Ndk29Capture, read)) return false;
        // Both phase-2 paths operate on the original exception and the same initialized
        // cursor. Full instruction matching also retains all GCS control flow/operations.
        if (normal.Calls[0] != forced.Calls[0]
            || normal.Calls[1] != normal.Calls[2] || normal.Calls[1] != normal.Calls[3]
            || normal.Calls[1] != normal.Calls[7] || normal.Calls[1] != forced.Calls[1]
            || normal.Calls[1] != forced.Calls[4]
            || normal.Calls[4] != normal.Calls[6] || normal.Calls[4] != normal.Calls[8]
            || normal.Calls[5] != normal.Calls[9] || normal.Calls[5] != forced.Calls[5]
            || normal.Calls[13] != forced.Calls[2] || normal.Calls[14] != forced.Calls[3]
            || !Diagnostic(resume, 3, "_Unwind_Resume", "_Unwind_Resume() can't return", read)
            || !Diagnostic(normal, 10, "unwind_phase2",
                "during phase1 personality function said it would stop here, but now in phase2 it did not stop here", read)) return false;
        if (!Match(normal.Calls[0], read.Complete(normal.Calls[0]), Ndk29Initialize, out var init)
            || read.FunctionName(init.Calls[0]) != "memcpy"
            || !Match(normal.Calls[1], read.Complete(normal.Calls[1]), Ndk29Step, out _)
            || !Match(normal.Calls[4], read.Complete(normal.Calls[4]), Ndk29GetRegister, out _)
            || !Match(normal.Calls[5], read.Complete(normal.Calls[5]), Ndk29GetInfo, out _)
            || !Match(normal.Calls[13], read.Complete(normal.Calls[13]), Ndk29CetRegisters, out _)
            || !JumpTarget(normal.Calls[14], read, out var restore)
            || !Leaf(restore, Ndk29Restore, read)) return false;
        var table = init.Addresses[0];
        if (table == 0 || init.Addresses[1] == 0 || table > ulong.MaxValue - 0x78) return false;
        bool Slot(uint offset, Pattern shape, out Matched found)
        {
            found = default;
            return read.ReadOnlyPointer(table + offset) is { } at && at != 0
                && Match(at, read.Complete(at), shape, out found);
        }
        if (!Slot(0x10, Ndk29ValidRegister, out _)
            || !Slot(0x18, Ndk29RegisterValue, out var registers)
            || !Diagnostic(registers, 0, "getRegister", "unsupported arm64 register", read)
            || !Slot(0x40, Ndk29StepCursor, out var step)
            || !Slot(0x48, Ndk29InfoCursor, out _)
            || !Slot(0x78, Ndk29RegistersCursor, out _)
            || read.ReadOnlyPointer(table + 0x68) != init.Calls[1]
            || !read.HasExactFunction(init.Calls[1]) || !read.HasExactFunction(step.Calls[0])
            || init.Calls[1] == step.Calls[0]
            || !Match(init.Calls[1], read.Complete(init.Calls[1]), Ndk29SetInfo, out var setInfo)
            || !Match(step.Calls[0], read.Complete(step.Calls[0]), Ndk29DwarfStep, out var dwarf)) return false;
        // Consistent CFI parser identities and observable C-library boundaries. The
        // private parser routines inside these full SDK bodies are not recursively proved.
        if (setInfo.Calls[4] != dwarf.Calls[0] || setInfo.Calls[6] != dwarf.Calls[2]
            || setInfo.Calls[3] != setInfo.Calls[7]
            || dwarf.Calls[5] != dwarf.Calls[7] || dwarf.Calls[5] != dwarf.Calls[8]
            || dwarf.Calls[5] != dwarf.Calls[10] || dwarf.Calls[5] != dwarf.Calls[12]
            || setInfo.Addresses[1] != setInfo.Addresses[2] || setInfo.Addresses[1] != setInfo.Addresses[3]) return false;
        return read.FunctionName(setInfo.Calls[0]) == "dl_iterate_phdr"
            && read.FunctionName(setInfo.Calls[2]) == "pthread_rwlock_rdlock"
            && read.FunctionName(setInfo.Calls[3]) == "pthread_rwlock_unlock"
            && read.FunctionName(setInfo.Calls[5]) == "memset"
            && read.FunctionName(setInfo.Calls[8]) == "__errno"
            && read.FunctionName(setInfo.Calls[9]) == "syscall"
            && read.FunctionName(dwarf.Calls[1]) == "memset"
            && read.FunctionName(dwarf.Calls[4]) == "memcpy"
            && dwarf.Calls[4] == dwarf.Calls[9] && dwarf.Calls[4] == dwarf.Calls[11] && dwarf.Calls[4] == dwarf.Calls[13]
            && read.FunctionName(dwarf.Calls[14]) == "fprintf" && read.FunctionName(dwarf.Calls[15]) == "fflush"
            && read.FunctionName(dwarf.Calls[16]) == "abort"
            && dwarf.Calls[14] == dwarf.Calls[17] && dwarf.Calls[14] == dwarf.Calls[20]
            && dwarf.Calls[15] == dwarf.Calls[18] && dwarf.Calls[15] == dwarf.Calls[21]
            && dwarf.Calls[16] == dwarf.Calls[19] && dwarf.Calls[16] == dwarf.Calls[22];
    }

    private static bool JumpTarget(ulong entry, Readers read, out ulong target)
    {
        target = 0; var body = read.Complete(entry);
        if (Match(entry, body, Ndk29CetJumpTarget, out var got))
        {
            target = read.ReadOnlyPointer(got.Addresses[0]) ?? 0;
            return target != 0;
        }
        // LLD may resolve a local GOT address into ADRP+ADD, or NOP+ADR. These
        // alternatives preserve the destination and must point at the complete
        // independently checked ARM64 register-restore leaf. No arbitrary NOP skip.
        if (body is not { Length: 4 } || body[0] != Ndk29CetJumpTarget.Words[0]
            || body[3] != Ndk29CetJumpTarget.Words[3]) return false;
        if (body[1] == 0xD503201F && (body[2] & 0x9F00001F) == 0x10000000)
            return DecodeAdr(entry + 8, body[2], out target) && target != 0;
        if ((body[1] & 0x9F00001F) != 0x90000000 || (body[2] & 0xFFC003FF) != 0x91000000) return false;
        var immediate = ((body[1] >> 29) & 3) | (((body[1] >> 5) & 0x7FFFF) << 2);
        var delta = ((long)(unchecked((int)(immediate << 11)) >> 11)) << 12;
        return Add((entry + 4) & ~0xFFFUL, delta, out var page)
            && Add(page, ((body[2] >> 10) & 0xFFF), out target) && target != 0;
    }

    private static bool DecodeAdr(ulong at, uint word, out ulong target)
    {
        var immediate = ((word >> 29) & 3) | (((word >> 5) & 0x7FFFF) << 2);
        return Add(at, (int)(immediate << 11) >> 11, out target);
    }
}
