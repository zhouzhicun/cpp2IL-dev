using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

internal enum NativeExceptionOperation { BeginCatch, EndCatch, ResumeUnwind, Terminate, BeginCatchAndTerminate, Throw, Rethrow }
internal sealed record ExceptionRuntimeProof(ulong Entry, NativeExceptionOperation Operation,
    IReadOnlyList<ulong> EvidenceAddresses)
{
    internal bool DoesNotReturn => Operation is NativeExceptionOperation.ResumeUnwind
        or NativeExceptionOperation.Terminate or NativeExceptionOperation.BeginCatchAndTerminate
        or NativeExceptionOperation.Throw or NativeExceptionOperation.Rethrow;
}

/// <summary>Runtime ABI identities, separate from the semantics of a managed exception handler.</summary>
internal static class Arm64ExceptionRuntimeProof
{
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext,
        ConcurrentDictionary<ulong, ExceptionRuntimeProof?>> Cache = new();

    internal static ExceptionRuntimeProof? Find(ApplicationAnalysisContext app, ulong address)
    {
        return Cache.GetValue(app, _ => new()).GetOrAdd(address, at => Describe(at, Read,
            p => app.Binary.TryGetExportedFunctionName(p, out var name) ? name : Arm64ImportResolver.GetImportName(app, p))
            ?? (Arm64UnwindResumeProof.IsResume(app, at)
                ? new(at, NativeExceptionOperation.ResumeUnwind, new[] { at }) : null));

        // Only complete, validated FDE bodies can establish an unnamed wrapper identity.
        // Imported functions are identified by their relocation, without reading across a PLT entry.
        IReadOnlyList<Arm64Instruction> Read(ulong at)
        {
            var boundary = Arm64FunctionBoundaryProber.GetOrCreate(app).Probe(at);
            if (boundary.UnwindIssue != null || boundary.Unwind is not { } frame || frame.Start != at
                || frame.End <= at || frame.End - at > 12 || frame.ExceptionDataIssue != null
                || frame.ActionDataIssue != null || frame.CallSites.Any(s => s.LandingPad != 0)) return [];
            var binary = app.Binary;
            if (!binary.TryMapVirtualAddressToRaw(at, out var raw) || raw < 0 || raw > binary.RawLength
                || (ulong)(binary.RawLength - raw) < frame.End - at) return [];
            try { return Disassembler.Disassemble(binary.GetRawBinaryContent().Slice((int)raw, (int)(frame.End - at)),
                at, new(true, true, false)).ToList(); }
            catch { return []; }
        }
    }

    internal static ExceptionRuntimeProof? Describe(ulong entry,
        Func<ulong, IReadOnlyList<Arm64Instruction>> readComplete, Func<ulong, string?> name)
    {
        if (entry == 0) return null;
        var seen = new HashSet<ulong>(); var evidence = new List<ulong>(); var at = entry;
        for (var depth = 0; depth < 5 && seen.Add(at); depth++)
        {
            if (Known(name(at)) is { } known)
            {
                evidence.Add(at);
                return new(entry, known, evidence.AsReadOnly());
            }
            var code = readComplete(at);
            if (code.Count == 0 || code.Where((i, n) => i.Address != at + (ulong)n * 4).Any()) return null;
            evidence.AddRange(code.Select(i => i.Address));
            if (code.Count == 1 && code[0].Mnemonic == Arm64Mnemonic.B
                && code[0].MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL)
            { at = code[0].BranchTarget; continue; }
            // Complete no-return wrapper: save LR, then pass the unchanged exception to
            // a proven terminal ABI function. Never accept a returning callee here.
            if (code.Count == 2 && code[0].Mnemonic == Arm64Mnemonic.STR
                && code[0].Op0Reg == Arm64Register.X30 && code[0].MemBase == Arm64Register.X31
                && code[0].MemOffset == -16 && code[0].MemIndexMode == Arm64MemoryIndexMode.PreIndex
                && code[0].MemAddendReg == Arm64Register.INVALID && code[1].Mnemonic == Arm64Mnemonic.BL
                && Known(name(code[1].BranchTarget)) is NativeExceptionOperation.ResumeUnwind)
            {
                evidence.Add(code[1].BranchTarget);
                return new(entry, NativeExceptionOperation.ResumeUnwind, evidence.AsReadOnly());
            }
            if (code.Count != 3 || code[0].Mnemonic != Arm64Mnemonic.STR
                || code[0].Op0Reg != Arm64Register.X30 || code[0].MemBase != Arm64Register.X31
                || code[0].MemOffset != -16 || code[0].MemIndexMode != Arm64MemoryIndexMode.PreIndex
                || code[0].MemAddendReg != Arm64Register.INVALID
                || code[1].Mnemonic != Arm64Mnemonic.BL || code[2].Mnemonic != Arm64Mnemonic.BL
                || name(code[1].BranchTarget) != "__cxa_begin_catch"
                || name(code[2].BranchTarget) != "_ZSt9terminatev") return null;
            evidence.Add(code[1].BranchTarget); evidence.Add(code[2].BranchTarget);
            // Original x0 is passed to begin_catch, then std::terminate is invoked.
            // This is not a managed rethrow and must never lower to CIL throw/rethrow.
            return new(entry, NativeExceptionOperation.BeginCatchAndTerminate, evidence.AsReadOnly());
        }
        return null;
    }

    internal static NativeExceptionOperation? Known(string? name) => name switch
    {
        "__cxa_begin_catch" => NativeExceptionOperation.BeginCatch,
        "__cxa_end_catch" => NativeExceptionOperation.EndCatch,
        "_Unwind_Resume" => NativeExceptionOperation.ResumeUnwind,
        "_ZSt9terminatev" => NativeExceptionOperation.Terminate,
        "__cxa_throw" or "il2cpp_raise_exception" => NativeExceptionOperation.Throw,
        "__cxa_rethrow" => NativeExceptionOperation.Rethrow,
        _ => null
    };
}
