using System;
using System.Collections.Generic;
using System.Collections.Concurrent;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// A native rethrow fact, not a CIL throw rewrite. A finally reconstruction must preserve
/// the pending managed exception and its stack trace, and still prove all cleanup paths.
/// </summary>
internal sealed record ExceptionRethrowProof(ulong Entry, ulong Implementation, ulong TypeInfo,
    IReadOnlyList<ulong> EvidenceAddresses);

internal static class Arm64ExceptionRethrowProof
{
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext,
        ConcurrentDictionary<(ulong, ulong), ExceptionRethrowProof?>> Cache = new();

    internal static ExceptionRethrowProof? Find(ApplicationAnalysisContext app, ulong address, ulong typeInfo)
        => Cache.GetValue(app, _ => new()).GetOrAdd((address, typeInfo), key => Describe(key.Item1, key.Item2,
            at => ReadComplete(app, at), at => app.Binary.TryGetExportedFunctionName(at, out var name)
                ? name : Arm64ImportResolver.GetImportName(app, at), at => ReadTypeName(app, at)));

    internal static string? ReadTypeName(ApplicationAnalysisContext app, ulong typeInfo)
    {
        var binary = app.Binary;
        // Itanium type_info: vptr followed by the encoded name pointer. ELF relocations
        // have already been applied. A readable name alone does not prove a throw helper.
        if (typeInfo == 0 || typeInfo > ulong.MaxValue - 8 || !binary.IsLittleEndian
            || !binary.TryMapVirtualAddressToRaw(typeInfo + 8, out var raw) || raw < 0 || raw > binary.RawLength - 8) return null;
        var data = binary.GetRawBinaryContent();
        ulong pointer = 0;
        for (var n = 0; n < 8; n++) pointer |= (ulong)data[(int)raw + n] << (8 * n);
        return Analysis.ThrowHelperRecovery.ReadCStringAtVirtualAddress(app, pointer, 128);
    }

    private static IReadOnlyList<Arm64Instruction> ReadComplete(ApplicationAnalysisContext app, ulong at)
    {
        var boundary = Arm64FunctionBoundaryProber.GetOrCreate(app).Probe(at);
        if (boundary.UnwindIssue != null || boundary.Unwind is not { } frame || frame.Start != at
            || frame.End <= at || frame.End - at > 64 || frame.ExceptionDataIssue != null
            || frame.CallSites.Any(s => s.LandingPad != 0)) return [];
        var binary = app.Binary;
        if (!binary.TryMapVirtualAddressToRaw(at, out var raw) || raw < 0 || (ulong)(binary.RawLength - raw) < frame.End - at) return [];
        try { return Disassembler.Disassemble(binary.GetRawBinaryContent().Slice((int)raw, (int)(frame.End - at)), at,
            new(true, true, false)).ToList(); }
        catch { return []; }
    }

    internal static ExceptionRethrowProof? Describe(ulong entry, ulong typeInfo,
        Func<ulong, IReadOnlyList<Arm64Instruction>> read, Func<ulong, string?> name, Func<ulong, string?> typeName)
    {
        if (entry == 0 || typeInfo == 0 || typeName(typeInfo) != "22Il2CppExceptionWrapper") return null;
        var address = entry; var seen = new HashSet<ulong>(); var evidence = new List<ulong>();
        for (var depth = 0; depth < 5 && seen.Add(address); depth++)
        {
            var code = read(address);
            if (code.Count == 0 || code.Where((i, n) => i.Address != address + (ulong)n * 4).Any()) return null;
            evidence.AddRange(code.Select(i => i.Address));
            if (code.Count == 1 && code[0].Mnemonic == Arm64Mnemonic.B
                && code[0].MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL)
            { address = code[0].BranchTarget; continue; }
            if (code.Count == 2 && Memory(code[0], Arm64Mnemonic.STR, Arm64Register.X30, Arm64Register.X31,
                    -16, Arm64MemoryIndexMode.PreIndex) && code[1].Mnemonic == Arm64Mnemonic.BL)
            { address = code[1].BranchTarget; continue; }
            if (code.Count != 9) return null;
            var saved = code[1].Op0Reg;
            if (saved < Arm64Register.X19 || saved > Arm64Register.X28
                || code[0].Mnemonic != Arm64Mnemonic.STP
                || !((code[0].Op0Reg == Arm64Register.X30 && code[0].Op1Reg == saved)
                    || (code[0].Op0Reg == saved && code[0].Op1Reg == Arm64Register.X30))
                || code[0].MemBase != Arm64Register.X31 || code[0].MemOffset != -16
                || code[0].MemIndexMode != Arm64MemoryIndexMode.PreIndex || code[0].MemAddendReg != Arm64Register.INVALID
                || !Move(code[1], saved, Arm64Register.X0)
                || code[2].Mnemonic != Arm64Mnemonic.MOV || code[2].Op0Reg != Arm64Register.W0
                || code[2].Op1Kind != Arm64OperandKind.Immediate || code[2].Op1Imm != 8
                || !Call(code[3], "__cxa_allocate_exception", name)
                || code[4].Mnemonic != Arm64Mnemonic.ADRP || code[4].Op0Reg != Arm64Register.X1
                || code[4].Op1Kind != Arm64OperandKind.Immediate
                || code[5].Mnemonic != Arm64Mnemonic.ADD || code[5].Op0Reg != Arm64Register.X1
                || code[5].Op1Reg != Arm64Register.X1 || code[5].Op2Kind != Arm64OperandKind.Immediate
                || code[5].Op2Imm < 0 || code[5].Op2Imm >= 4096
                || !Move(code[6], Arm64Register.X2, Arm64Register.X31)
                || !Memory(code[7], Arm64Mnemonic.STR, saved, Arm64Register.X0, 0, Arm64MemoryIndexMode.Offset)
                || !Call(code[8], "__cxa_throw", name)) return null;
            var loadedType = unchecked((ulong)((long)(code[4].Address & ~0xfffUL) + code[4].Op1Imm + code[5].Op2Imm));
            if (loadedType != typeInfo) return null;
            // All instructions are accounted for: allocate precisely one pointer, store the
            // original x0, and throw it with matching RTTI and a null native destructor.
            return new(entry, address, typeInfo, evidence.AsReadOnly());
        }
        return null;
    }

    private static bool Call(Arm64Instruction i, string target, Func<ulong, string?> name)
        => i.Mnemonic == Arm64Mnemonic.BL && i.BranchTarget != 0 && name(i.BranchTarget) == target;
    private static bool Move(Arm64Instruction i, Arm64Register to, Arm64Register from)
        => i.Mnemonic == Arm64Mnemonic.MOV && i.Op0Reg == to && i.Op1Kind == Arm64OperandKind.Register
            && i.Op1Reg == from && i.Op2Kind == Arm64OperandKind.None;
    private static bool Memory(Arm64Instruction i, Arm64Mnemonic op, Arm64Register value, Arm64Register basis,
        long offset, Arm64MemoryIndexMode mode)
        => i.Mnemonic == op && i.Op0Reg == value && i.MemBase == basis && i.MemOffset == offset
            && i.MemIndexMode == mode && i.MemAddendReg == Arm64Register.INVALID;
}
