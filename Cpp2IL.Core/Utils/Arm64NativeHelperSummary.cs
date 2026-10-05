using System;
using System.Collections.Generic;
using System.Collections.Concurrent;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

internal enum NativeHelperKind { Unknown, ArrayElementTypeGuard, AtomicCompareExchange, ReflectionMethodObject, AtomicAcquireRelease, ExceptionRuntime, InstanceFieldAddress, InstanceFieldWrite }
internal enum NativeAtomicOrdering { AcquireRelease, SequentiallyConsistent }
internal sealed record NativeAtomicEffects(int LocationArgument, int ReplacementArgument, int ComparandArgument,
    int AccessBytes, NativeAtomicOrdering Ordering, bool GcWriteBarrier)
{
    // CAS reads the location, conditionally writes replacement, and returns the observed old value.
    internal bool ReturnsObservedValue => true;
}

internal sealed record NativeHelperSummary(NativeCallPrototype Prototype, IReadOnlyList<ulong> EvidenceAddresses,
    NativeHelperKind Kind = NativeHelperKind.Unknown)
{
    // The native ABI cannot identify a managed pointee. The eventual typed-byref
    // rewrite must independently match this proven exclusive access width.
    internal int? AtomicAccessBytes { get; init; }
    internal NativeAtomicEffects? AtomicEffects { get; init; }
    internal IReadOnlyList<ulong> Dependencies { get; init; } = Array.Empty<ulong>();
    internal ExceptionRuntimeProof? ExceptionEffects { get; init; }
}

internal static class Arm64NativeHelperSummary
{
    // These facts depend only on immutable native bytes and runtime identities, never on mutable ISIL types.
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, NativeHelperSemanticCache> Cache = new();

    internal static NativeHelperSummary? Find(ApplicationAnalysisContext app, ulong address)
    {
        if (app.MethodsByAddress.ContainsKey(address)) return null;
        return Cache.GetValue(app, _ => new NativeHelperSemanticCache()).Resolve(address, RuntimeLayoutContract.Get(app), a =>
        {
            var body = Read(a, 17);
            if (RuntimeLayoutContract.Get(app)?.Offsets.ContainsKey("FieldInfo.offset") == true && body.Count > 0
                && (body[0].Mnemonic == Arm64Mnemonic.B || body[0].Mnemonic == Arm64Mnemonic.LDR && body[0].MemBase == Arm64Register.X1)
                && Arm64FieldDataProof.Find(app, a) is { } fieldAddress) return fieldAddress;
            if (RuntimeLayoutContract.Get(app)?.Offsets.ContainsKey("FieldInfo.offset") == true && body.Count >= 4
                && body[0].Mnemonic == Arm64Mnemonic.STR && body[0].Op0Reg == Arm64Register.X30
                && body[1].Mnemonic == Arm64Mnemonic.STP
                && body[2].Mnemonic == Arm64Mnemonic.MOV && body[2].Op1Reg == Arm64Register.X2
                && body[3].Mnemonic == Arm64Mnemonic.MOV && body[3].Op1Reg == Arm64Register.W3
                && Arm64FieldWriteProof.Describe(a, at => Arm64FieldDataProof.Read(app, at), child => Find(app, child),
                    at => Arm64ImportResolver.GetImportName(app, at)) is { } fieldWrite) return fieldWrite;
            // Cheap native prefix filter before asking for a complete FDE and ABI proof.
            // All other call sites retain their existing analysis cost.
            if (body.Count >= 3 && body[0].Mnemonic == Arm64Mnemonic.STR && body[0].Op0Reg == Arm64Register.X30
                && body[1].Mnemonic == Arm64Mnemonic.BL && body[2].Mnemonic == Arm64Mnemonic.BL
                && Arm64ExceptionRuntimeProof.Find(app, a) is { Operation: NativeExceptionOperation.BeginCatchAndTerminate } proof)
                return new NativeHelperSummary(new("__clang_call_terminate", NativeAbiType.Void, NativeAbiType.Pointer),
                    proof.EvidenceAddresses, NativeHelperKind.ExceptionRuntime)
                { ExceptionEffects = proof, Dependencies = [body[1].BranchTarget, body[2].BranchTarget] };
            return Describe(body, Read, Name, RuntimeLayoutContract.Get(app)?.MethodDeclaringTypeOffset,
                child => Find(app, child), ReadWord);
        });

        uint? ReadWord(ulong at)
        {
            var binary = app.Binary;
            if (!binary.IsLittleEndian || !binary.TryMapVirtualAddressToRaw(at, out var raw) || raw < 0 || raw + 4 > binary.RawLength) return null;
            var bytes = binary.GetRawBinaryContent().Slice((int)raw, 4);
            return (uint)(bytes[0] | bytes[1] << 8 | bytes[2] << 16 | bytes[3] << 24);
        }

        IReadOnlyList<Arm64Instruction> Read(ulong at, int count)
        {
            var binary = app.Binary;
            if (!binary.TryMapVirtualAddressToRaw(at, out var raw) || raw < 0 || raw + count * 4 > binary.RawLength) return [];
            try { return Disassembler.Disassemble(binary.GetRawBinaryContent().Slice((int)raw, count * 4), at, new(true, true, false)).ToList(); }
            catch { return []; }
        }
        string? Name(ulong at)
        {
            var functions = app.GetOrCreateKeyFunctionAddresses();
            var canonical = functions.CanonicalAddress(at);
            foreach (var pair in functions.Pairs)
                if (pair.Value != 0 && pair.Value == canonical) return pair.Key;
            return Arm64RuntimeHelperCatalog.GetOrCreate(app).TryGetName(at);
        }
    }

    // A deliberately bounded proof of this helper family. A partial match must retain the unknown ABI.
    // The normal path tests null or object_is_inst(value, array->klass->element_class).
    // The summary alone never removes the check: a caller must separately prove compatibility.
    internal static NativeHelperSummary? Describe(IReadOnlyList<Arm64Instruction> body,
        Func<ulong, int, IReadOnlyList<Arm64Instruction>> read, Func<ulong, string?> name, long? methodClassOffset = null,
        Func<ulong, NativeHelperSummary?>? resolve = null, Func<ulong, uint?>? readWord = null)
    {
        // The codegen wrapper supplies MethodInfo::klass as the second native API argument.
        // Its one-input ABI follows from these bytes, not from the wrapper's display name.
        if (methodClassOffset is > 0 && Contiguous(body, 2)
            && Load(body[0], Arm64Register.X1, Arm64Register.X0, methodClassOffset.Value)
            && TailBranch(body[1]) && name(body[1].BranchTarget) is "il2cpp_method_get_object" or "thunk(il2cpp_method_get_object)")
            return new(new NativeCallPrototype("il2cpp_codegen_get_method_object", NativeAbiType.Pointer, NativeAbiType.Pointer),
                [body[0].Address, body[1].BranchTarget], NativeHelperKind.ReflectionMethodObject);
        if (Arm64AtomicHelperSummary.Describe(body, name) is { } atomic) return atomic;
        if (Arm64OutlinedAtomicProbe.AcquireReleaseSummary(body, readWord) is { } atomicLeaf) return atomicLeaf;
        if (Arm64OutlinedAtomicProbe.Describe(body, read, name, resolve, readWord) is { } outlinedAtomic) return outlinedAtomic;
        if (!Contiguous(body, 13) || !Save(body[0])
            || !ZeroBranch(body[1], Arm64Register.X1, body[8].Address)
            || !Load(body[2], Arm64Register.X8, Arm64Register.X0, 0)
            || !Move(body[3], Arm64Register.X0, Arm64Register.X1)
            || !Load(body[4], Arm64Register.X8, Arm64Register.X8, 0x40)
            || !Move(body[5], Arm64Register.X1, Arm64Register.X8)
            || body[6].Mnemonic != Arm64Mnemonic.BL
            || !ZeroBranch(body[7], Arm64Register.X0, body[10].Address)
            || !Restore(body[8]) || body[9].Mnemonic != Arm64Mnemonic.RET
            || !(body[9].Op0Kind == Arm64OperandKind.None || body[9].Op0Reg == Arm64Register.X30)
            || body[10].Mnemonic != Arm64Mnemonic.BL || !Move(body[11], Arm64Register.X1, Arm64Register.X31)
            || body[12].Mnemonic != Arm64Mnemonic.BL) return null;
        if (Unwrap(name(body[6].BranchTarget)) is not ("il2cpp_codegen_object_is_inst" or "il2cpp_vm_object_is_inst")) return null;

        var evidence = new List<ulong> { body[0].Address, body[6].BranchTarget, body[12].BranchTarget };
        if (!IsRaise(name(body[12].BranchTarget)))
        {
            // Some builds clear exception stack-trace fields before the non-returning runtime raise.
            // Prove this unnamed wrapper rather than assuming every callee at the failure exit is a throw.
            var wrapper = read(body[12].BranchTarget, 3);
            if (!Contiguous(wrapper, 3) || wrapper[0].Address != body[12].BranchTarget || !Save(wrapper[0])
                || !Memory(wrapper[1], Arm64Mnemonic.STP, Arm64Register.X31, Arm64Register.X0, 0x38, Arm64MemoryIndexMode.Offset)
                || wrapper[1].Op1Reg != Arm64Register.X31 || wrapper[2].Mnemonic != Arm64Mnemonic.BL
                || !IsRaise(name(wrapper[2].BranchTarget))) return null;
            evidence.Add(wrapper[2].BranchTarget);
        }
        var factory = body[10].BranchTarget;
        var seen = new HashSet<ulong>();
        for (var depth = 0; depth < 5; depth++)
        {
            if (!seen.Add(factory)) return null;
            evidence.Add(factory);
            var code = read(factory, 9);
            if (code.Count == 0 || code[0].Address != factory) return null;
            // Only a pure tail branch preserves the no-input factory contract.
            if (TailBranch(code[0])) { factory = code[0].BranchTarget; continue; }
            if (!Contiguous(code, 9) || !Save(code[0]) || code[1].Mnemonic != Arm64Mnemonic.BL
                || !Page(code[2], Arm64Register.X1) || !Page(code[3], Arm64Register.X2)
                || !PageOffset(code[4], Arm64Register.X1) || !PageOffset(code[5], Arm64Register.X2)
                || !Move(code[6], Arm64Register.X3, Arm64Register.X31) || !Restore(code[7]) || !TailBranch(code[8])
                || Unwrap(name(code[1].BranchTarget)) != "il2cpp_get_corlib"
                || Unwrap(name(code[8].BranchTarget)) != "il2cpp_exception_from_name_msg") return null;
            evidence.Add(code[1].BranchTarget); evidence.Add(code[8].BranchTarget);
            return new(new NativeCallPrototype("il2cpp_codegen_array_element_type_check", NativeAbiType.Pointer,
                NativeAbiType.Pointer, NativeAbiType.Pointer), evidence.AsReadOnly(), NativeHelperKind.ArrayElementTypeGuard);
        }
        return null;
    }

    private static string? Unwrap(string? name) => name != null && name.StartsWith("thunk(", StringComparison.Ordinal) && name.EndsWith(')') ? name[6..^1] : name;
    private static bool IsRaise(string? name) => Unwrap(name) is "il2cpp_codegen_raise_exception" or "il2cpp_vm_exception_raise" or "il2cpp_raise_exception";
    private static bool TailBranch(Arm64Instruction i) => i.Mnemonic == Arm64Mnemonic.B && i.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL;
    private static bool Contiguous(IReadOnlyList<Arm64Instruction> code, int count) => code.Count >= count
        && Enumerable.Range(0, count).All(i => code[i].Address == code[0].Address + (ulong)(i * 4));
    private static bool Memory(Arm64Instruction i, Arm64Mnemonic op, Arm64Register value, Arm64Register basis, long offset, Arm64MemoryIndexMode mode)
        => i.Mnemonic == op && i.Op0Reg == value && i.MemBase == basis && i.MemOffset == offset && i.MemIndexMode == mode && i.MemAddendReg == Arm64Register.INVALID;
    private static bool Save(Arm64Instruction i) => Memory(i, Arm64Mnemonic.STR, Arm64Register.X30, Arm64Register.X31, -16, Arm64MemoryIndexMode.PreIndex);
    private static bool Restore(Arm64Instruction i) => Memory(i, Arm64Mnemonic.LDR, Arm64Register.X30, Arm64Register.X31, 16, Arm64MemoryIndexMode.PostIndex);
    private static bool Load(Arm64Instruction i, Arm64Register value, Arm64Register basis, long offset) => Memory(i, Arm64Mnemonic.LDR, value, basis, offset, Arm64MemoryIndexMode.Offset);
    private static bool Move(Arm64Instruction i, Arm64Register to, Arm64Register from) => i.Mnemonic == Arm64Mnemonic.MOV && i.Op0Reg == to && i.Op1Kind == Arm64OperandKind.Register && i.Op1Reg == from && i.Op2Kind == Arm64OperandKind.None;
    private static bool ZeroBranch(Arm64Instruction i, Arm64Register value, ulong target) => i.Mnemonic == Arm64Mnemonic.CBZ && i.Op0Reg == value && unchecked((ulong)((long)i.Address + i.Op1Imm)) == target;
    private static bool Page(Arm64Instruction i, Arm64Register to) => i.Mnemonic == Arm64Mnemonic.ADRP && i.Op0Reg == to;
    private static bool PageOffset(Arm64Instruction i, Arm64Register value) => i.Mnemonic == Arm64Mnemonic.ADD && i.Op0Reg == value && i.Op1Reg == value && i.Op2Kind == Arm64OperandKind.Immediate && i.Op3Kind == Arm64OperandKind.None;
}
