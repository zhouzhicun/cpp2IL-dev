using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

/// <summary>Complete native proof of instance + FieldInfo.offset, adjusted for unboxed value-type receivers.</summary>
internal static class Arm64FieldDataProof
{
    internal static NativeHelperSummary? Find(ApplicationAnalysisContext app, ulong address)
        => Describe(address, RuntimeLayoutContract.Get(app), at => Read(app, at));

    internal static IReadOnlyList<Arm64Instruction> Read(ApplicationAnalysisContext app, ulong at)
    {
        var binary = app.Binary;
        if (binary.PointerSizeBytes != 8 || !binary.IsLittleEndian) return [];
        var boundary = Arm64FunctionBoundaryProber.GetOrCreate(app).Probe(at);
        if (boundary.UnwindIssue != null || boundary.Unwind is not { ExceptionDataIssue: null, ActionDataIssue: null } frame
            || frame.Start != at || frame.End <= at || frame.End - at > 40
            || frame.CallSites.Any(s => s.LandingPad != 0)
            || !binary.TryMapVirtualAddressToRaw(at, out var raw) || raw < 0 || raw > binary.RawLength
            || (ulong)(binary.RawLength - raw) < frame.End - at) return [];
        try { return Disassembler.Disassemble(binary.GetRawBinaryContent().Slice((int)raw, (int)(frame.End - at)), at, new(true, true, false)).ToList(); }
        catch { return []; }
    }

    internal static NativeHelperSummary? Describe(ulong address, RuntimeLayoutContract? layout,
        Func<ulong, IReadOnlyList<Arm64Instruction>> read)
    {
        if (layout == null || !layout.Offsets.TryGetValue("FieldInfo.parent", out var parent)
            || !layout.Offsets.TryGetValue("FieldInfo.offset", out var offset)
            || !layout.Offsets.TryGetValue("Il2CppClass.byval_arg", out var byval)
            || !layout.Offsets.TryGetValue("Il2CppObject.size", out var header)
            || layout.FindBitField("Il2CppType.valuetype") is not { FirstBit: 7, LastBit: 7, Offset: >= 3 } bit) return null;
        var seen = new HashSet<ulong>(); var evidence = new List<ulong>();
        for (var depth = 0; depth < 5 && seen.Add(address); depth++)
        {
            var b = read(address);
            if (b.Count == 0 || b.Where((i, n) => i.Address != address + (ulong)n * 4).Any()) return null;
            evidence.AddRange(b.Select(i => i.Address));
            if (b.Count == 1 && b[0].Mnemonic == Arm64Mnemonic.B
                && b[0].MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL)
            { address = b[0].BranchTarget; continue; }
            if (b.Count != 8) return null;
            var klass = b[0].Op0Reg; var sum = b[1].Op0Reg; var unboxed = b[4].Op0Reg;
            bool Scratch(Arm64Register r) => r is >= Arm64Register.X2 and <= Arm64Register.X17;
            if (!Scratch(klass) || !Scratch(sum) || !Scratch(unboxed) || klass == sum || klass == unboxed || sum == unboxed
                || !Load(b[0], Arm64Mnemonic.LDR, klass, Arm64Register.X1, parent)
                || !Load(b[1], Arm64Mnemonic.LDRSW, sum, Arm64Register.X1, offset)
                || !Load(b[2], Arm64Mnemonic.LDR, W(klass), klass, byval + bit.Offset - 3)
                || !Arithmetic(b[3], Arm64Mnemonic.ADD, sum, Arm64Register.X0, sum, null)
                || !Arithmetic(b[4], Arm64Mnemonic.SUB, unboxed, sum, Arm64Register.INVALID, header)
                || b[5].Mnemonic != Arm64Mnemonic.CMP || b[5].Op0Reg != W(klass)
                || b[5].Op1Kind != Arm64OperandKind.Immediate || b[5].Op1Imm != 0 || b[5].Op2Kind != Arm64OperandKind.None
                || b[6].Mnemonic != Arm64Mnemonic.CSEL || b[6].Op0Reg != Arm64Register.X0
                || b[6].Op1Reg != sum || b[6].Op2Reg != unboxed || b[6].FinalOpConditionCode != Arm64ConditionCode.GE
                || b[7].Mnemonic != Arm64Mnemonic.RET || b[7].Op0Reg is not (Arm64Register.INVALID or Arm64Register.X30)) return null;
            return new(new NativeCallPrototype("il2cpp_codegen_get_instance_field_data_pointer",
                NativeAbiType.Pointer, NativeAbiType.Pointer, NativeAbiType.Pointer), evidence.AsReadOnly(), NativeHelperKind.InstanceFieldAddress);
        }
        return null;
    }

    private static Arm64Register W(Arm64Register r) => Arm64Register.W0 + (r - Arm64Register.X0);
    private static bool Load(Arm64Instruction i, Arm64Mnemonic mnemonic, Arm64Register target, Arm64Register basis, long offset)
        => i.Mnemonic == mnemonic && i.Op0Reg == target && i.MemBase == basis && i.MemOffset == offset
            && i.MemIndexMode == Arm64MemoryIndexMode.Offset && i.MemAddendReg == Arm64Register.INVALID;
    private static bool Arithmetic(Arm64Instruction i, Arm64Mnemonic mnemonic, Arm64Register target, Arm64Register left,
        Arm64Register right, long? immediate) => i.Mnemonic == mnemonic && i.Op0Reg == target && i.Op1Reg == left
        && i.Op3Kind == Arm64OperandKind.None && i.FinalOpShiftType == Arm64ShiftType.NONE
        && i.FinalOpExtendType == Arm64ExtendType.NONE && (immediate.HasValue
            ? i.Op2Kind == Arm64OperandKind.Immediate && i.Op2Imm == immediate.Value
            : i.Op2Kind == Arm64OperandKind.Register && i.Op2Reg == right);
}
