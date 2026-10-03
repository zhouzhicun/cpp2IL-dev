using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

internal sealed record FieldFinallyProof(ulong Call, ulong NormalStore, ulong LandingPad, long Offset, int Bytes);

/// <summary>Recover a proven managed cleanup while retaining diagnostics for untranslated native bookkeeping.</summary>
internal static class Arm64FieldFinally
{
    internal static void Apply(MethodAnalysisContext method, MethodDefinition definition,
        Dictionary<Instruction, List<CilInstruction>> generated)
    {
        if (method.IsStatic || method.DeclaringType == null || method.DeclaringType.IsValueType
            || method.NativeUnwindIssue != null || method.NativeUnwindInfo is not { } frame
            || frame.End <= frame.Start || frame.End - frame.Start > 4096 || method.RawBytes.Length != (int)(frame.End - frame.Start)) return;
        var regions = frame.CallSites.Where(s => s.LandingPad != 0 && s.End > s.Start).ToArray();
        if (regions.Length != 3 || regions[0].End - regions[0].Start > 8
            || frame.End - regions[0].LandingPad != 17 * 4) return;
        var trace = Environment.GetEnvironmentVariable("CPP2IL_TRACE_FIELD_FINALLY") == "1";
        void Trace(string message) { if (trace) Logging.Logger.InfoNewline($"0x{method.UnderlyingPointer:X}: {message}", "FieldFinally"); }
        Trace("native candidate");
        var app = method.AppContext;
        string? Name(ulong at) => app.Binary.TryGetExportedFunctionName(at, out var name) ? name : Arm64ImportResolver.GetImportName(app, at);
        if (frame.Personality == null || frame.Personality.Issue != null
            || (Name(frame.Personality.Address) ?? app.Binary.GetImportNameForGotEntry(frame.Personality.IndirectSlot)) != "__gxx_personality_v0") return;
        List<Arm64Instruction> code;
        try { code = Disassembler.Disassemble(method.RawBytes.ToArray(), frame.Start, new(true, true, false)).ToList(); }
        catch { return; }
        var proof = Describe(code, frame, Name, (at, type) => Arm64ExceptionRethrowProof.Find(app, at, type) != null,
            at => Arm64ExceptionRuntimeProof.Find(app, at)?.Operation == NativeExceptionOperation.BeginCatchAndTerminate);
        Trace($"proof={proof}");
        if (proof == null) return;
        var calls = generated.Keys.Where(i => i.Address == proof.Call && i.IsCall).ToArray();
        if (calls.Length != 1) return;
        var call = calls[0];
        var stores = generated.Keys.Where(i => i.Address == proof.NormalStore && i.OpCode == OpCode.Move).ToArray();
        Trace($"calls={calls.Length}, stores={stores.Length}");
        if (call.Operands[0] is not MethodAnalysisContext callee || stores.Length != 1 || stores[0].Operands is not
                [FieldReference { Local.IsThis: true } field, Immediate value] || value.UnsignedValue != 0 || field.Field.IsStatic) return;
        var layout = TypeMemoryLayoutIndex.GetOrCreate(app).GetLayout(method.DeclaringType);
        var fields = layout.InstanceFields.Where(f => f.Offset == proof.Offset).ToArray();
        Trace($"fields={fields.Length}, size={(fields.Length == 1 ? fields[0].Size : null)}, identity={(fields.Length == 1 && ReferenceEquals(fields[0].Field, field.Field))}");
        if (fields.Length != 1 || !ReferenceEquals(fields[0].Field, field.Field) || fields[0].Size != proof.Bytes) return;
        var type = fields[0].FieldType;
        if (type.IsValueType && type.FullName is not ("System.Boolean" or "System.Byte" or "System.SByte"
                or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64")) return;
        var cleanup = generated[stores[0]];
        Trace($"call=[{string.Join(";", generated[call])}], cleanup=[{string.Join(";", cleanup)}]");
        if (cleanup.Count != 3 || cleanup[^1].OpCode != CilOpCodes.Stfld
            || cleanup[^1].Operand is not IFieldDescriptor descriptor || descriptor.FullName != field.Field.ToFieldDescriptor().FullName) return;
        var applied = CilCallFinally.TryApply(definition.CilMethodBody!, generated[call], cleanup.ToArray(),
                callee.IsStatic ? null : callee.DeclaringType?.ToTypeSignature(), copied =>
                    generated.Add(new Instruction(-1, OpCode.Nop) { Address = proof.LandingPad + 5 * 4 }, copied.Take(copied.Count - 1).ToList()));
        Trace($"CIL applied={applied}");
        if (applied)
            method.PutExtraData("NativeFieldFinallyProof", proof);
        // Keep NativeExceptionDiagnostics: foreign unwind and nested terminate paths are
        // not yet reconstructed by this managed-path proof. Do not count partial recovery as clean.
    }

    internal static FieldFinallyProof? Describe(IReadOnlyList<Arm64Instruction> code, ElfUnwindIndex.Frame frame,
        Func<ulong, string?> name, Func<ulong, ulong, bool> rethrow, Func<ulong, bool> isTerminate)
    {
        if (frame.ExceptionDataIssue != null || frame.ActionDataIssue != null || code.Count == 0
            || code[0].Address != frame.Start || (ulong)code.Count * 4 != frame.End - frame.Start
            || code.Where((i, n) => i.Address != frame.Start + (ulong)n * 4).Any()) return null;
        var regions = frame.CallSites.Where(s => s.LandingPad != 0 && s.End > s.Start).ToArray();
        if (regions.Length != 3) return null;
        var region = regions[0];
        if (!frame.ActionChains.TryGetValue(region.Action, out var chain) || chain.Count != 2
            || chain[0].TypeFilter != 1 || chain[0].TypeInfo is not > 0 || !chain[1].IsCleanup) return null;
        var padIndex = (int)((region.LandingPad - frame.Start) / 4);
        if (padIndex < 0 || padIndex + 17 != code.Count || region.End > region.LandingPad) return null;
        var h = code.Skip(padIndex).ToArray();
        var ex = h[3].Op0Reg; var owner = h[5].MemBase;
        var width = ClearWidth(h[5]);
        if (ex < Arm64Register.X19 || ex > Arm64Register.X28 || owner < Arm64Register.X19 || owner > Arm64Register.X28
            || ex == owner || width == 0 || h[5].MemOffset < 16
            || h[0].Mnemonic != Arm64Mnemonic.CMP || h[0].Op0Reg != Arm64Register.W1
            || h[0].Op1Kind != Arm64OperandKind.Immediate || h[0].Op1Imm != 1
            || h[1].Mnemonic != Arm64Mnemonic.B || h[1].MnemonicConditionCode != Arm64ConditionCode.NE || h[1].BranchTarget != h[9].Address
            || !Call(h[2], "__cxa_begin_catch", name)
            || h[3].Mnemonic != Arm64Mnemonic.LDR || h[3].MemBase != Arm64Register.X0 || h[3].MemOffset != 0
            || h[3].MemIndexMode != Arm64MemoryIndexMode.Offset || h[3].MemAddendReg != Arm64Register.INVALID
            || !Call(h[4], "__cxa_end_catch", name)
            || h[6].Mnemonic != Arm64Mnemonic.CBZ || h[6].Op0Reg != ex
            || !Move(h[7], Arm64Register.X0, ex) || h[8].Mnemonic != Arm64Mnemonic.BL
            || !rethrow(h[8].BranchTarget, chain[0].TypeInfo.Value)
            || !SameClear(h[5], h[9]) || !SameClear(h[5], h[11])
            || h[10].Mnemonic != Arm64Mnemonic.B || h[10].MnemonicConditionCode is not (Arm64ConditionCode.NONE or Arm64ConditionCode.AL)
            || h[10].BranchTarget != h[13].Address
            || h[12].Mnemonic != Arm64Mnemonic.CBNZ || h[12].Op0Reg != ex || Target(h[12]) != h[14].Address
            || h[13].Mnemonic != Arm64Mnemonic.BL || !Move(h[14], Arm64Register.X0, ex)
            || h[15].Mnemonic != Arm64Mnemonic.BL || h[15].BranchTarget != h[8].BranchTarget || h[16].Mnemonic != Arm64Mnemonic.BL
            || !isTerminate(h[16].BranchTarget)) return null;
        // All native regions are accounted for; the secondary entries remain diagnostic-only.
        if (regions[1].Action != 0 || regions[1].Start != h[4].Address || regions[1].End != h[5].Address
            || regions[1].LandingPad != h[11].Address || regions[2].Start != h[14].Address
            || regions[2].End != h[16].Address || regions[2].LandingPad != h[16].Address
            || !frame.ActionChains.TryGetValue(regions[2].Action, out var terminate) || terminate.Count != 1 || !terminate[0].IsCatchAll) return null;
        var main = code.Where(i => i.Address >= region.Start && i.Address < region.End).ToArray();
        if (main.Length is < 1 or > 2 || main[^1].Mnemonic is not (Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
            || main.Length == 2 && !Move(main[0], Arm64Register.X1, Arm64Register.X31)) return null;
        var normalIndex = (int)((region.End - frame.Start) / 4);
        if (normalIndex >= padIndex || !SameClear(code[normalIndex], h[5]) || Target(h[6]) != region.End + 4) return null;
        // No alternative normal entry may bypass the protected call and run its cleanup.
        if (code.Any(i => Branch(i) && Target(i) == region.End)) return null;
        var captures = code.Take(normalIndex).Where(i => Move(i, owner, Arm64Register.X0)).ToArray();
        if (captures.Length != 1) return null;
        var capture = captures[0]; var captureIndex = (int)((capture.Address - frame.Start) / 4);
        if (code.Take(normalIndex).Any(i => !KnownRegisterEffects(i))
            || code.Take(captureIndex).Any(i => Writes(i, Arm64Register.X0) || i.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
            || code.Skip(captureIndex + 1).Take(normalIndex - captureIndex - 1).Any(i => Writes(i, owner))
            || CanReachWithoutCapture(code, main[^1].Address, capture.Address)) return null;
        return new(main[^1].Address, region.End, region.LandingPad, h[5].MemOffset, width);
    }

    private static bool CanReachWithoutCapture(IReadOnlyList<Arm64Instruction> code, ulong target, ulong capture)
    {
        var todo = new Stack<ulong>(); var seen = new HashSet<ulong>(); todo.Push(code[0].Address);
        while (todo.Count != 0)
        {
            var at = todo.Pop(); if (at == capture || !seen.Add(at)) continue;
            if (at == target) return true;
            if (at < code[0].Address || at >= code[0].Address + (ulong)code.Count * 4 || (at & 3) != 0) continue;
            var i = code[(int)((at - code[0].Address) / 4)];
            if (i.Mnemonic == Arm64Mnemonic.BR) return true; // unknown edge cannot prove domination
            if (i.Mnemonic == Arm64Mnemonic.RET) continue;
            if (Branch(i)) todo.Push(Target(i));
            if (i.Mnemonic == Arm64Mnemonic.B && i.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL) continue;
            todo.Push(at + 4);
        }
        return false;
    }
    private static bool Branch(Arm64Instruction i) => i.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ;
    private static bool KnownRegisterEffects(Arm64Instruction i) => i.Mnemonic is
        Arm64Mnemonic.MOV or Arm64Mnemonic.LDR or Arm64Mnemonic.LDUR or Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH
        or Arm64Mnemonic.STR or Arm64Mnemonic.STUR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH
        or Arm64Mnemonic.STURB or Arm64Mnemonic.STURH or Arm64Mnemonic.STP or Arm64Mnemonic.LDP
        or Arm64Mnemonic.ADD or Arm64Mnemonic.SUB or Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST
        or Arm64Mnemonic.B or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ
        or Arm64Mnemonic.BL or Arm64Mnemonic.BLR or Arm64Mnemonic.ADRP or Arm64Mnemonic.ADR or Arm64Mnemonic.NOP;
    private static ulong Target(Arm64Instruction i) => i.Mnemonic switch
    {
        Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ => unchecked((ulong)((long)i.Address + i.Op1Imm)),
        Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ => unchecked((ulong)((long)i.Address + i.Op2Imm)),
        _ => i.BranchTarget
    };
    private static bool Writes(Arm64Instruction i, Arm64Register r)
    {
        var n = Arm64FunctionBoundaryProber.RegisterNumber(r);
        if (i.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex
            && Arm64FunctionBoundaryProber.RegisterNumber(i.MemBase) == n) return true;
        if (i.Mnemonic == Arm64Mnemonic.LDP && Arm64FunctionBoundaryProber.RegisterNumber(i.Op1Reg) == n) return true;
        return i.Op0Kind == Arm64OperandKind.Register && Arm64FunctionBoundaryProber.RegisterNumber(i.Op0Reg) == n
            && i.Mnemonic is not (Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.STP
                or Arm64Mnemonic.STUR or Arm64Mnemonic.STURB or Arm64Mnemonic.STURH or Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST);
    }
    private static int ClearWidth(Arm64Instruction i) => i.MemIndexMode != Arm64MemoryIndexMode.Offset || i.MemAddendReg != Arm64Register.INVALID ? 0
        : i.Mnemonic == Arm64Mnemonic.STRB && i.Op0Reg == Arm64Register.W31 ? 1
        : i.Mnemonic == Arm64Mnemonic.STRH && i.Op0Reg == Arm64Register.W31 ? 2
        : i.Mnemonic == Arm64Mnemonic.STR && i.Op0Reg == Arm64Register.W31 ? 4
        : i.Mnemonic == Arm64Mnemonic.STR && i.Op0Reg == Arm64Register.X31 ? 8 : 0;
    private static bool SameClear(Arm64Instruction a, Arm64Instruction b)
        => ClearWidth(a) != 0 && ClearWidth(a) == ClearWidth(b) && a.MemBase == b.MemBase && a.MemOffset == b.MemOffset;
    private static bool Move(Arm64Instruction i, Arm64Register to, Arm64Register from)
        => i.Mnemonic == Arm64Mnemonic.MOV && i.Op0Reg == to && i.Op1Kind == Arm64OperandKind.Register && i.Op1Reg == from;
    private static bool Call(Arm64Instruction i, string target, Func<ulong, string?> name)
        => i.Mnemonic == Arm64Mnemonic.BL && name(i.BranchTarget) == target;
}
