using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Utils;

internal sealed record TypedCatchProof(ulong TryStart, ulong HandlerStart, Arm64Register ExceptionRegister,
    TypeAnalysisContext CatchType, IReadOnlyDictionary<Arm64Register, Arm64Register> Captures,
    IReadOnlySet<ulong> TryAddresses, IReadOnlySet<ulong> HandlerAddresses, ulong ProtectedStart, ulong ProtectedEnd,
    bool ReturnOnly = false, CatchReturnKind ReturnKind = CatchReturnKind.Void);

internal enum CatchReturnKind { Unsupported, Void, Reference, Int32, Int64, Float32, Float64 }

/// <summary>
/// A typed managed catch, distinct from the native RTTI catch of Il2CppExceptionWrapper.
/// The first supported family has one catch, a void return, and immutable parameter
/// captures. Native foreign-unwind and termination remain separately diagnosed.
/// </summary>
internal static class Arm64TypedCatch
{
    internal static TypedCatchProof? Find(MethodAnalysisContext method)
        => Find(method, false);

    internal static TypedCatchProof? FindReturning(MethodAnalysisContext method)
        => Find(method, true);

    private static TypedCatchProof? Find(MethodAnalysisContext method, bool returnOnly)
    {
        var returnKind = ReturnKind(method.ReturnType);
        if ((!returnOnly && !method.IsVoid || returnOnly && returnKind == CatchReturnKind.Unsupported)
            || method.DeclaringType == null || method.NativeUnwindIssue != null
            || method.NativeUnwindInfo is not { } frame || frame.End <= frame.Start
            || frame.End - frame.Start > 4096 || method.RawBytes.Length != (int)(frame.End - frame.Start)
            || frame.CallSites.Count(s => s.LandingPad != 0 && s.End > s.Start) < 4
            || method.AppContext.Binary.is32Bit || !method.AppContext.Binary.IsLittleEndian
            || method.AppContext.InstructionSet is not InstructionSets.NewArmV8InstructionSet) return null;
        var app = method.AppContext; var prober = Arm64FunctionBoundaryProber.GetOrCreate(app);
        string? Name(ulong at) => app.Binary.TryGetExportedFunctionName(at, out var n) ? n : Arm64ImportResolver.GetImportName(app, at);
        if (frame.Personality is not { Issue: null } personality
            || (Name(personality.Address) ?? app.Binary.GetImportNameForGotEntry(personality.IndirectSlot)) != "__gxx_personality_v0") return null;
        // Follow only complete one-instruction B thunks. Register-adjusting wrappers
        // and heuristic symbol names cannot establish the argument order of this test.
        ulong Canonical(ulong at)
        {
            var seen = new HashSet<ulong>();
            for (var depth = 0; depth < 6 && seen.Add(at); depth++)
            {
                var b = prober.Probe(at);
                if (b.UnwindIssue != null || b.Unwind is not { } f || f.Start != at || f.End - at != 4) return at;
                if (!app.Binary.TryMapVirtualAddressToRaw(at, out var raw) || raw < 0 || raw > app.Binary.RawLength - 4) return 0;
                var word = BitConverter.ToUInt32(app.Binary.GetRawBinaryContent().Slice((int)raw, 4));
                if ((word & 0xfc000000) != 0x14000000) return at;
                at = unchecked((ulong)((long)at + ((long)((int)(word << 6) >> 6) << 2)));
            }
            return 0;
        }
        var exported = app.Binary.GetExportedFunctions().Where(p => p.Key == "il2cpp_class_is_assignable_from").Select(p => p.Value).ToArray();
        if (exported.Length != 1 || Canonical(exported[0]) == 0) return null;
        var assignable = Canonical(exported[0]); var keys = app.GetOrCreateKeyFunctionAddresses();
        var metadata = new[] { keys.il2cpp_codegen_initialize_runtime_metadata_inline }.Where(a => a != 0).ToHashSet();
        TypeAnalysisContext? TypeAt(ulong got)
        {
            var usage = MetadataResolver.ResolveGotIndirection(app.LibCpp2IlContext, got) ?? got;
            return MetadataResolver.ResolveUsageValue(app, usage) as TypeAnalysisContext;
        }
        try
        {
            return Describe(Disassembler.Disassemble(method.RawBytes.ToArray(), frame.Start, new(true, true, false)).ToList(), frame,
                Name, TypeAt, at => Canonical(at) == assignable, metadata.Contains, prober.IsNoReturnTarget,
                type => Arm64ExceptionRethrowProof.ReadTypeName(app, type) == "22Il2CppExceptionWrapper",
                at => Arm64ExceptionRuntimeProof.Find(app, at)?.Operation == NativeExceptionOperation.BeginCatchAndTerminate,
                at => Arm64ExceptionRuntimeProof.Find(app, at)?.Operation == NativeExceptionOperation.ResumeUnwind, returnOnly,
                Environment.GetEnvironmentVariable("CPP2IL_TRACE_RETURN_CATCH") == "1" ? message =>
                    Logging.Logger.InfoNewline($"0x{method.UnderlyingPointer:X}: {message}", "ReturnCatch") : null,
                at => BitConverter.ToUInt32(method.RawBytes.AsSpan().Slice((int)(at - frame.Start), 4)), returnKind);
        }
        catch (Exception error) when (error is ArgumentException or InvalidOperationException or OverflowException) { return null; }
    }

    private static CatchReturnKind ReturnKind(TypeAnalysisContext type) => type.Type switch
    {
        Il2CppTypeEnum.IL2CPP_TYPE_VOID => CatchReturnKind.Void,
        Il2CppTypeEnum.IL2CPP_TYPE_BOOLEAN or Il2CppTypeEnum.IL2CPP_TYPE_CHAR or
            Il2CppTypeEnum.IL2CPP_TYPE_I1 or Il2CppTypeEnum.IL2CPP_TYPE_U1 or
            Il2CppTypeEnum.IL2CPP_TYPE_I2 or Il2CppTypeEnum.IL2CPP_TYPE_U2 or
            Il2CppTypeEnum.IL2CPP_TYPE_I4 or Il2CppTypeEnum.IL2CPP_TYPE_U4 => CatchReturnKind.Int32,
        Il2CppTypeEnum.IL2CPP_TYPE_I8 or Il2CppTypeEnum.IL2CPP_TYPE_U8 => CatchReturnKind.Int64,
        Il2CppTypeEnum.IL2CPP_TYPE_R4 => CatchReturnKind.Float32,
        Il2CppTypeEnum.IL2CPP_TYPE_R8 => CatchReturnKind.Float64,
        Il2CppTypeEnum.IL2CPP_TYPE_STRING or Il2CppTypeEnum.IL2CPP_TYPE_OBJECT or
            Il2CppTypeEnum.IL2CPP_TYPE_CLASS or Il2CppTypeEnum.IL2CPP_TYPE_SZARRAY or Il2CppTypeEnum.IL2CPP_TYPE_ARRAY
            => CatchReturnKind.Reference,
        Il2CppTypeEnum.IL2CPP_TYPE_GENERICINST when !type.IsValueType => CatchReturnKind.Reference,
        _ => CatchReturnKind.Unsupported
    };

    internal static TypedCatchProof? Describe(IReadOnlyList<Arm64Instruction> code, ElfUnwindIndex.Frame frame,
        Func<ulong, string?> name, Func<ulong, TypeAnalysisContext?> typeAt, Func<ulong, bool> assignable,
        Func<ulong, bool> initializeType, Func<ulong, bool> noReturn, Func<ulong, bool> wrapper, Func<ulong, bool> terminate,
        Func<ulong, bool> resume, bool returnOnly = false, Action<string>? trace = null, Func<ulong, uint>? word = null,
        CatchReturnKind returnKind = CatchReturnKind.Void)
    {
        if (frame.ExceptionDataIssue != null || frame.ActionDataIssue != null || code.Count == 0
            || code[0].Address != frame.Start || (ulong)code.Count * 4 != frame.End - frame.Start
            || code.Where((i, n) => i.Address != frame.Start + (ulong)n * 4).Any()) return null;
        var sites = frame.CallSites.OrderBy(s => s.Start).ToArray();
        if (sites.Any(s => s.Start < frame.Start || s.End > frame.End || s.End <= s.Start)
            || sites.Zip(sites.Skip(1), (a, b) => a.End > b.Start).Any(overlap => overlap)) return null;
        var regions = sites.Where(s => s.LandingPad != 0).ToArray();
        // Adjacent call-site entries may use separate inert landing stubs for the
        // same catch. Follow their CFG edges; never infer equivalence from proximity.
        if (returnOnly && regions.Length >= 4)
        {
            var primaryCount = regions.Length - 3;
            var landing = FollowLanding(regions[0].LandingPad);
            if (landing == 0 || regions.Take(primaryCount).Any(s => s.Action != regions[0].Action
                    || FollowLanding(s.LandingPad) != landing)
                || regions.Take(primaryCount).Zip(regions.Skip(1).Take(primaryCount - 1), (a, b) => a.End != b.Start).Any(gap => gap)) return null;
            regions = [regions[0] with { End = regions[primaryCount - 1].End, LandingPad = landing }, ..regions.Skip(primaryCount)];
        }
        if (regions.Length != 4) return null;
        var primary = regions[0]; var pad = Index(primary.LandingPad);
        if (pad < 0 || pad + 15 >= code.Count || primary.End > primary.LandingPad
            || !frame.ActionChains.TryGetValue(primary.Action, out var actions) || actions.Count != 2
            || actions[0].TypeFilter != 1 || actions[0].TypeInfo is not { } rtti || !wrapper(rtti) || !actions[1].IsCleanup) return null;
        var h = code.Skip(pad).ToArray();
        var compare = h[0].Mnemonic == Arm64Mnemonic.CMP ? h[0] : h[1];
        var capture = h[0].Mnemonic == Arm64Mnemonic.CMP ? h[1] : h[0];
        var ex = capture.Op0Reg;
        trace?.Invoke("LSDA primary");
        if (ex is < Arm64Register.X19 or > Arm64Register.X28
            || compare.Mnemonic != Arm64Mnemonic.CMP || compare.Op0Reg != Arm64Register.W1 || compare.Op1Kind != Arm64OperandKind.Immediate || compare.Op1Imm != 1
            || !Move(capture, ex, Arm64Register.X0) || !Conditional(h[2], Arm64ConditionCode.NE)
            || !Move(h[3], Arm64Register.X0, ex) || !Call(h[4], "__cxa_begin_catch")
            || !Move(h[5], ex, Arm64Register.X0) || h[6].Mnemonic != Arm64Mnemonic.ADRP || h[6].Op0Reg != Arm64Register.X0
            || !Load(h[7], Arm64Register.X0, Arm64Register.X0, h[7].MemOffset)
            || h[8].Mnemonic != Arm64Mnemonic.BL || !initializeType(h[8].BranchTarget)
            || !Load(h[9], h[9].Op0Reg, ex) || h[9].Op0Reg is < Arm64Register.X0 or > Arm64Register.X18
            || !Load(h[10], Arm64Register.X1, h[9].Op0Reg)
            || h[11].Mnemonic != Arm64Mnemonic.BL || !assignable(h[11].BranchTarget)
            || h[12].Mnemonic != Arm64Mnemonic.TBZ || h[12].Op0Reg != Arm64Register.W0 || h[12].Op1Imm != 0
            || !returnOnly && (!Load(h[13], ex, ex) || !Call(h[14], "__cxa_end_catch"))) return null;
        var slot = unchecked((ulong)((long)(h[6].Address & ~0xfffUL) + h[6].Op1Imm + h[7].MemOffset));
        trace?.Invoke($"native type test: slot 0x{slot:X}");
        if (typeAt(slot) is not { } catchType || catchType.IsValueType
            || !IsException(catchType) && !(returnOnly && catchType.FullName == "System.Object")) return null;
        trace?.Invoke($"catch type: {catchType.FullName}");

        // The failed managed type test must rethrow the SAME exception pointer with
        // the same RTTI and a null destructor. It is not a second user catch body.
        var mismatch = Index(Target(h[12]));
        if (mismatch < pad + (returnOnly ? 13 : 15) || mismatch + 8 >= code.Count) return null;
        var m = code.Skip(mismatch).ToArray();
        if (m[0].Mnemonic != Arm64Mnemonic.MOV || m[0].Op0Reg != Arm64Register.W0 || m[0].Op1Kind != Arm64OperandKind.Immediate || m[0].Op1Imm != 8
            || !Call(m[1], "__cxa_allocate_exception") || !Load(m[2], m[2].Op0Reg, ex)
            || !Memory(m[3], Arm64Mnemonic.STR, m[2].Op0Reg, Arm64Register.X0, 0)
            || m[4].Mnemonic != Arm64Mnemonic.ADRP || m[4].Op0Reg != Arm64Register.X1
            || m[5].Mnemonic != Arm64Mnemonic.ADD || m[5].Op0Reg != Arm64Register.X1 || m[5].Op1Reg != Arm64Register.X1
            || m[5].Op2Kind != Arm64OperandKind.Immediate
            || unchecked((ulong)((long)(m[4].Address & ~0xfffUL) + m[4].Op1Imm + m[5].Op2Imm)) != rtti
            || !Move(m[6], Arm64Register.X2, Arm64Register.X31) || !Call(m[7], "__cxa_throw")) return null;
        trace?.Invoke("same-exception wrapper rethrow");
        var secondary = Index(regions[1].LandingPad); var foreign = Index(h[2].BranchTarget);
        if (secondary < mismatch + 8 || secondary + 5 != code.Count || foreign != secondary + 2
            || !Move(code[secondary], ex, Arm64Register.X0) || !Call(code[secondary + 1], "__cxa_end_catch")
            || !Move(code[foreign], Arm64Register.X0, ex) || code[foreign + 1].Mnemonic != Arm64Mnemonic.BL
            || !resume(code[foreign + 1].BranchTarget)
            || code[foreign + 2].Mnemonic != Arm64Mnemonic.BL || !terminate(code[foreign + 2].BranchTarget)
            || regions[1].Action != 0 || regions[1].Start != h[6].Address || regions[1].End != h[12].Address
            || regions[2].Action != 0 || regions[2].Start != m[4].Address || regions[2].End != m[7].Address + 4
            || regions[2].LandingPad != regions[1].LandingPad
            || regions[3].Start != code[secondary + 1].Address || regions[3].End != code[foreign].Address
            || regions[3].LandingPad != code[^1].Address
            || !frame.ActionChains.TryGetValue(regions[3].Action, out var term) || term.Count != 1 || !term[0].IsCatchAll) return null;

        if (returnOnly)
        {
            trace?.Invoke("native wrapper and rethrow");
            var visited = new HashSet<ulong>(); var queue = new Queue<ulong>(); queue.Enqueue(frame.Start);
            while (queue.TryDequeue(out var at))
            {
                if (!visited.Add(at)) continue;
                var n = Index(at); if (n < 0 || n >= pad) return null;
                var instruction = code[n];
                if (instruction.Mnemonic == Arm64Mnemonic.BR)
                {
                    // A restored-frame tail call exits normally; the frame proof below
                    // validates every restore and LR. A computed intra-body jump does not.
                    if (n == 0 || code[n - 1].MemBase != Arm64Register.X31
                        || code[n - 1].Mnemonic is not (Arm64Mnemonic.LDR or Arm64Mnemonic.LDP)) return null;
                    continue;
                }
                if (instruction.Mnemonic == Arm64Mnemonic.RET
                    || instruction.Mnemonic == Arm64Mnemonic.BL && noReturn(instruction.BranchTarget)) continue;
                if (instruction.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ)
                {
                    var target = Target(instruction);
                    if (instruction.Mnemonic == Arm64Mnemonic.B && instruction.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL)
                    { if (target >= frame.Start && target < frame.End) queue.Enqueue(target); continue; }
                    queue.Enqueue(target);
                }
                queue.Enqueue(at + 4);
            }
            var protectedCode = code.Where(i => i.Address >= primary.Start && i.Address < primary.End).ToArray();
            trace?.Invoke("normal CFG separate");
            if (protectedCode.Length == 0 || protectedCode[^1].Mnemonic is not (Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
                || protectedCode.Take(protectedCode.Length - 1).Any(i => i.Mnemonic is not (Arm64Mnemonic.NOP or Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
                    && (i.Mnemonic != Arm64Mnemonic.MOV || i.Op0Reg is not (>= Arm64Register.X0 and <= Arm64Register.X7 or >= Arm64Register.W0 and <= Arm64Register.W7)
                        || i.Op1Kind is not (Arm64OperandKind.Immediate or Arm64OperandKind.Register)))
                || !Arm64CatchReturnFrame.Prove(code, pad + 13, mismatch, pad,
                    at => name(at) == "__cxa_end_catch", word, returnKind, noReturn)) return null;
            return new(primary.Start, h[13].Address, ex, catchType, new Dictionary<Arm64Register, Arm64Register>(),
                protectedCode.Select(i => i.Address).ToHashSet(), code.Skip(pad + 13).Take(mismatch - pad - 13).Select(i => i.Address).ToHashSet(),
                primary.Start, primary.End, true, returnKind);
        }

        var captures = new Dictionary<Arm64Register, Arm64Register>(); var first = 0;
        // The analysis gate uses only a pre-try snapshot. No user operation is moved
        // outside the catch: this prefix consists solely of ABI saves and parameters.
        for (; first < pad; first++)
        {
            var i = code[first];
            if (i.Mnemonic is Arm64Mnemonic.STR or Arm64Mnemonic.STP && i.MemBase == Arm64Register.X31
                && i.MemAddendReg == Arm64Register.INVALID && i.MemOffset % 8 == 0
                && i.MemIndexMode is Arm64MemoryIndexMode.Offset or Arm64MemoryIndexMode.PreIndex
                && i.Op0Reg is >= Arm64Register.X19 and <= Arm64Register.X30
                && (i.Mnemonic != Arm64Mnemonic.STP || i.Op1Reg is >= Arm64Register.X19 and <= Arm64Register.X30)) continue;
            if (i.Mnemonic == Arm64Mnemonic.MOV && i.Op0Reg is >= Arm64Register.X19 and <= Arm64Register.X28
                && i.Op1Kind == Arm64OperandKind.Register && i.Op1Reg is >= Arm64Register.X0 and <= Arm64Register.X7
                && i.Op0Reg != ex && captures.TryAdd(i.Op0Reg, i.Op1Reg)) continue;
            break;
        }
        if (first == 0 || first >= pad || !Traverse(code[first].Address, false, out var normal)
            || !Traverse(h[15].Address, true, out var handler) || normal.Overlaps(handler)) return null;
        var preserved = Enumerable.Range((int)Arm64Register.X19, (int)Arm64Register.X29 - (int)Arm64Register.X19 + 1)
            .Select(r => (Arm64Register)r).ToArray();
        foreach (var i in code.Where(i => normal.Contains(i.Address)))
        {
            if (i.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR
                && (frame.CallSites.Count(s => i.Address >= s.Start && i.Address < s.End) != 1
                    || !(i.Address >= primary.Start && i.Address < primary.End))) return null;
            // This family seeds the handler solely from immutable pre-try state.
            // Check the entire preserved bank, not just successfully recognized
            // captures: a truncated/non-parameter capture ends prefix recognition
            // and must not become an apparently harmless write inside the try.
            // ABI restores are confined to return epilogues and never reach a protected call.
            if (preserved.Any(r => Writes(i, r)) && !ReturnEpilogue(Index(i.Address))) return null;
            // The exceptional entry is seeded with the pre-try SP. A writeback in
            // the protected body would invalidate that frame coordinate system.
            if (i.MemBase == Arm64Register.X31
                && i.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex
                && !ReturnEpilogue(Index(i.Address))) return null;
        }
        return new(code[first].Address, h[15].Address, ex, catchType, captures, normal, handler, primary.Start, primary.End);

        bool ReturnEpilogue(int start)
        {
            for (var n = start; n < pad; n++)
            {
                var i = code[n];
                if (i.Mnemonic == Arm64Mnemonic.RET) return i.Op0Reg is Arm64Register.INVALID or Arm64Register.X30;
                if (i.Mnemonic is not (Arm64Mnemonic.LDR or Arm64Mnemonic.LDP)
                    || i.MemBase != Arm64Register.X31 || i.MemAddendReg != Arm64Register.INVALID
                    || i.Op0Reg is < Arm64Register.X19 or > Arm64Register.X30
                    || i.Mnemonic == Arm64Mnemonic.LDP && i.Op1Reg is < Arm64Register.X19 or > Arm64Register.X30) return false;
            }
            return false;
        }

        bool Traverse(ulong start, bool isHandler, out HashSet<ulong> reached)
        {
            reached = []; var pending = new Stack<ulong>(); pending.Push(start);
            while (pending.TryPop(out var at))
            {
                var n = Index(at); if (n < 0 || n >= code.Count) return false;
                if (!reached.Add(at)) continue;
                if (isHandler ? n < pad + 15 || n >= secondary || n >= mismatch && n < mismatch + 8 : n >= pad) return false;
                var i = code[n];
                // Unknown instructions may implicitly change a capture or SP. This
                // bounded first family only admits explicitly modelled effects.
                if (!isHandler && i.Mnemonic is not (Arm64Mnemonic.RET or Arm64Mnemonic.BL or Arm64Mnemonic.BLR
                    or Arm64Mnemonic.B or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ
                    or Arm64Mnemonic.LDR or Arm64Mnemonic.LDP or Arm64Mnemonic.MOV or Arm64Mnemonic.NOP)) return false;
                if (i.Mnemonic == Arm64Mnemonic.RET)
                { if (i.Op0Reg is not (Arm64Register.INVALID or Arm64Register.X30)) return false; continue; }
                if (isHandler && i.Mnemonic == Arm64Mnemonic.BL
                    && (name(i.BranchTarget) is "__cxa_begin_catch" or "__cxa_end_catch" or "__cxa_rethrow"
                        or "__cxa_throw" or "_Unwind_Resume" or "_ZSt9terminatev" || terminate(i.BranchTarget))) return false;
                if (i.Mnemonic == Arm64Mnemonic.BR) { if (!isHandler) return false; continue; }
                if (i.Mnemonic == Arm64Mnemonic.BL && noReturn(i.BranchTarget)) continue;
                if (i.Mnemonic == Arm64Mnemonic.B && i.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL)
                { pending.Push(i.BranchTarget); continue; }
                if (i.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ)
                    pending.Push(Target(i));
                pending.Push(at + 4);
            }
            return reached.Count != 0;
        }
        int Index(ulong at) => at >= frame.Start && at < frame.End && (at - frame.Start) % 4 == 0 ? (int)((at - frame.Start) / 4) : -1;
        ulong FollowLanding(ulong at)
        {
            var seen = new HashSet<ulong>();
            while (seen.Add(at))
            {
                var n = Index(at); if (n < 0) return 0;
                var i = code[n];
                if (i.Mnemonic != Arm64Mnemonic.B || i.MnemonicConditionCode is not (Arm64ConditionCode.NONE or Arm64ConditionCode.AL)) return at;
                at = i.BranchTarget;
            }
            return 0;
        }
        bool Call(Arm64Instruction i, string target) => i.Mnemonic == Arm64Mnemonic.BL && name(i.BranchTarget) == target;
    }

    private static bool IsException(TypeAnalysisContext type)
    {
        var seen = new HashSet<TypeAnalysisContext>();
        for (var t = type; t != null && seen.Add(t); t = t.BaseType) if (t.FullName == "System.Exception") return true;
        return false;
    }
    private static bool Move(Arm64Instruction i, Arm64Register to, Arm64Register from)
        => i.Mnemonic == Arm64Mnemonic.MOV && i.Op0Reg == to && i.Op1Kind == Arm64OperandKind.Register && i.Op1Reg == from;
    private static bool Conditional(Arm64Instruction i, Arm64ConditionCode condition) => i.Mnemonic == Arm64Mnemonic.B && i.MnemonicConditionCode == condition;
    private static bool Memory(Arm64Instruction i, Arm64Mnemonic op, Arm64Register value, Arm64Register basis, long offset)
        => i.Mnemonic == op && i.Op0Reg == value && i.MemBase == basis && i.MemOffset == offset
            && i.MemAddendReg == Arm64Register.INVALID && i.MemIndexMode == Arm64MemoryIndexMode.Offset;
    private static bool Load(Arm64Instruction i, Arm64Register value, Arm64Register basis, long offset = 0)
        => value is >= Arm64Register.X0 and <= Arm64Register.X30 && Memory(i, Arm64Mnemonic.LDR, value, basis, offset);
    private static bool Writes(Arm64Instruction i, Arm64Register r)
        => (Arm64FunctionBoundaryProber.RegisterNumber(i.Op0Reg) == Arm64FunctionBoundaryProber.RegisterNumber(r)
            && i.Mnemonic is not (Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST or Arm64Mnemonic.STR
                or Arm64Mnemonic.STP or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ
                or Arm64Mnemonic.BR or Arm64Mnemonic.BLR or Arm64Mnemonic.RET))
            || i.Mnemonic == Arm64Mnemonic.LDP
                && Arm64FunctionBoundaryProber.RegisterNumber(i.Op1Reg) == Arm64FunctionBoundaryProber.RegisterNumber(r)
            || i.MemIndexMode != Arm64MemoryIndexMode.Offset && i.MemBase != Arm64Register.INVALID
                && Arm64FunctionBoundaryProber.RegisterNumber(i.MemBase) == Arm64FunctionBoundaryProber.RegisterNumber(r);
    private static ulong Target(Arm64Instruction i) => i.Mnemonic switch
    {
        Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ => unchecked((ulong)((long)i.Address + i.Op1Imm)),
        Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ => unchecked((ulong)((long)i.Address + i.Op2Imm)),
        _ => i.BranchTarget
    };
}
