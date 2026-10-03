using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.InstructionSets;

/// <summary>Whether an incoming integer argument is observed, survives a call, or is killed on every path.</summary>
internal static class Arm64IncomingRegisterUse
{
    internal enum Effect { Unknown, UnreadPreserved, UnreadKilled }
    internal sealed record FunctionBody(IReadOnlyList<Arm64Instruction> Instructions,
        Func<int, int, IReadOnlyList<ulong>?>? JumpTargets = null);
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<(ulong, int), Effect>> Cache = new();

    internal static bool IsUnused(MethodAnalysisContext method, int register)
    {
        if (register is < 0 or > 7 || method.AppContext.InstructionSet is not NewArmV8InstructionSet
            || method.RawBytes.Length == 0 || method.AppContext.InstructionSet.CallingConventionResolver is not Arm64CallingConventionResolver convention)
            return false;
        var cache = Cache.GetValue(method.AppContext, _ => new());
        Action<ulong, string>? trace = Environment.GetEnvironmentVariable("CPP2IL_TRACE_ARGUMENT_USE") == $"0x{method.UnderlyingPointer:X}"
            ? (address, reason) => Logger.Verbose($"X{register} root=0x{method.UnderlyingPointer:X} at=0x{address:X}: {reason}\n", "ArgumentUse") : null;
        FunctionBody? Load(ulong address)
        {
            var binary = method.AppContext.Binary;
            if (!binary.TryMapVirtualAddressToRaw(address, out var raw) || raw < 0) return null;
            var prober = Arm64FunctionBoundaryProber.GetOrCreate(method.AppContext);
            var end = prober.GetFunctionEndAddress(address);
            var content = binary.GetRawBinaryContent();
            if (end <= address || end - address > 16384 || raw > content.Length - (long)(end - address)) return null;
            var body = Disassembler.Disassemble(content.Slice((int)raw, (int)(end - address)), address,
                new Disassembler.Options(true, true, false)).ToList();
            return new(body, (entry, index) =>
            {
                // Only the instructions actually reached by fallthrough can supply this guard's
                // definitions. Every taken edge starts another fragment and re-proves its own BR.
                // Thus unrelated code in an overestimated native range cannot invalidate the proof,
                // while an edge into the middle of the guard cannot borrow skipped definitions.
                var fragment = body.GetRange(entry, index - entry + 1);
                var resolved = prober.TryResolveJumpTable(fragment, fragment.Count - 1, address, end, out var table);
                trace?.Invoke(body[index].Address, $"table summary range=0x{address:X}..0x{end:X} entry=0x{body[entry].Address:X} resolved={resolved} exact={resolved && table.HasExactBounds}");
                return resolved && table.HasExactBounds ? table.Targets : null;
            });
        }

        // Cross-query reuse is only for a complete root query. Reusing a shallow helper proof
        // inside a bounded deep query would make results depend on parallel cache warm-up order.
        if (!cache.TryGetValue((method.UnderlyingPointer, register), out var effect))
        {
            effect = AnalyzeGraph(method.UnderlyingPointer, register, Load, address =>
            {
                if (Arm64ImportResolver.GetImportName(method.AppContext, address) is not { } import) return null;
                var imported = ImportedEffect(NativeCallPrototype.Find(import), register);
                trace?.Invoke(address, $"import {import}: {imported}");
                return imported;
            }, trace);
            if (effect != Effect.Unknown) cache.TryAdd((method.UnderlyingPointer, register), effect);
        }
        if (effect == Effect.Unknown) return false;
        // RET itself preserves registers. At the managed boundary a return lane is an observable read.
        var isReturnLane = !method.IsVoid && convention.NativeBodyReturnBuffer(method) == null
            && (register == 0 && convention.ReturnRegister(method).Name == "X0"
                || register == 1 && (convention.ReturnsInRegisterPair(method) || convention.MayReturnInRegisterPair(method)));
        return effect == Effect.UnreadKilled || !isReturnLane;
    }

    internal static Effect AnalyzeGraph(ulong root, int register, Func<ulong, FunctionBody?> load,
        Func<ulong, Effect?>? knownEffects = null, Action<ulong, string>? trace = null)
    {
        var active = new HashSet<ulong>();
        var bodies = new Dictionary<ulong, FunctionBody?>();
        var independentProofs = new Dictionary<(ulong, int), Effect>();
        var visited = 0;
        var recursiveEdges = 0;
        Effect Visit(ulong address)
        {
            // Coinductive safety hypothesis: a recursive edge has not observed the input,
            // but may still preserve it. Never assume an overwrite or skip the continuation.
            // Every active body must finish its proof before the root result is published.
            if (active.Contains(address)) { recursiveEdges++; return Effect.UnreadPreserved; }
            if (active.Count >= 12 || ++visited > 256) return Effect.Unknown;
            active.Add(address);
            try
            {
                var key = (address, active.Count);
                if (independentProofs.TryGetValue(key, out var known)) return known;
                if (knownEffects?.Invoke(address) is { } imported) return imported;
                if (!bodies.TryGetValue(address, out var body)) bodies[address] = body = load(address);
                if (body == null) return Effect.Unknown;
                var before = recursiveEdges;
                var result = Analyze(body.Instructions, register, Visit, body.JumpTargets, trace);
                trace?.Invoke(address, result.ToString());
                // A result depending on an active ancestor is provisional. It must not be
                // reused in another call context before that ancestor's proof is complete.
                if (result != Effect.Unknown && before == recursiveEdges) independentProofs.TryAdd(key, result);
                return result;
            }
            finally { active.Remove(address); }
        }
        return Visit(root);
    }

    internal static Effect ImportedEffect(NativeCallPrototype? prototype, int register)
    {
        // Only an actual ELF import/PLT resolution may use these fixed-arity ABI contracts.
        // Extra caller-saved registers may survive: do not invent a kill just because a call occurred.
        if (prototype == null || register is < 0 or > 7 || register < prototype.Parameters.Length
            || prototype.Parameters.Any(p => p is not (NativeAbiType.Pointer or NativeAbiType.Int32 or NativeAbiType.Int64 or NativeAbiType.Size)))
            return Effect.Unknown;
        return register == 0 && prototype.Result != NativeAbiType.Void ? Effect.UnreadKilled : Effect.UnreadPreserved;
    }

    internal static Effect Analyze(IReadOnlyList<Arm64Instruction> instructions, int register,
        Func<ulong, Effect>? callees = null, Func<int, int, IReadOnlyList<ulong>?>? jumpTargets = null, Action<ulong, string>? trace = null)
    {
        if (register is < 0 or > 7 || instructions.Count == 0) return Effect.Unknown;
        var locations = instructions.Select((instruction, index) => (instruction.Address, index)).ToDictionary(p => p.Address, p => p.index);
        var visited = new HashSet<(int At, int Entry)>();
        var pending = new Stack<(int At, int Entry)>(); pending.Push((0, 0));
        var preserved = false;
        bool IsTracked(Arm64Register value) => value == Arm64Register.X0 + register || value == Arm64Register.W0 + register;
        bool Transfer(ulong target)
        {
            if (locations.TryGetValue(target, out var destination)) { pending.Push((destination, destination)); return true; }
            var effect = callees?.Invoke(target) ?? Effect.Unknown;
            preserved |= effect == Effect.UnreadPreserved;
            return effect != Effect.Unknown;
        }
        while (pending.TryPop(out var position))
        {
            var (at, entry) = position;
            if (at < 0 || at >= instructions.Count) return Effect.Unknown;
            if (!visited.Add(position)) continue;
            if (visited.Count > 16384) return Effect.Unknown;
            var i = instructions[at];
            if (i.Mnemonic == Arm64Mnemonic.BL)
            {
                var effect = callees?.Invoke(i.BranchTarget) ?? Effect.Unknown;
                if (effect == Effect.Unknown) return Effect.Unknown;
                if (effect == Effect.UnreadPreserved) pending.Push((at + 1, entry));
                continue;
            }
            if (i.Mnemonic == Arm64Mnemonic.RET)
            {
                if (IsTracked(i.Op0Reg)) return Effect.Unknown;
                preserved = true;
                continue;
            }
            if (i.Mnemonic == Arm64Mnemonic.BR)
            {
                if (IsTracked(i.Op0Reg) || jumpTargets?.Invoke(entry, at) is not { Count: > 0 } targets)
                { trace?.Invoke(i.Address, "indirect target reads input or lacks exact bounds"); return Effect.Unknown; }
                foreach (var target in targets) if (!Transfer(target)) return Effect.Unknown;
                continue;
            }
            if (i.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.BC or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ)
            {
                if (i.Mnemonic is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ && IsTracked(i.Op0Reg)) return Effect.Unknown;
                var target = i.Mnemonic switch
                {
                    Arm64Mnemonic.B => i.BranchTarget,
                    Arm64Mnemonic.BC => i.Op0PcRelImm,
                    Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ => (ulong)((long)i.Address + i.Op1Imm),
                    _ => (ulong)((long)i.Address + i.Op2Imm),
                };
                if (!Transfer(target)) return Effect.Unknown;
                if (i.Mnemonic != Arm64Mnemonic.B || !Arm64FunctionBoundaryProber.IsUnconditional(i)) pending.Push((at + 1, entry));
                continue;
            }
            var writesFirst = i.Mnemonic is Arm64Mnemonic.ADD or Arm64Mnemonic.SUB or Arm64Mnemonic.ADDS or Arm64Mnemonic.SUBS
                or Arm64Mnemonic.MOV or Arm64Mnemonic.MOVZ or Arm64Mnemonic.MOVN or Arm64Mnemonic.MOVK
                or Arm64Mnemonic.MVN or Arm64Mnemonic.NEG or Arm64Mnemonic.ADR or Arm64Mnemonic.ADRP
                or Arm64Mnemonic.LDR or Arm64Mnemonic.LDUR or Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH or Arm64Mnemonic.LDRSB
                or Arm64Mnemonic.LDRSH or Arm64Mnemonic.LDRSW or Arm64Mnemonic.LDP or Arm64Mnemonic.LDNP or Arm64Mnemonic.LDPSW
                or Arm64Mnemonic.LDAR or Arm64Mnemonic.LDARB or Arm64Mnemonic.LDARH or Arm64Mnemonic.LDAXR or Arm64Mnemonic.LDXR
                or Arm64Mnemonic.STLXR or Arm64Mnemonic.STXR
                or Arm64Mnemonic.AND or Arm64Mnemonic.ANDS or Arm64Mnemonic.ORR or Arm64Mnemonic.ORN
                or Arm64Mnemonic.EOR or Arm64Mnemonic.EON or Arm64Mnemonic.BIC
                or Arm64Mnemonic.LSL or Arm64Mnemonic.LSR or Arm64Mnemonic.ASR or Arm64Mnemonic.SXTW
                or Arm64Mnemonic.UBFX or Arm64Mnemonic.SBFX or Arm64Mnemonic.UXTB or Arm64Mnemonic.UXTH or Arm64Mnemonic.SXTB or Arm64Mnemonic.SXTH
                or Arm64Mnemonic.MUL or Arm64Mnemonic.UMULH or Arm64Mnemonic.SMULH
                or Arm64Mnemonic.MADD or Arm64Mnemonic.MSUB or Arm64Mnemonic.UDIV or Arm64Mnemonic.SDIV
                or Arm64Mnemonic.CSET or Arm64Mnemonic.CSETM or Arm64Mnemonic.CSEL or Arm64Mnemonic.CSINC or Arm64Mnemonic.CSINV or Arm64Mnemonic.CSNEG
                or Arm64Mnemonic.MOVI or Arm64Mnemonic.FMOV or Arm64Mnemonic.FMIN or Arm64Mnemonic.FMUL
                or Arm64Mnemonic.FCSEL or Arm64Mnemonic.FCVT;
            var writesSecond = i.Mnemonic is Arm64Mnemonic.LDP or Arm64Mnemonic.LDNP or Arm64Mnemonic.LDPSW;
            if (!writesFirst && i.Mnemonic is not (Arm64Mnemonic.NOP or Arm64Mnemonic.STP or Arm64Mnemonic.STNP or Arm64Mnemonic.STR or Arm64Mnemonic.STUR
                or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST or Arm64Mnemonic.FCMP
                or Arm64Mnemonic.DMB or Arm64Mnemonic.DSB or Arm64Mnemonic.ISB or Arm64Mnemonic.CLREX))
            { trace?.Invoke(i.Address, $"unsupported instruction {i.Mnemonic}"); return Effect.Unknown; }
            if (IsTracked(i.MemBase) || IsTracked(i.MemAddendReg)
                || !writesSecond && i.Op1Kind == Arm64OperandKind.Register && IsTracked(i.Op1Reg)
                || i.Op2Kind == Arm64OperandKind.Register && IsTracked(i.Op2Reg)
                || i.Op3Kind == Arm64OperandKind.Register && IsTracked(i.Op3Reg))
            { trace?.Invoke(i.Address, "incoming register read"); return Effect.Unknown; }
            if (i.Op0Kind == Arm64OperandKind.Register && IsTracked(i.Op0Reg))
            {
                if (!writesFirst || i.Mnemonic == Arm64Mnemonic.MOVK) return Effect.Unknown;
                continue;
            }
            if (writesSecond && IsTracked(i.Op1Reg)) continue;
            pending.Push((at + 1, entry));
        }
        return preserved ? Effect.UnreadPreserved : Effect.UnreadKilled;
    }
}
