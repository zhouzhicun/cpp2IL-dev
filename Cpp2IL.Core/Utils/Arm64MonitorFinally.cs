using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

internal sealed record MonitorFinallyProof(ulong Enter, ulong Cleanup, ulong Exit, ulong Continuation,
    ulong LandingPad, long LockTakenSlot, long ObjectAddressSlot)
{
    internal bool CompleteNativeContract { get; init; }
}

/// <summary>Recover the managed lock cleanup from its LSDA path and shared native cleanup block.</summary>
internal static partial class Arm64MonitorFinally
{
    internal static bool Apply(MethodAnalysisContext method, MethodDefinition definition,
        Dictionary<Instruction, List<CilInstruction>> generated)
    {
        // Most methods have no monitor calls; do not disassemble their native bodies again.
        var enters = generated.Keys.Where(i => i.IsCall && i.Operands[0] is MethodAnalysisContext m && Monitor(m, true)).ToArray();
        if (enters.Length != 1 || method.NativeUnwindIssue != null || method.NativeUnwindInfo is not { } frame
            || frame.End <= frame.Start || frame.End - frame.Start > 16384
            || method.RawBytes.Length != (int)(frame.End - frame.Start) || definition.CilMethodBody == null) return false;
        var app = method.AppContext;
        var trace = Environment.GetEnvironmentVariable("CPP2IL_TRACE_MONITOR_FINALLY") == "1";
        void Trace(string text) { if (trace) Logging.Logger.InfoNewline($"0x{method.UnderlyingPointer:X}: {text}", "MonitorFinally"); }
        string? Name(ulong at) => app.Binary.TryGetExportedFunctionName(at, out var n) ? n : Arm64ImportResolver.GetImportName(app, at);
        if (frame.Personality is not { Issue: null } personality
            || (Name(personality.Address) ?? app.Binary.GetImportNameForGotEntry(personality.IndirectSlot)) != "__gxx_personality_v0") return false;
        List<Arm64Instruction> code;
        try { code = Disassembler.Disassemble(method.RawBytes.ToArray(), frame.Start, new(true, true, false)).ToList(); }
        catch { return false; }
        bool IsMonitor(ulong at, bool enter) => app.MethodsByAddress.TryGetValue(at, out var methods)
            && methods.Count != 0 && methods.All(m => Monitor(m, enter));
        var proof = Describe(code, frame, Name, IsMonitor,
            (at, type) => Arm64ExceptionRethrowProof.Find(app, at, type) != null,
            at => Arm64FunctionBoundaryProber.GetOrCreate(app).IsNoReturnTarget(at), trace ? Trace : null)
            ?? DescribeDirect(code,frame,Name,IsMonitor,
                (at,type)=>Arm64ExceptionRethrowProof.Find(app,at,type)!=null,
                at=>Arm64ExceptionRuntimeProof.Find(app,at)?.Operation==NativeExceptionOperation.ResumeUnwind,
                at=>Arm64ExceptionRuntimeProof.Find(app,at)?.Operation==NativeExceptionOperation.BeginCatchAndTerminate,
                at=>Arm64FunctionBoundaryProber.GetOrCreate(app).IsNoReturnTarget(at),
                at=>BitConverter.ToUInt32(method.RawBytes.AsSpan().Slice((int)(at-frame.Start),4)));
        Trace($"native proof: {proof}");
        if (proof == null || enters[0].Address != proof.Enter) return false;
        return TryApplyManaged(method, definition, generated, proof, trace ? Trace : null) && proof.CompleteNativeContract;
    }

    // Native exception ownership is proved by Describe before reaching this stage. Kept
    // separate so the saved-reference and actual CLR finally behavior can be tested together.
    internal static bool TryApplyManaged(MethodAnalysisContext method, MethodDefinition definition,
        Dictionary<Instruction, List<CilInstruction>> generated, MonitorFinallyProof proof, Action<string>? trace = null)
    {
        if (definition.CilMethodBody == null || method.ControlFlowGraph == null) return false;
        var enters = generated.Keys.Where(i => i.IsCall && i.Operands[0] is MethodAnalysisContext m && Monitor(m, true)).ToArray();
        if (enters.Length != 1 || enters[0].Address != proof.Enter) return false;
        var exit = generated.Keys.Where(i => i.Address == proof.Exit && i.IsCall
            && i.Operands[0] is MethodAnalysisContext m && Monitor(m, false)).ToArray();
        var cleanup = generated.Where(p => p.Key.Address == proof.Cleanup && p.Value.Count != 0).ToArray();
        var continuation = generated.Where(p => p.Key.Address == proof.Continuation && p.Key.OpCode == OpCode.Return && p.Value.Count != 0).ToArray();
        if (exit.Length != 1 || cleanup.Length != 1 || continuation.Length != 1 || generated[enters[0]].Count == 0) return false;
        trace?.Invoke("unique emission groups");
        // The shared native cleanup rematerializes the flag address differently on the
        // exceptional edge. Do not use a temporary that is only assigned on success.
        var enter = enters[0];
        if (enter.Operands is not [_, var owner, AddressOf { Target: LocalVariable flag }]
            || flag.Type?.FullName != "System.Boolean"
            || cleanup[0].Key.Operands is not [LocalVariable, LocalVariable readFlag] || !ReferenceEquals(readFlag, flag)
            || exit[0].Operands is not [_, LocalVariable captured]) return false;
        var graph = method.ControlFlowGraph!;
        var block = graph.Blocks.SingleOrDefault(b => b.Instructions.Contains(enter));
        if (block == null) return false;
        var prefix = block.Instructions.TakeWhile(i => !ReferenceEquals(i, enter)).ToArray();
        var capture = prefix.LastOrDefault(i => ReferenceEquals(i.Destination, captured));
        var initialize = prefix.LastOrDefault(i => ReferenceEquals(i.Destination, flag));
        if (initialize is not { OpCode: OpCode.Move, Operands: [_, Immediate initial] } || initial.UnsignedValue > 1
            || graph.Instructions.Count(i => ReferenceEquals(i.Destination, flag)) != 1
            || graph.Instructions.Any(i => !ReferenceEquals(i, enter) && i.Operands.Any(o => o is AddressOf { Target: LocalVariable l }
                && ReferenceEquals(l, flag)))) return false;
        if (capture is { OpCode: OpCode.Move, Operands: [_, var value] } && (SameValue(value, owner) || ReferenceEquals(owner,captured))
            && graph.Instructions.Count(i => ReferenceEquals(i.Destination, captured)) == 1
            && !graph.Instructions.Any(i => i.Operands.Any(o => o is AddressOf { Target: LocalVariable l }
                && ReferenceEquals(l, captured))))
        {
            // Preserve the original direct, uniquely captured receiver case.
        }
        else
        {
            // A cleanup-only reload is not available at Enter.
            if (proof.CompleteNativeContract) return false;
            var saved = PrivateFrameReferenceProof.Find(method, enter, cleanup[0].Key, exit[0], captured,
                new PrivateFrameAddressUse(enter, flag, 1));
            if (saved == null || !SameCapturedOwner(method, saved.Capture, owner, enter))
                return false;
            trace?.Invoke($"private saved receiver: {saved.Storage}");
            // Keep the cleanup's complete reference reload chain. Its inputs are proved
            // initialized before Enter or on every path from the cleanup entry. Replacing
            // them with a protected-body temporary would be invalid on an exceptional edge.
        }
        trace?.Invoke("cleanup input proof");
        // Native direct-lock proof establishes that Enter and Exit consume the
        // same captured register. Do not re-read a mutable static field for Enter
        // after coalescing has expanded its owner expression.
        CilInstruction? receiverLoad=null;
        if(proof.CompleteNativeContract)
        {
            var enterCode=generated[enter];var exitCode=generated[exit[0]];
            if(enterCode.Count!=3 || exitCode.Count!=2
                || enterCode[0].OpCode.Code is not (CilCode.Ldloc or CilCode.Ldloc_S or CilCode.Ldsfld)
                || exitCode[0].OpCode.Code is not (CilCode.Ldloc or CilCode.Ldloc_S))return false;
            receiverLoad=exitCode[0];
        }
        var applied = CilRegionFinally.TryApply(definition.CilMethodBody, generated[enters[0]][0], cleanup[0].Value[0], continuation[0].Value[0]);
        trace?.Invoke($"CIL applied: {applied}");
        if (applied)
        {
            if(receiverLoad!=null)
            {generated[enter][0].OpCode=receiverLoad.OpCode;generated[enter][0].Operand=receiverLoad.Operand;}
            method.PutExtraData("NativeMonitorFinallyProof", proof);
        }
        // This restores the verified managed path. Foreign unwinding through the native
        // cleanup helper and its terminate region still requires a separate proof; keep
        // NativeExceptionDiagnostics until the entire native exception contract is covered.
        return applied;
    }

    private static bool SameCapturedOwner(MethodAnalysisContext method, Instruction capture, IOperand owner, Instruction enter)
    {
        var context = new MatchContext(method);
        if (capture.Operands[1] is FieldReference a && owner is FieldReference b)
            return ReferenceEquals(a.Field, b.Field) && a.Offset == b.Offset
                && (a.Field.IsStatic || context.SameValue(a.Local, capture, b.Local, enter))
                // The capture itself writes its private stack cell, not the source field.
                // Every intervening memory effect still invalidates the second field read.
                && context.MemoryUnchangedAfter(capture, enter);
        return context.SameValue(capture.Operands[1], capture, owner, enter);
    }

    private static bool SameValue(IOperand a, IOperand b) => ReferenceEquals(a, b)
        || a is FieldReference f && b is FieldReference g && ReferenceEquals(f.Field, g.Field)
            && ReferenceEquals(f.Local, g.Local) && f.Offset == g.Offset;

    private static bool Monitor(MethodAnalysisContext method, bool enter)
        => method.IsStatic && method.DeclaringType?.FullName == "System.Threading.Monitor"
            && method.Name == (enter ? "Enter" : "Exit") && method.ReturnType.FullName == "System.Void"
            && method.Parameters.Count == (enter ? 2 : 1)
            && method.Parameters[0].ParameterType.FullName == "System.Object"
            && (!enter || method.Parameters[1].ParameterType.FullName == "System.Boolean&");

    internal static MonitorFinallyProof? Describe(IReadOnlyList<Arm64Instruction> code, ElfUnwindIndex.Frame frame,
        Func<ulong, string?> name, Func<ulong, bool, bool> monitor, Func<ulong, ulong, bool> rethrow,
        Func<ulong, bool>? noReturn = null, Action<string>? trace = null)
    {
        if (frame.ExceptionDataIssue != null || frame.ActionDataIssue != null || code.Count == 0
            || code[0].Address != frame.Start || (ulong)code.Count * 4 != frame.End - frame.Start
            || code.Where((i, n) => i.Address != frame.Start + (ulong)n * 4).Any()) return null;
        var regions = frame.CallSites.Where(s => s.LandingPad != 0 && s.End > s.Start).ToArray();
        if (regions.Length < 3) return null;
        var firstPad = regions.Min(s => s.LandingPad);
        var primary = regions.Where(s => s.End <= firstPad).ToArray();
        if (primary.Length == 0) return null;
        ulong type = 0, common = 0;
        foreach (var region in primary)
        {
            if (!frame.ActionChains.TryGetValue(region.Action, out var chain) || chain.Count != 2
                || chain[0].TypeFilter != 1 || chain[0].TypeInfo is not > 0 || !chain[1].IsCleanup
                || type != 0 && type != chain[0].TypeInfo) return null;
            type = chain[0].TypeInfo.Value;
            var at = region.LandingPad; var visited = new HashSet<ulong>();
            while (At(at) is { } branch && Unconditional(branch) && visited.Add(at)) at = branch.BranchTarget;
            if (common != 0 && at != common) return null;
            common = at;
        }
        if (common < firstPad || common >= frame.End || frame.End - common != 16 * 4) return null;
        trace?.Invoke("common landing pad");
        var h = code.Skip((int)((common - frame.Start) / 4)).ToArray();
        var exception = h[0].Op0Reg;
        if (exception < Arm64Register.X19 || exception > Arm64Register.X28
            || !Move(h[0], exception, Arm64Register.X0)
            || !Compare(h[1], Arm64Register.W1, 1) || !Conditional(h[2], Arm64ConditionCode.NE, h[11].Address)
            || !Move(h[3], Arm64Register.X0, exception) || !Call(h[4], "__cxa_begin_catch")
            || !Memory(h[5], Arm64Mnemonic.LDR, exception, Arm64Register.X0, 0)
            || !Memory(h[6], Arm64Mnemonic.STR, exception, Arm64Register.X31, h[6].MemOffset)
            || h[6].MemOffset < 0 || !Call(h[7], "__cxa_end_catch")
            || h[8].Mnemonic != Arm64Mnemonic.LDR || h[8].Op0Reg != Arm64Register.X8
            || !Memory(h[8], Arm64Mnemonic.LDR, Arm64Register.X8, Arm64Register.X31, h[6].MemOffset + 8)
            || !Unconditional(h[9]) || !Move(h[10], exception, Arm64Register.X0)) return null;
        trace?.Invoke("managed wrapper path");
        var cleanupAt = h[9].BranchTarget;
        if (cleanupAt < frame.Start + 8 || cleanupAt + 32 >= firstPad) return null;
        var c = code.Skip((int)((cleanupAt - frame.Start) / 4) - 2).Take(11).ToArray();
        if (c.Length != 11 || !Move(c[0], exception, Arm64Register.X31)
            || !StackAddress(c[1], Arm64Register.X8) || c[1].Op2Imm < 0
            || !Memory(c[2], Arm64Mnemonic.LDRB, Arm64Register.W8, Arm64Register.X8, 0)
            || !Compare(c[3], Arm64Register.W8, 1) || !Conditional(c[4], Arm64ConditionCode.NE, c[9].Address)
            || !Memory(c[5], Arm64Mnemonic.LDR, Arm64Register.X8, Arm64Register.X31, h[6].MemOffset + 16)
            || !Move(c[6], Arm64Register.X1, Arm64Register.X31)
            || !Memory(c[7], Arm64Mnemonic.LDR, Arm64Register.X0, Arm64Register.X8, 0)
            || c[8].Mnemonic != Arm64Mnemonic.BL || !monitor(c[8].BranchTarget, false)
            || c[9].Mnemonic != Arm64Mnemonic.CBNZ || c[9].Op0Reg != exception) return null;
        trace?.Invoke("normal cleanup");
        var rethrowAt = unchecked((ulong)((long)c[9].Address + c[9].Op1Imm));
        var r0 = At(rethrowAt); var r1 = At(rethrowAt + 4);
        if (r0 == null || r1 == null || !Move(r0.Value, Arm64Register.X0, exception)
            || r1.Value.Mnemonic != Arm64Mnemonic.BL || !rethrow(r1.Value.BranchTarget, type)) return null;
        // Cold null-throw blocks may lie between the normal RET and the rethrow block.
        // Follow normal fallthrough only; the CFG below checks those separate blocks.
        var tail = code.Where(i => i.Address > c[9].Address && i.Address < rethrowAt).ToArray();
        var end = Array.FindIndex(tail, i => i.Mnemonic == Arm64Mnemonic.RET);
        var epilogue = end < 0 ? [] : tail.Take(end + 1).ToArray();
        if (epilogue.Length < 2 || epilogue[^1].Mnemonic != Arm64Mnemonic.RET
            || epilogue.Take(epilogue.Length - 1).Any(i => !Epilogue(i))) return null;
        trace?.Invoke("exception identity and epilogue");
        // Every primary entry executes the same cleanup, including failures from Enter.
        var enters = code.Where(i => i.Address < cleanupAt && i.Mnemonic == Arm64Mnemonic.BL && monitor(i.BranchTarget, true)).ToArray();
        if (enters.Length != 1 || !primary.Any(s => s.Start <= enters[0].Address && s.End > enters[0].Address)
            || primary.Any(s => s.Start < enters[0].Address - 8 || s.End > firstPad)) return null;
        var e = (int)((enters[0].Address - frame.Start) / 4);
        if (e < 2 || !StackAddress(code[e-2], Arm64Register.X1) || code[e-2].Op2Imm != c[1].Op2Imm
            || !Move(code[e-1], Arm64Register.X2, Arm64Register.X31)) return null;
        trace?.Invoke("enter ABI");
        if (!CapturesLockAddress(code, e, firstPad, cleanupAt, h[6].MemOffset + 8, c[1].Op2Imm)) return null;
        trace?.Invoke("capture");
        var pending = new Stack<ulong>(); var reachable = new HashSet<ulong>(); pending.Push(enters[0].Address);
        while (pending.TryPop(out var current))
        {
            if (current == cleanupAt || !reachable.Add(current)) continue;
            if (current < enters[0].Address || current >= firstPad || At(current) is not { } i) return null;
            if (i.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
            {
                if (!primary.Any(s => s.Start <= current && s.End > current)) return null;
                if (i.Mnemonic == Arm64Mnemonic.BL && noReturn?.Invoke(i.BranchTarget) == true) continue;
            }
            if (i.Mnemonic is Arm64Mnemonic.BR or Arm64Mnemonic.RET or Arm64Mnemonic.BC) return null;
            if (i.Mnemonic == Arm64Mnemonic.B)
            {
                pending.Push(i.BranchTarget);
                if (Unconditional(i)) continue;
            }
            if (i.Mnemonic is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ)
                pending.Push(unchecked((ulong)((long)i.Address + i.Op1Imm)));
            if (i.Mnemonic is Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ)
                pending.Push(unchecked((ulong)((long)i.Address + i.Op2Imm)));
            pending.Push(current + 4);
        }
        trace?.Invoke("protected CFG");
        // Wrapper disposal's exceptional entry remains diagnostic-only, but it must not
        // masquerade as another managed try/catch in this partial reconstruction.
        var secondary = regions.Except(primary).ToArray();
        if (secondary.Length != 2 || secondary[0].Start != h[7].Address || secondary[0].End != h[8].Address
            || secondary[0].LandingPad != h[10].Address || secondary[0].Action != 0
            || secondary[1].Start != h[11].Address || secondary[1].End != h[13].Address
            || secondary[1].LandingPad != h[15].Address
            || !frame.ActionChains.TryGetValue(secondary[1].Action, out var terminate)
            || terminate.Count != 1 || !terminate[0].IsCatchAll) return null;
        return new(enters[0].Address, cleanupAt, c[8].Address, epilogue[^1].Address, common, c[1].Op2Imm, h[6].MemOffset + 16);

        Arm64Instruction? At(ulong address) => address >= frame.Start && address < frame.End && (address - frame.Start) % 4 == 0
            ? code[(int)((address - frame.Start) / 4)] : null;
        bool Call(Arm64Instruction i, string expected) => i.Mnemonic == Arm64Mnemonic.BL && name(i.BranchTarget) == expected;
    }

    private static bool CapturesLockAddress(IReadOnlyList<Arm64Instruction> code, int enter, ulong firstPad, ulong cleanupAt,
        long pointerSlot, long lockSlot)
    {
        // The landing pad loads a saved address whereas the ordinary path materializes
        // SP+slot. Prove those two addresses agree; slot numbers alone are insufficient.
        var stores = code.Take(enter).Where(i => i.MemBase == Arm64Register.X31
            && ((i.Mnemonic == Arm64Mnemonic.STR && i.MemOffset == pointerSlot)
                || (i.Mnemonic == Arm64Mnemonic.STP && (i.MemOffset == pointerSlot || i.MemOffset + 8 == pointerSlot)))).ToArray();
        if (stores.Length != 1 || stores[0].MemIndexMode != Arm64MemoryIndexMode.Offset
            || stores[0].MemAddendReg != Arm64Register.INVALID) return false;
        var store = stores[0];
        var register = store.Mnemonic == Arm64Mnemonic.STP && store.MemOffset + 8 == pointerSlot ? store.Op1Reg : store.Op0Reg;
        if (register < Arm64Register.X0 || register > Arm64Register.X28) return false;
        var position = (int)((store.Address - code[0].Address) / 4);
        var capture = position - 1;
        // A very small straight-line capture window. Unknown writes or branches cannot
        // establish dominance or preserve a register value across a call.
        while (capture >= 0 && position - capture <= 4)
        {
            var i = code[capture];
            if (StackAddress(i, register) && i.Op2Imm == lockSlot) break;
            if (i.Mnemonic is not (Arm64Mnemonic.LDR or Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.STP or Arm64Mnemonic.ADD)
                || Arm64FunctionBoundaryProber.RegisterNumber(i.Op0Reg) == Arm64FunctionBoundaryProber.RegisterNumber(register)
                || i.Mnemonic == Arm64Mnemonic.LDP
                || i.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex) return false;
            capture--;
        }
        if (capture < 0 || position - capture > 4) return false;
        var first = code[capture].Address; var last = code[enter].Address;
        foreach (var i in code.Where(i => i.Address < firstPad))
        {
            if (i.Mnemonic is Arm64Mnemonic.BR or Arm64Mnemonic.BC) return false;
            ulong target = i.Mnemonic switch
            {
                Arm64Mnemonic.B => i.BranchTarget,
                Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ => unchecked((ulong)((long)i.Address + i.Op1Imm)),
                Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ => unchecked((ulong)((long)i.Address + i.Op2Imm)),
                _ => 0
            };
            if (target > first && target <= last && (i.Address < first || i.Address > last)) return false;
            if (i.Address <= store.Address) continue;
            if (i.Address < cleanupAt && (i.Op0Reg == Arm64Register.X31 && i.Mnemonic is Arm64Mnemonic.ADD or Arm64Mnemonic.SUB or Arm64Mnemonic.MOV
                || i.MemBase == Arm64Register.X31 && i.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex)) return false;
            // Retained cleanup uses the original frame cells. Reject subsequent explicit
            // writes, including sub-width aliases, and any extra stack-address exposure.
            if (i.Address < code[enter].Address)
            {
                if (i.Mnemonic is not (Arm64Mnemonic.ADD or Arm64Mnemonic.MOV or Arm64Mnemonic.LDR or Arm64Mnemonic.STR)) return false;
                if (i.MemBase == Arm64Register.X31 && i.Mnemonic is Arm64Mnemonic.STR or Arm64Mnemonic.STP
                    && i.MemOffset <= pointerSlot + 7 && i.MemOffset + (i.Mnemonic == Arm64Mnemonic.STP ? 16 : 8) > pointerSlot) return false;
            }
            else if (i.Address < code[enter].Address + 4) continue;
            else if (i.Mnemonic is Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH
                or Arm64Mnemonic.STUR or Arm64Mnemonic.STURB or Arm64Mnemonic.STURH or Arm64Mnemonic.STP or Arm64Mnemonic.STNP) return false;
        }
        return true;
    }

    private static bool Epilogue(Arm64Instruction i) =>
        (i.Mnemonic is Arm64Mnemonic.LDR or Arm64Mnemonic.LDP && i.MemBase == Arm64Register.X31
            && i.MemAddendReg == Arm64Register.INVALID && i.MemIndexMode == Arm64MemoryIndexMode.Offset
            && i.Op0Reg >= Arm64Register.X19 && i.Op0Reg <= Arm64Register.X30
            && (i.Mnemonic != Arm64Mnemonic.LDP || i.Op1Reg >= Arm64Register.X19 && i.Op1Reg <= Arm64Register.X30))
        || i.Mnemonic == Arm64Mnemonic.ADD && i.Op0Reg == Arm64Register.X31 && i.Op1Reg == Arm64Register.X31
            && i.Op2Kind == Arm64OperandKind.Immediate && i.Op2Imm > 0;
    private static bool StackAddress(Arm64Instruction i, Arm64Register to) => i.Mnemonic == Arm64Mnemonic.ADD
        && i.Op0Reg == to && i.Op1Reg == Arm64Register.X31 && i.Op2Kind == Arm64OperandKind.Immediate
        && i.Op3Kind == Arm64OperandKind.None && i.FinalOpShiftType == Arm64ShiftType.NONE && i.FinalOpExtendType == Arm64ExtendType.NONE;
    private static bool Move(Arm64Instruction i, Arm64Register to, Arm64Register from) => i.Mnemonic == Arm64Mnemonic.MOV
        && i.Op0Reg == to && i.Op1Kind == Arm64OperandKind.Register && i.Op1Reg == from && i.Op2Kind == Arm64OperandKind.None;
    private static bool Compare(Arm64Instruction i, Arm64Register register, long value) => i.Mnemonic == Arm64Mnemonic.CMP
        && i.Op0Reg == register && i.Op1Kind == Arm64OperandKind.Immediate && i.Op1Imm == value
        && i.Op2Kind == Arm64OperandKind.None && i.FinalOpShiftType == Arm64ShiftType.NONE && i.FinalOpExtendType == Arm64ExtendType.NONE;
    private static bool Unconditional(Arm64Instruction i) => i.Mnemonic == Arm64Mnemonic.B
        && i.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL;
    private static bool Conditional(Arm64Instruction i, Arm64ConditionCode condition, ulong at) => i.Mnemonic == Arm64Mnemonic.B
        && i.MnemonicConditionCode == condition && i.BranchTarget == at;
    private static bool Memory(Arm64Instruction i, Arm64Mnemonic op, Arm64Register value, Arm64Register basis, long offset)
        => i.Mnemonic == op && i.Op0Reg == value && i.MemBase == basis && i.MemOffset == offset
            && i.MemIndexMode == Arm64MemoryIndexMode.Offset && i.MemAddendReg == Arm64Register.INVALID;
}
