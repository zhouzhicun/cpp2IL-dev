using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.InstructionSets;

/// <summary>Follow proven MethodInfo/RGCTX values before choosing a call's ABI and its return storage.</summary>
internal static class Arm64MetadataCallPreanalysis
{
    internal static Dictionary<ulong, MethodAnalysisContext> Find(MethodAnalysisContext method, List<Arm64Instruction> body)
    {
        var arguments = new Arm64CallingConventionResolver().ResolveForNativeBody(method);
        if (arguments.LastOrDefault() is not Register info || !Enum.TryParse<Arm64Register>(info.Name, out var register)) return [];
        var seed = new RuntimeMethodInfoAnalysisContext(method, method.CustomAttributeAssembly);
        return Find(body, new Dictionary<Arm64Register, IOperand> { [register] = seed }, Load,
            Arm64FunctionBoundaryProber.GetOrCreate(method.AppContext).IsNoReturnTarget);

        IOperand? Load(IOperand source, long offset) => source switch
        {
            RuntimeMethodInfoAnalysisContext metadata when (RuntimeLayoutContract.Get(method.AppContext)?.IsMethodEntryOffset(offset) ?? offset is 0 or 8)
                && metadata.RepresentedMethod is not ConcreteGenericMethodAnalysisContext { IsPartialInstantiation: true }
                => metadata.RepresentedMethod,
            TypeAnalysisContext metadata => RgctxResolver.ResolveLoad(metadata, offset, 8),
            _ => null,
        };
    }

    internal static Dictionary<ulong, MethodAnalysisContext> Find(IReadOnlyList<Arm64Instruction> body,
        Dictionary<Arm64Register, IOperand> seed, Func<IOperand, long, IOperand?> load, Func<ulong, bool>? isNoReturn = null)
    {
        if (body.Count == 0) return [];
        var locations = body.Select((i, n) => (i.Address, n)).ToDictionary(p => p.Address, p => p.n);
        var states = new Dictionary<int, Dictionary<Arm64Register, IOperand>> { [0] = new(seed) };
        var pending = new Queue<int>(); pending.Enqueue(0);
        var loads = new Dictionary<(IOperand, long), IOperand?>();
        while (pending.Count != 0)
        {
            var at = pending.Dequeue();
            var instruction = body[at];
            var state = new Dictionary<Arm64Register, IOperand>(states[at]);
            Transfer(instruction, state);
            foreach (var successor in Successors(at))
            {
                if (!states.TryGetValue(successor, out var old)) { states[successor] = new(state); pending.Enqueue(successor); continue; }
                var joined = old.Where(p => state.TryGetValue(p.Key, out var other) && ReferenceEquals(p.Value, other)).ToDictionary(p => p.Key, p => p.Value);
                if (joined.Count != old.Count) { states[successor] = joined; pending.Enqueue(successor); }
            }
        }
        var calls = new Dictionary<ulong, MethodAnalysisContext>();
        foreach (var (at, state) in states)
        {
            var instruction = body[at];
            if (instruction.Mnemonic is not (Arm64Mnemonic.BLR or Arm64Mnemonic.BR)) continue;
            if (state.TryGetValue(instruction.Op0Reg, out var target) && target is MethodAnalysisContext callee)
                calls[instruction.Address] = callee;
            // An unknown BR may jump to an internal label and invalidate otherwise dominating facts.
            // A boundary hint or heuristic table scan is not enough to invent those CFG edges.
            else if (instruction.Mnemonic == Arm64Mnemonic.BR) return [];
        }
        return calls;

        IEnumerable<int> Successors(int at)
        {
            var instruction = body[at];
            // Use the same proven no-return boundaries as the lifter. Falling through such a call can
            // invent an entry through an exception pad where callee-saved metadata was never initialized.
            if (instruction.Mnemonic == Arm64Mnemonic.BL && isNoReturn?.Invoke(instruction.BranchTarget) == true) yield break;
            ulong? branch = instruction.Mnemonic switch
            {
                Arm64Mnemonic.B => instruction.BranchTarget,
                Arm64Mnemonic.BC => instruction.Op0PcRelImm,
                Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ => (ulong)((long)instruction.Address + instruction.Op1Imm),
                Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ => (ulong)((long)instruction.Address + instruction.Op2Imm),
                _ => null,
            };
            if (branch is { } target && locations.TryGetValue(target, out var next)) yield return next;
            if (instruction.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.RETAA or Arm64Mnemonic.RETAB or Arm64Mnemonic.BR
                || instruction.Mnemonic == Arm64Mnemonic.B && Arm64FunctionBoundaryProber.IsUnconditional(instruction)) yield break;
            if (at + 1 < body.Count && body[at + 1].Address == instruction.Address + 4) yield return at + 1;
        }

        void Transfer(Arm64Instruction instruction, Dictionary<Arm64Register, IOperand> state)
        {
            if (instruction.Mnemonic is Arm64Mnemonic.INVALID or Arm64Mnemonic.UNIMPLEMENTED) { state.Clear(); return; }
            if (instruction.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
            {
                foreach (var register in state.Keys.Where(r => r < Arm64Register.X19 || r > Arm64Register.X29).ToArray()) state.Remove(register);
                return;
            }
            if (Arm64CallPreanalysis.IsBoundary(instruction)) return;
            if (instruction.Mnemonic is not (Arm64Mnemonic.MOV or Arm64Mnemonic.MOVZ or Arm64Mnemonic.MOVN or Arm64Mnemonic.MOVK
                or Arm64Mnemonic.ADR or Arm64Mnemonic.ADRP or Arm64Mnemonic.ADD or Arm64Mnemonic.SUB or Arm64Mnemonic.ADDS or Arm64Mnemonic.SUBS
                or Arm64Mnemonic.LDR or Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH or Arm64Mnemonic.LDRSW or Arm64Mnemonic.LDRSB or Arm64Mnemonic.LDRSH
                or Arm64Mnemonic.LDUR or Arm64Mnemonic.LDP or Arm64Mnemonic.LDNP or Arm64Mnemonic.LDPSW
                or Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.STUR or Arm64Mnemonic.STP or Arm64Mnemonic.STNP
                or Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST or Arm64Mnemonic.AND or Arm64Mnemonic.ANDS
                or Arm64Mnemonic.ORR or Arm64Mnemonic.EOR or Arm64Mnemonic.LSL or Arm64Mnemonic.LSR or Arm64Mnemonic.ASR or Arm64Mnemonic.SXTW
                or Arm64Mnemonic.CSEL or Arm64Mnemonic.CSINC or Arm64Mnemonic.CSINV or Arm64Mnemonic.CSNEG
                or Arm64Mnemonic.CINC or Arm64Mnemonic.CINV or Arm64Mnemonic.CNEG or Arm64Mnemonic.CSET or Arm64Mnemonic.CSETM
                or Arm64Mnemonic.MUL or Arm64Mnemonic.MADD or Arm64Mnemonic.MSUB
                or Arm64Mnemonic.SMADDL or Arm64Mnemonic.UMADDL or Arm64Mnemonic.SMSUBL or Arm64Mnemonic.UMSUBL
                or Arm64Mnemonic.MOVI or Arm64Mnemonic.FMOV or Arm64Mnemonic.NOP)) { state.Clear(); return; }
            // Conditional selection and multiply/add only overwrite their explicit destination. They do not
            // preserve a metadata identity there, but unrelated callee-saved facts remain valid across loops.
            IOperand? produced = null;
            if (instruction.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30)
            {
                if (instruction.Mnemonic == Arm64Mnemonic.MOV && instruction.Op1Kind == Arm64OperandKind.Register)
                    state.TryGetValue(instruction.Op1Reg, out produced);
                else if (instruction.Mnemonic == Arm64Mnemonic.LDR && instruction.MemIndexMode == Arm64MemoryIndexMode.Offset
                    && instruction.MemAddendReg == Arm64Register.INVALID && state.TryGetValue(instruction.MemBase, out var source))
                {
                    var key = (source, instruction.MemOffset);
                    if (!loads.TryGetValue(key, out produced)) loads[key] = produced = load(source, instruction.MemOffset);
                }
            }
            if (Arm64CallPreanalysis.WritesFirst(instruction))
            {
                state.Remove(Arm64CallPreanalysis.XAlias(instruction.Op0Reg));
                if (instruction.Mnemonic is Arm64Mnemonic.LDP or Arm64Mnemonic.LDNP or Arm64Mnemonic.LDPSW) state.Remove(Arm64CallPreanalysis.XAlias(instruction.Op1Reg));
                if (produced != null) state[instruction.Op0Reg] = produced;
            }
            if (instruction.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex) state.Remove(instruction.MemBase);
        }
    }
}
