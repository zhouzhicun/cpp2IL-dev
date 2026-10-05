using System;
using System.Collections.Generic;
using System.Linq;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

/// <summary>Prove that the successful catch only restores the private ABI frame and returns
/// after end_catch, optionally setting a typed zero/null result. No user loads,
/// stores, captures, calls or non-default return value are discarded.</summary>
internal static class Arm64CatchReturnFrame
{
    internal static bool Prove(IReadOnlyList<Arm64Instruction> code, int first, int end, int landing,
        Func<ulong, bool> endCatch, Func<ulong, uint>? word, CatchReturnKind returnKind = CatchReturnKind.Void,
        Func<ulong, bool>? noReturn = null)
    {
        if (word == null) return false;
        var saved = new Dictionary<long, Arm64Register>(); long sp = 0; var prefix = 0;
        for (; prefix < landing; prefix++)
        {
            var i = code[prefix];
            if (i.Mnemonic is not (Arm64Mnemonic.STP or Arm64Mnemonic.STR) || i.MemBase != Arm64Register.X31) break;
            if (i.MemAddendReg != Arm64Register.INVALID || i.MemOffset % 8 != 0
                || i.MemIndexMode is not (Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.Offset)
                || i.Op0Reg is < Arm64Register.X19 or > Arm64Register.X30
                || i.Mnemonic == Arm64Mnemonic.STP && i.Op1Reg is < Arm64Register.X19 or > Arm64Register.X30) return false;
            var at = sp + i.MemOffset;
            if (i.MemIndexMode == Arm64MemoryIndexMode.PreIndex) sp = at;
            if (!saved.TryAdd(at, i.Op0Reg) || i.Mnemonic == Arm64Mnemonic.STP && !saved.TryAdd(at + 8, i.Op1Reg)) return false;
        }
        if (sp >= 0 || sp % 16 != 0 || saved.Count == 0 || saved.Values.Distinct().Count() != saved.Count
            || !saved.Values.Contains(Arm64Register.X30) || saved.Keys.Any(at => at < sp || at >= 0)
            || !CatchExit()) return false;
        // Disallow private-save overwrites, escaped frame addresses and any dynamic SP.
        // Other epilogues must also restore exactly this frame; a changing SP cannot
        // be assumed to have the original value on an exceptional edge.
        var restoredExits = new HashSet<int>(); var restoreInteriors = new HashSet<ulong>();
        for (var n = prefix; n < landing; n++)
        {
            var i = code[n];
            if (i.MemBase == Arm64Register.X31)
            {
                if (i.Mnemonic is not (Arm64Mnemonic.LDR or Arm64Mnemonic.LDP)) return false;
                var stop = n;
                while (stop < landing && code[stop].Mnemonic is Arm64Mnemonic.LDR or Arm64Mnemonic.LDP) stop++;
                if (stop >= landing || !Restore(n, stop + 1, false)) return false;
                restoredExits.Add(stop);
                for (var interior = n + 1; interior <= stop; interior++) restoreInteriors.Add(code[interior].Address);
                n = stop;
            }
            else if (i.MemAddendReg == Arm64Register.X31
                || i.Mnemonic is Arm64Mnemonic.ADD or Arm64Mnemonic.SUB
                    && (i.Op0Reg == Arm64Register.X31 || i.Op1Reg == Arm64Register.X31)
                || i.Mnemonic == Arm64Mnemonic.MOV && (word(i.Address) & 0x1f000000) == 0x11000000
                    && ((word(i.Address) & 31) == 31 || (word(i.Address) >> 5 & 31) == 31)
                || i.Mnemonic == Arm64Mnemonic.MOV && i.Op0Reg == Arm64Register.X31) return false;
        }
        for (var n = prefix; n < landing; n++)
        {
            var i = code[n];
            // A syntactically valid restore elsewhere does not prove this exit.
            // Entering midway through an epilogue skips saved slots/SP updates.
            if (i.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.BR && !restoredExits.Contains(n)) return false;
            if (i.Mnemonic is not (Arm64Mnemonic.B or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ
                or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ)) continue;
            var target = i.Mnemonic switch
            {
                Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ => unchecked((ulong)((long)i.Address + i.Op1Imm)),
                Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ => unchecked((ulong)((long)i.Address + i.Op2Imm)),
                _ => i.BranchTarget
            };
            if (restoreInteriors.Contains(target)) return false;
            if (target >= code[0].Address && target <= code[^1].Address) continue;
            if (!restoredExits.Contains(n) && !(i.Mnemonic == Arm64Mnemonic.B
                && i.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL
                && noReturn?.Invoke(target) == true)) return false;
        }
        return true;

        bool CatchExit()
        {
            if (first < 0 || end > code.Count || first >= end || returnKind == CatchReturnKind.Unsupported) return false;
            if (returnKind == CatchReturnKind.Void && Restore(first, end, true)) return true;
            var begin = code[first];
            if (begin.Mnemonic != Arm64Mnemonic.BL || !endCatch(begin.BranchTarget)) return false;
            var cursor = first + 1;
            if (returnKind != CatchReturnKind.Void && (cursor >= end || !Zero(code[cursor++]))) return false;
            if (cursor >= end) return false;
            if (code[cursor].Mnemonic == Arm64Mnemonic.B && code[cursor].MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL)
            {
                if (cursor + 1 != end) return false;
                var target = code[cursor].BranchTarget;
                if (target < code[0].Address || target >= code[landing].Address || (target - code[0].Address) % 4 != 0) return false;
                var start = (int)((target - code[0].Address) / 4); var stop = start;
                while (stop < landing && code[stop].Mnemonic is Arm64Mnemonic.LDR or Arm64Mnemonic.LDP) stop++;
                return stop < landing && Restore(start, stop + 1, false, true);
            }
            return Restore(cursor, end, false, true);
        }

        bool Zero(Arm64Instruction i)
        {
            var register = returnKind switch
            {
                CatchReturnKind.Reference or CatchReturnKind.Int64 => Arm64Register.X0,
                CatchReturnKind.Int32 => Arm64Register.W0,
                CatchReturnKind.Float32 => Arm64Register.S0,
                CatchReturnKind.Float64 => Arm64Register.D0,
                _ => Arm64Register.INVALID
            };
            if (returnKind is CatchReturnKind.Float32 or CatchReturnKind.Float64)
                return i.Op0Reg == register && i.Mnemonic == Arm64Mnemonic.FMOV && i.Op1Kind == Arm64OperandKind.Register
                    && i.Op1Reg == (returnKind == CatchReturnKind.Float32 ? Arm64Register.W31 : Arm64Register.X31);
            // A W0 write zero-extends X0. Both widths establish the same zero/null
            // value, unlike an arbitrary narrow load or a copy of another register.
            if (i.Op0Reg is not (Arm64Register.W0 or Arm64Register.X0)) return false;
            return i.Mnemonic == Arm64Mnemonic.MOV && (i.Op1Kind == Arm64OperandKind.Immediate && i.Op1Imm == 0
                || i.Op1Kind == Arm64OperandKind.Register && i.Op1Reg == (i.Op0Reg == Arm64Register.W0 ? Arm64Register.W31 : Arm64Register.X31));
        }

        bool Restore(int start, int stop, bool tailEndCatch, bool handlerReturn = false)
        {
            if (stop <= start + 1 || stop > code.Count) return false;
            var restored = new HashSet<long>(); var current = sp;
            for (var n = start; n < stop - 1; n++)
            {
                var i = code[n];
                // A normal tail epilogue may interleave vtable loads with restores.
                // They neither change SP nor overwrite saved registers. The catch's
                // own epilogue must remain entirely free of user memory operations.
                if (!tailEndCatch && !handlerReturn && i.Mnemonic == Arm64Mnemonic.LDR && i.MemBase != Arm64Register.X31
                    && i.MemIndexMode == Arm64MemoryIndexMode.Offset && i.MemAddendReg == Arm64Register.INVALID
                    && i.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X18) continue;
                if (i.Mnemonic is not (Arm64Mnemonic.LDR or Arm64Mnemonic.LDP) || i.MemBase != Arm64Register.X31
                    || i.MemAddendReg != Arm64Register.INVALID
                    || i.MemIndexMode is not (Arm64MemoryIndexMode.Offset or Arm64MemoryIndexMode.PostIndex)) return false;
                var at = current + (i.MemIndexMode == Arm64MemoryIndexMode.Offset ? i.MemOffset : 0);
                if (!Slot(at, i.Op0Reg) || i.Mnemonic == Arm64Mnemonic.LDP && !Slot(at + 8, i.Op1Reg)) return false;
                if (i.MemIndexMode == Arm64MemoryIndexMode.PostIndex) current += i.MemOffset;
            }
            var last = code[stop - 1];
            return current == 0 && restored.Count == saved.Count && (tailEndCatch
                ? last.Mnemonic == Arm64Mnemonic.B && last.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL && endCatch(last.BranchTarget)
                : last.Mnemonic == Arm64Mnemonic.RET && last.Op0Reg is Arm64Register.INVALID or Arm64Register.X30
                    || !handlerReturn && last.Mnemonic == Arm64Mnemonic.BR && last.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X18
                    || !handlerReturn && last.Mnemonic == Arm64Mnemonic.B && last.MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL
                        && (last.BranchTarget < code[0].Address || last.BranchTarget > code[^1].Address));
            bool Slot(long offset, Arm64Register reg) => saved.TryGetValue(offset, out var expected) && expected == reg && restored.Add(offset);
        }
    }
}
