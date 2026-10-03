using System;
using System.Collections.Generic;
using System.Linq;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

// A bounded control-flow proof, not an instruction-name pattern. It explores
// unequal, equal/store-success and equal/store-failure paths. A failed store
// must return to the same exclusive load with the address, expected value and
// replacement intact. Nothing here mutates the native instruction collection.
internal static class Arm64ExclusiveCompareExchangeProbe
{
    internal sealed record Proof(int AccessBytes, IReadOnlyList<ulong> EvidenceAddresses,
        ulong RetryTarget, IReadOnlyList<ulong> ReturnAddresses);

    private enum Scenario { Mismatch, StoreSuccess, StoreFailure }
    private enum Kind { Unknown, Location, Replacement, Comparand, Observed, Constant }
    private readonly record struct Value(Kind Kind, int Bytes, long Constant = 0, bool ZeroExtended = false);
    private static Value Number(long value) => new(Kind.Constant, 4, value, value is >= 0 and <= uint.MaxValue);
    private sealed class State(int bytes)
    {
        internal readonly Value[] Registers = InitialRegisters(bytes);
        internal bool? Equal;
        internal bool Loaded, Exclusive, Stored, Cleared, PreFence, PostFence;
    }
    private static Value[] InitialRegisters(int bytes)
    {
        var values = new Value[31];
        values[0] = new(Kind.Location, 8);
        values[1] = new(Kind.Replacement, bytes);
        values[2] = new(Kind.Comparand, bytes);
        return values;
    }

    internal static Proof? Describe(IReadOnlyList<Arm64Instruction> body)
    {
        // The native helper ABI supplies location/value/comparand in x0/x1/x2
        // (or their W value views). Inline regions need a separate caller-liveness
        // proof and cannot use this leaf-helper contract directly.
        if (body.Count < 7) return null;
        var count = Math.Min(body.Count, 32);
        if (Enumerable.Range(0, count).Any(i => body[i].Address != body[0].Address + (ulong)i * 4)) return null;
        var firstLoad = -1;
        for (var i = 0; i < count; i++)
        {
            if (body[i].Mnemonic is Arm64Mnemonic.LDXR or Arm64Mnemonic.LDAXR) { firstLoad = i; break; }
            // A full pre-fence is required even on the compare-mismatch exit.
            if (!IsFullFence(body[i])) return null;
        }
        if (firstLoad <= 0) return null;
        var bytes = RegisterBytes(body[firstLoad].Op0Reg);
        if (bytes is not (4 or 8)) return null;
        var visited = new HashSet<int>();
        var returns = new HashSet<ulong>();
        foreach (var scenario in Enum.GetValues<Scenario>())
            if (!ProvePath(body, count, firstLoad, bytes, scenario, visited, returns)) return null;
        // Every instruction in the covered prefix has been semantically visited.
        // Padding or a different function after the final RET is not consumed.
        var covered = visited.Max() + 1;
        if (Enumerable.Range(0, covered).Any(i => !visited.Contains(i))) return null;
        return new(bytes, Enumerable.Range(0, covered).Select(i => body[i].Address).ToArray(),
            body[firstLoad].Address, returns.OrderBy(x => x).ToArray());
    }

    private static bool ProvePath(IReadOnlyList<Arm64Instruction> body, int count, int firstLoad,
        int bytes, Scenario scenario, HashSet<int> visited, HashSet<ulong> returns)
    {
        var state = new State(bytes);
        var onPath = new HashSet<int>();
        var pc = 0;
        for (var steps = 0; steps < 96; steps++)
        {
            if (pc < 0 || pc >= count || !onPath.Add(pc)) return false;
            visited.Add(pc);
            var i = body[pc];
            var next = pc + 1;
            switch (i.Mnemonic)
            {
                case Arm64Mnemonic.DMB:
                    if (!IsFullFence(i)) return false;
                    if (!state.Loaded) state.PreFence = true;
                    else state.PostFence = true;
                    break;
                case Arm64Mnemonic.LDXR:
                case Arm64Mnemonic.LDAXR:
                    if (pc != firstLoad || state.Loaded || !state.PreFence || !Address(i, state)
                        || RegisterBytes(i.Op0Reg) != bytes || !Write(state, i.Op0Reg, new(Kind.Observed, bytes))) return false;
                    state.Loaded = state.Exclusive = true;
                    break;
                case Arm64Mnemonic.STXR:
                case Arm64Mnemonic.STLXR:
                    if (!state.Loaded || !state.Exclusive || state.Stored || scenario == Scenario.Mismatch
                        || !Address(i, state) || RegisterBytes(i.Op1Reg) != bytes
                        || !Read(state, i.Op1Reg, out var replacement) || replacement.Kind != Kind.Replacement
                        || RegisterBytes(i.Op0Reg) != 4
                        // ARM constrains status aliases with address/data. Reject
                        // those encodings even if an incidental symbolic value fits.
                        || RegisterNumber(i.Op0Reg) == RegisterNumber(i.MemBase)
                        || RegisterNumber(i.Op0Reg) == RegisterNumber(i.Op1Reg)
                        || !Write(state, i.Op0Reg, Number(scenario == Scenario.StoreFailure ? 1 : 0))) return false;
                    state.Stored = true; state.Exclusive = false; state.PostFence = false;
                    break;
                case Arm64Mnemonic.CLREX:
                    if (!state.Exclusive || state.Stored || scenario != Scenario.Mismatch) return false;
                    state.Exclusive = false; state.Cleared = true;
                    break;
                case Arm64Mnemonic.CMP:
                    if (i.Op0Kind != Arm64OperandKind.Register || !Read(state, i.Op0Reg, out var left)
                        || i.Op2Kind != Arm64OperandKind.None || i.FinalOpExtendType != Arm64ExtendType.NONE
                        || i.FinalOpShiftType != Arm64ShiftType.NONE) return false;
                    Value right;
                    if (i.Op1Kind == Arm64OperandKind.Immediate) right = Number(i.Op1Imm);
                    else if (i.Op1Kind != Arm64OperandKind.Register || RegisterBytes(i.Op0Reg) != RegisterBytes(i.Op1Reg)
                        || !Read(state, i.Op1Reg, out right)) return false;
                    state.Equal = Equal(left, right, scenario);
                    if (state.Equal == null) return false;
                    break;
                case Arm64Mnemonic.MOV:
                    if (i.Op2Kind != Arm64OperandKind.None || i.FinalOpExtendType != Arm64ExtendType.NONE
                        || i.FinalOpShiftType != Arm64ShiftType.NONE) return false;
                    Value moved;
                    if (i.Op1Kind == Arm64OperandKind.Immediate && i.Op1Imm is 0 or 1) moved = Number(i.Op1Imm);
                    else if (i.Op1Kind != Arm64OperandKind.Register || !Read(state, i.Op1Reg, out moved)) return false;
                    if (!Write(state, i.Op0Reg, moved)) return false;
                    break;
                case Arm64Mnemonic.CSEL:
                    var selected = Test(i.FinalOpConditionCode, state.Equal);
                    if (selected == null || i.Op3Kind != Arm64OperandKind.None
                        || RegisterBytes(i.Op0Reg) != RegisterBytes(i.Op1Reg) || RegisterBytes(i.Op0Reg) != RegisterBytes(i.Op2Reg)
                        || !Read(state, selected.Value ? i.Op1Reg : i.Op2Reg, out var chosen)
                        || !Write(state, i.Op0Reg, chosen)) return false;
                    break;
                case Arm64Mnemonic.B:
                    var taken = Test(i.MnemonicConditionCode, state.Equal);
                    if (taken == null || i.Op0Kind != Arm64OperandKind.ImmediatePcRelative) return false;
                    if (taken.Value && !Target(body[0].Address, i.BranchTarget, count, out next)) return false;
                    break;
                case Arm64Mnemonic.CBZ:
                case Arm64Mnemonic.CBNZ:
                    if (i.Op1Kind != Arm64OperandKind.ImmediatePcRelative || !Read(state, i.Op0Reg, out var tested)
                        || tested.Kind != Kind.Constant) return false;
                    if ((tested.Constant == 0) == (i.Mnemonic == Arm64Mnemonic.CBZ)
                        && !Target(body[0].Address, i.Op1PcRelImm, count, out next)) return false;
                    break;
                case Arm64Mnemonic.RET:
                    if (i.Op0Reg is not (Arm64Register.INVALID or Arm64Register.X30)
                        || scenario == Scenario.StoreFailure || !state.Loaded || state.Exclusive || !state.PostFence
                        || (scenario == Scenario.StoreSuccess ? !state.Stored : state.Stored || !state.Cleared)
                        || !Read(state, bytes == 4 ? Arm64Register.W0 : Arm64Register.X0, out var result)
                        || !IsObserved(result, scenario)) return false;
                    returns.Add(i.Address);
                    return true;
                default:
                    // Unknown instructions (including ordinary memory accesses,
                    // calls and hints) might have effects or mutate a live value.
                    return false;
            }
            if (onPath.Contains(next))
            {
                // Only the failed exclusive store may make a back edge. Since
                // every subsequently-read temporary must be redefined on this
                // path, preserving all ABI inputs proves arbitrary retry counts.
                return (next == firstLoad || next == 0) && scenario == Scenario.StoreFailure && state.Loaded && state.Stored && !state.Exclusive
                    && state.Registers[0] == new Value(Kind.Location, 8)
                    && state.Registers[1] == new Value(Kind.Replacement, bytes)
                    && state.Registers[2] == new Value(Kind.Comparand, bytes)
                    && body[pc].Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ;
            }
            pc = next;
        }
        return false;
    }

    private static bool IsObserved(Value value, Scenario scenario) => value.Kind == Kind.Observed
        || value.Kind == Kind.Comparand && scenario == Scenario.StoreSuccess;
    private static bool? Equal(Value a, Value b, Scenario scenario)
    {
        if (a.Kind == Kind.Unknown || b.Kind == Kind.Unknown) return null;
        if (a.Kind == b.Kind) return a.Kind != Kind.Constant || a.Constant == b.Constant;
        if (a.Kind == Kind.Observed && b.Kind == Kind.Comparand || a.Kind == Kind.Comparand && b.Kind == Kind.Observed)
            return scenario != Scenario.Mismatch;
        return null;
    }
    private static bool? Test(Arm64ConditionCode condition, bool? equal) => condition switch
    {
        Arm64ConditionCode.NONE or Arm64ConditionCode.AL => true,
        Arm64ConditionCode.EQ => equal,
        Arm64ConditionCode.NE => equal.HasValue ? !equal.Value : null,
        _ => null
    };
    private static bool Target(ulong start, ulong target, int count, out int index)
    {
        index = -1;
        if (target < start || (target - start) % 4 != 0 || (target - start) / 4 >= (ulong)count) return false;
        index = (int)((target - start) / 4); return true;
    }
    internal static bool IsFullFence(Arm64Instruction i) => i.Mnemonic == Arm64Mnemonic.DMB
        && i.Op0Kind == Arm64OperandKind.Immediate && i.Op0Imm is 11 or 15;
    private static bool Address(Arm64Instruction i, State state) => i.MemIndexMode == Arm64MemoryIndexMode.Offset
        && i.MemOffset == 0 && i.MemAddendReg == Arm64Register.INVALID && i.MemExtendOrShiftAmount == 0
        && i.MemExtendType == Arm64ExtendType.NONE && i.MemShiftType == Arm64ShiftType.NONE
        && RegisterBytes(i.MemBase) == 8 && Read(state, i.MemBase, out var value) && value.Kind == Kind.Location;
    private static int RegisterNumber(Arm64Register r) => r is >= Arm64Register.X0 and <= Arm64Register.X31
        ? r - Arm64Register.X0 : r is >= Arm64Register.W0 and <= Arm64Register.W31 ? r - Arm64Register.W0 : -1;
    private static int RegisterBytes(Arm64Register r) => r is >= Arm64Register.X0 and <= Arm64Register.X31 ? 8
        : r is >= Arm64Register.W0 and <= Arm64Register.W31 ? 4 : 0;
    private static bool Read(State state, Arm64Register reg, out Value value)
    {
        var number = RegisterNumber(reg);
        value = number == 31 ? Number(0) : number >= 0 ? state.Registers[number] : default;
        var readBytes = RegisterBytes(reg);
        if (value.Kind == Kind.Unknown || readBytes < value.Bytes) return false;
        // The ABI supplies only the W view of a 32-bit argument. Its incoming X
        // high half is unknown until a W definition actually zero-extends it.
        // Reading W does not itself change the physical register's upper bits.
        if (readBytes == 8 && value.Bytes == 4 && !value.ZeroExtended) return false;
        if (readBytes == 4) value = value with { ZeroExtended = true };
        return true;
    }
    private static bool Write(State state, Arm64Register reg, Value value)
    {
        var number = RegisterNumber(reg);
        // Only call-clobbered GPRs are available to a frameless leaf. x18 is a
        // platform register and x19..x30 cannot silently become scratch storage.
        if (number < 0 || number > 17 || RegisterBytes(reg) < value.Bytes) return false;
        state.Registers[number] = RegisterBytes(reg) == 4 ? value with { ZeroExtended = true } : value;
        return true;
    }
}
