using System;
using System.Collections.Generic;
using System.Linq;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// One normal-CFG fixed point for immutable inputs captured by exception entries.
/// Values are register facts, not mutable memory snapshots. An exceptional edge
/// captures callee-saved registers at its call; secondary cleanup carries its
/// own symbolic state in the handler interpreter.
/// </summary>
internal sealed class NativeExceptionEntryState
{
    private enum Kind { Unknown, Page, Constant, Argument }
    private readonly record struct Value(Kind Kind, ulong Number = 0);
    private readonly IReadOnlyList<Arm64Instruction> _code;
    private readonly Value[]?[] _before;
    internal int WorkItems { get; }
    private NativeExceptionEntryState(IReadOnlyList<Arm64Instruction> code, Value[]?[] before, int work)
    { _code = code; _before = before; WorkItems = work; }

    internal ulong? Constant(IReadOnlyList<ulong> uses, Arm64Register captured)
        => Agree(uses, captured) is { Kind: Kind.Constant } value ? value.Number : null;

    internal bool Argument(IReadOnlyList<ulong> uses, Arm64Register incoming, Arm64Register captured)
        => incoming is >= Arm64Register.X0 and <= Arm64Register.X7
            && Agree(uses, captured) is { Kind: Kind.Argument } value && value.Number == (ulong)(incoming-Arm64Register.X0);

    private Value? Agree(IReadOnlyList<ulong> uses, Arm64Register captured)
    {
        if (uses.Count == 0 || captured is < Arm64Register.X19 or > Arm64Register.X28) return null;
        Value? agreed = null;
        foreach (var at in uses)
        {
            if (at < _code[0].Address || (at-_code[0].Address)%4 != 0
                || (at-_code[0].Address)/4 >= (ulong)_before.Length
                || _before[(int)((at-_code[0].Address)/4)] is not { } registers) return null;
            var value=registers[captured-Arm64Register.X0];
            if (value.Kind==Kind.Unknown || agreed is { } prior && prior!=value) return null;
            agreed=value;
        }
        return agreed;
    }

    internal static NativeExceptionEntryState? Describe(IReadOnlyList<Arm64Instruction> code,
        NativeExceptionRegionGraph graph, Func<ulong, ulong?> readOnlyPointer, int workBudget = 262144)
    {
        if (!graph.IsComplete || code.Count==0 || code.Count>4096
            || code.Where((i,n)=>i.Address!=code[0].Address+(ulong)n*4 || !graph.Nodes.ContainsKey(i.Address)).Any()) return null;
        var before=new Value[]?[code.Count]; var pending=new Queue<int>(); var queued=new bool[code.Count];
        before[0]=new Value[31];
        for(var r=0;r<8;r++) before[0]![r]=new(Kind.Argument,(ulong)r);
        pending.Enqueue(0); queued[0]=true; var work=0;
        while(pending.TryDequeue(out var n))
        {
            if(++work>workBudget) return null;
            queued[n]=false;
            var state=(Value[])before[n]!.Clone(); var i=code[n];
            if(!Arm64TransparentFinally.KnownEffects(i)) return null;
            Value Get(Arm64Register r)=>r is >= Arm64Register.X0 and <= Arm64Register.X30 ? state[r-Arm64Register.X0] : default;
            var result=default(Value);
            if(i.Mnemonic==Arm64Mnemonic.MOV && i.Op1Kind==Arm64OperandKind.Register && i.Op2Kind==Arm64OperandKind.None)
                result=Get(i.Op1Reg); // A W write cannot preserve a pointer or an argument identity.
            else if(i.Mnemonic==Arm64Mnemonic.ADRP)
                result=new(Kind.Page,unchecked((ulong)((long)(i.Address&~0xfffUL)+i.Op1Imm)));
            else if(i.Mnemonic==Arm64Mnemonic.ADD && i.Op2Kind==Arm64OperandKind.Immediate
                && i.Op3Kind==Arm64OperandKind.None && i.FinalOpShiftType==Arm64ShiftType.NONE
                && i.FinalOpExtendType==Arm64ExtendType.NONE
                && Get(i.Op1Reg) is { Kind: Kind.Page or Kind.Constant } basis)
                result=new(Kind.Constant,unchecked(basis.Number+(ulong)i.Op2Imm));
            else if(i.Mnemonic==Arm64Mnemonic.LDR && i.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30
                && i.MemIndexMode==Arm64MemoryIndexMode.Offset && i.MemAddendReg==Arm64Register.INVALID
                && Get(i.MemBase) is { Kind: Kind.Page or Kind.Constant } pointer
                && readOnlyPointer(unchecked(pointer.Number+(ulong)i.MemOffset)) is { } value)
                result=new(Kind.Constant,value);

            for(var r=Arm64Register.X0;r<=Arm64Register.X30;r++)
                if(Arm64TransparentFinally.Writes(i,r)) state[r-Arm64Register.X0]=default;
            if(i.Op0Reg is >= Arm64Register.X0 and <= Arm64Register.X30 && Arm64TransparentFinally.Writes(i,i.Op0Reg))
                state[i.Op0Reg-Arm64Register.X0]=result;
            if(i.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
            { Array.Clear(state,0,19);state[30]=default; }
            foreach(var at in graph.Nodes[i.Address].Successors)
            {
                if(at<code[0].Address || (at-code[0].Address)%4!=0 || (at-code[0].Address)/4>=(ulong)code.Count) return null;
                var next=(int)((at-code[0].Address)/4);var changed=false;
                if(before[next] is not { } previous) { before[next]=(Value[])state.Clone();changed=true; }
                else for(var r=0;r<31;r++)
                    if(previous[r].Kind!=Kind.Unknown && previous[r]!=state[r]) { previous[r]=default;changed=true; }
                if(changed && !queued[next]) { pending.Enqueue(next);queued[next]=true; }
            }
        }
        return new(code,before,work);
    }
}
