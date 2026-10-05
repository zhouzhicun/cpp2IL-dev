using System;
using System.Collections.Generic;
using System.Linq;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

internal static partial class Arm64MonitorFinally
{
    // Direct frame flag + callee-saved receiver, with separate managed/foreign
    // cleanup paths. All addresses, slots, receivers and ABI targets are evidence,
    // never sample constants. This family has one lock region; nested locks reject.
    internal static MonitorFinallyProof? DescribeDirect(IReadOnlyList<Arm64Instruction> code,ElfUnwindIndex.Frame frame,
        Func<ulong,string?> name,Func<ulong,bool,bool> monitor,Func<ulong,ulong,bool> rethrow,
        Func<ulong,bool> resume,Func<ulong,bool> terminate,Func<ulong,bool> noReturn,Func<ulong,uint> word)
    {
        if(frame.ExceptionDataIssue!=null || frame.ActionDataIssue!=null || code.Count<32
            || code[0].Address!=frame.Start || code[^1].Address+4!=frame.End
            || code.Where((i,n)=>i.Address!=frame.Start+(ulong)n*4).Any())return null;
        var all=frame.CallSites.OrderBy(s=>s.Start).ToArray();
        for(var n=0;n<all.Length;n++)if(all[n].Start<frame.Start||all[n].End>frame.End||all[n].End<=all[n].Start
            ||all[n].LandingPad!=0&&(all[n].LandingPad<frame.Start||all[n].LandingPad>=frame.End)
            ||n>0&&all[n-1].End>all[n].Start)return null;
        var regions=frame.CallSites.Where(r=>r.LandingPad!=0).OrderBy(r=>r.Start).ToArray();
        if(regions.Length<4)return null;
        var first=regions.Min(r=>r.LandingPad);var primary=regions.Where(r=>r.End<=first).ToArray();
        ulong common=0,type=0;
        Arm64Instruction? At(ulong a)=>a>=frame.Start && a<frame.End && (a&3)==0?code[(int)((a-frame.Start)/4)]:null;
        foreach(var r in primary)
        {
            if(!frame.ActionChains.TryGetValue(r.Action,out var actions) || actions.Count!=2
                || actions[0].TypeFilter!=1 || actions[0].TypeInfo is not >0 || !actions[1].IsCleanup)return null;
            var at=r.LandingPad;var seen=new HashSet<ulong>();
            while(At(at) is { } b && Unconditional(b)&&seen.Add(at))at=b.BranchTarget;
            if(common!=0 && common!=at || type!=0 && type!=actions[0].TypeInfo)return null;
            common=at;type=actions[0].TypeInfo.Value;
        }
        if(common==0 || common<first || common>=frame.End || frame.End-common!=88)return null;
        var h=code.Skip((int)((common-frame.Start)/4)).ToArray();
        var native=h[0].Op0Reg;var exception=h[5].Op0Reg;
        bool Saved(Arm64Register r)=>r>=Arm64Register.X19&&r<=Arm64Register.X28;
        bool Call(Arm64Instruction i,string s)=>i.Mnemonic==Arm64Mnemonic.BL&&name(i.BranchTarget)==s;
        bool ZeroBranch(Arm64Instruction i,Arm64Mnemonic mnemonic,Arm64Register r,ulong target)
            =>i.Mnemonic==mnemonic&&i.Op0Reg==r&&unchecked((ulong)((long)i.Address+i.Op1Imm))==target;
        if(!Saved(native)||!Saved(exception)||native==exception
            || !Move(h[0],native,Arm64Register.X0)||!Compare(h[1],Arm64Register.W1,1)
            || !Conditional(h[2],Arm64ConditionCode.NE,h[8].Address)||!Move(h[3],Arm64Register.X0,native)
            || !Call(h[4],"__cxa_begin_catch")||!Memory(h[5],Arm64Mnemonic.LDR,exception,Arm64Register.X0,0)
            || !Call(h[6],"__cxa_end_catch")||!Unconditional(h[7])
            || !Move(h[8],exception,Arm64Register.X31)||!Unconditional(h[9])||h[9].BranchTarget!=h[11].Address
            || !Move(h[10],native,Arm64Register.X0))return null;
        var cleanup=h[7].BranchTarget;var slot=h[11].MemOffset;var receiver=h[13].Op1Reg;
        if(!Saved(receiver)||receiver==native||receiver==exception||slot<0||cleanup<frame.Start+4||cleanup+24>=first)return null;
        var c=code.Skip((int)((cleanup-frame.Start)/4)-1).Take(7).ToArray();
        if(c.Length!=7||!Memory(c[1],Arm64Mnemonic.LDRB,Arm64Register.W8,Arm64Register.X31,slot)
            ||!ZeroBranch(c[2],Arm64Mnemonic.CBZ,Arm64Register.W8,c[6].Address)
            ||!Move(c[3],Arm64Register.X0,receiver)||!Move(c[4],Arm64Register.X1,Arm64Register.X31)
            ||c[5].Mnemonic!=Arm64Mnemonic.BL||!monitor(c[5].BranchTarget,false)
            ||c[6].Mnemonic!=Arm64Mnemonic.CBNZ||c[6].Op0Reg!=exception)return null;
        var rethrowAt=unchecked((ulong)((long)c[6].Address+c[6].Op1Imm));
        if(At(rethrowAt) is not { } r0||!Move(r0,Arm64Register.X0,exception)
            ||At(rethrowAt+4) is not {Mnemonic:Arm64Mnemonic.BL} r1||!rethrow(r1.BranchTarget,type))return null;
        if(!Memory(h[11],Arm64Mnemonic.LDRB,Arm64Register.W8,Arm64Register.X31,slot)
            ||!ZeroBranch(h[12],Arm64Mnemonic.CBZ,Arm64Register.W8,h[16].Address)
            ||!Move(h[13],Arm64Register.X0,receiver)||!Move(h[14],Arm64Register.X1,Arm64Register.X31)
            ||h[15].Mnemonic!=Arm64Mnemonic.BL||h[15].BranchTarget!=c[5].BranchTarget
            ||!ZeroBranch(h[16],Arm64Mnemonic.CBNZ,exception,h[19].Address)
            ||!Move(h[17],Arm64Register.X0,native)||h[18].Mnemonic!=Arm64Mnemonic.BL||!resume(h[18].BranchTarget)
            ||!Move(h[19],Arm64Register.X0,exception)||h[20].Mnemonic!=Arm64Mnemonic.BL||!rethrow(h[20].BranchTarget,type)
            ||h[21].Mnemonic!=Arm64Mnemonic.BL||!terminate(h[21].BranchTarget))return null;
        var secondary=regions.Except(primary).ToArray();
        if(secondary.Length!=3||secondary[0].Start!=h[6].Address||secondary[0].End!=h[7].Address
            ||secondary[0].LandingPad!=h[10].Address||secondary[0].Action!=0)return null;
        foreach(var (s,start,end) in new[]{(secondary[1],h[13].Address,h[16].Address),(secondary[2],h[19].Address,h[21].Address)})
            if(s.Start!=start||s.End!=end||s.LandingPad!=h[21].Address
                ||!frame.ActionChains.TryGetValue(s.Action,out var a)||a.Count!=1||!a[0].IsCatchAll)return null;
        var enters=code.Where(i=>i.Mnemonic==Arm64Mnemonic.BL&&monitor(i.BranchTarget,true)).ToArray();
        if(enters.Length!=1)return null;
        var enter=enters[0];var e=(int)((enter.Address-frame.Start)/4);
        if(e<4||!Memory(code[e-4],Arm64Mnemonic.STRB,Arm64Register.W31,Arm64Register.X31,slot)
            ||!StackAddress(code[e-3],Arm64Register.X1)||code[e-3].Op2Imm!=slot
            ||!Move(code[e-2],Arm64Register.X0,receiver)||!Move(code[e-1],Arm64Register.X2,Arm64Register.X31))return null;
        if(code[0].Mnemonic!=Arm64Mnemonic.SUB||code[0].Op0Reg!=Arm64Register.X31||code[0].Op1Reg!=Arm64Register.X31
            ||code[0].Op2Kind!=Arm64OperandKind.Immediate||code[0].Op2Imm<=slot||code[0].Op2Imm>4096)return null;
        foreach(var i in code.Where(i=>i.Address<first))
        {
            if(i.Mnemonic is Arm64Mnemonic.BR or Arm64Mnemonic.BC)return null;
            ulong destination=i.Mnemonic switch {Arm64Mnemonic.B=>i.BranchTarget,
                Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ=>unchecked((ulong)((long)i.Address+i.Op1Imm)),
                Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ=>unchecked((ulong)((long)i.Address+i.Op2Imm)),_=>0};
            if(destination>code[e-4].Address&&destination<=enter.Address)return null;
            if(i.Address>=enter.Address||i.Address==code[0].Address)continue;
            if(i.Op0Reg==Arm64Register.X31&&i.Mnemonic is Arm64Mnemonic.ADD or Arm64Mnemonic.SUB or Arm64Mnemonic.MOV
                ||i.MemBase==Arm64Register.X31&&i.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex)return null;
            if(i.Address!=code[e-3].Address && i.Op1Reg==Arm64Register.X31
                && (i.Mnemonic==Arm64Mnemonic.ADD || i.Mnemonic==Arm64Mnemonic.MOV&&(word(i.Address)&0x7fffffe0U)!=0x2a1f03e0U))return null;
        }
        var epilogue=code.Where(i=>i.Address>c[6].Address&&i.Address<rethrowAt).TakeWhile(i=>i.Mnemonic!=Arm64Mnemonic.RET).ToArray();
        var ret=c[6].Address+4+(ulong)epilogue.Length*4;
        if(epilogue.Length==0||epilogue.Any(i=>!Epilogue(i))||At(ret) is not {Mnemonic:Arm64Mnemonic.RET})return null;
        var pending=new Stack<(ulong Address,bool Cleared)>();var visited=new HashSet<(ulong,bool)>();pending.Push((enter.Address,false));
        while(pending.TryPop(out var current))
        {
            var (at,cleared)=current;
            if(at==cleanup){if(!cleared)return null;continue;}
            if(!visited.Add(current))continue;
            if(at<enter.Address||at>=first||At(at) is not { } i)return null;
            if(Arm64TransparentFinally.Writes(i,exception))cleared=Move(i,exception,Arm64Register.X31);
            if(Arm64TransparentFinally.Writes(i,receiver))return null;
            if(i.MemBase==Arm64Register.X31 && i.Mnemonic is Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH
                or Arm64Mnemonic.STUR or Arm64Mnemonic.STURB or Arm64Mnemonic.STURH or Arm64Mnemonic.STP or Arm64Mnemonic.STNP)return null;
            if(i.Op0Reg==Arm64Register.X31&&i.Mnemonic is Arm64Mnemonic.ADD or Arm64Mnemonic.SUB or Arm64Mnemonic.MOV)return null;
            if(i.MemBase==Arm64Register.X31&&i.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex)return null;
            if(i.Op1Reg==Arm64Register.X31 && (i.Mnemonic==Arm64Mnemonic.ADD
                ||i.Mnemonic==Arm64Mnemonic.MOV&&(word(i.Address)&0x7fffffe0U)!=0x2a1f03e0U))return null;
            if(i.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
            {if(!primary.Any(s=>at>=s.Start&&at<s.End))return null;if(i.Mnemonic==Arm64Mnemonic.BL&&noReturn(i.BranchTarget))continue;}
            if(i.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.BR or Arm64Mnemonic.BC)return null;
            if(i.Mnemonic==Arm64Mnemonic.B){pending.Push((i.BranchTarget,cleared));if(Unconditional(i))continue;}
            if(i.Mnemonic is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ)pending.Push((unchecked((ulong)((long)at+i.Op1Imm)),cleared));
            if(i.Mnemonic is Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ)pending.Push((unchecked((ulong)((long)at+i.Op2Imm)),cleared));
            pending.Push((at+4,cleared));
        }
        return new(enter.Address,cleanup,c[5].Address,ret,common,slot,-1){CompleteNativeContract=true};
    }
}
