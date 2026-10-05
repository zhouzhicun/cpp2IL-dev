using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;
using LibCpp2IL.Elf;

namespace Cpp2IL.Core.Utils;

/// <summary>A leaf pointer consumer whose memory addresses are bounded module
/// addresses, never the caller's pointer. Global writes are real effects; this
/// certificate authorizes frame isolation, never deleting the call.</summary>
internal static class Arm64GlobalMemoryOnlyProof
{
    private readonly record struct Range(ulong Min,ulong Max,bool Module=false,bool Pointer=false,int Origin=-1,uint Inputs=0);
    // -1: independent of incoming pointers; -2: conflicting pointer origins.
    internal sealed record Exit(IReadOnlyList<int> Sources,IReadOnlyList<uint> Inputs);
    internal static bool Find(ApplicationAnalysisContext app,ulong target)
        => FindExit(app,target)!=null;

    internal static Exit? FindExit(ApplicationAnalysisContext app,ulong target)
    {
        const string key="Arm64GlobalMemoryOnlyProof.Exits";
        Dictionary<ulong,Exit?> cache;
        lock(app)
        {
            cache=app.GetExtraData<Dictionary<ulong,Exit?>>(key)??new();
            app.PutExtraData(key,cache);
        }
        lock(cache) return FindLocked();
        Exit? FindLocked()
        {
        if(cache.TryGetValue(target,out var result))return result;
        cache[target]=null;var prober=Arm64FunctionBoundaryProber.GetOrCreate(app);var entry=target;var seen=new HashSet<ulong>();
        for(var depth=0;depth<8 && seen.Add(entry);depth++)
        {
            var boundary=prober.Probe(entry);
            if(boundary.UnwindIssue!=null || boundary.Unwind is not {ExceptionDataIssue:null,ActionDataIssue:null} frame
                || frame.Start!=entry || frame.End-entry is 0 or >512 || frame.CallSites.Count!=0
                || !app.Binary.TryMapVirtualAddressToRaw(entry,out var raw) || raw<0 || raw+(long)(frame.End-entry)>app.Binary.RawLength)return null;
            var bytes=app.Binary.GetRawBinaryContent().Slice((int)raw,(int)(frame.End-entry)).ToArray();
            if(bytes.Length==4 && BitConverter.ToUInt32(bytes) is var bits && (bits&0xfc000000)==0x14000000)
            {entry=unchecked((ulong)((long)entry+((long)((int)(bits<<6)>>6)<<2)));continue;}
            var code=Disassembler.Disassemble(bytes,entry,new(true,true,false)).ToList();
            return cache[target]=DescribeExit(code,a=>BitConverter.ToUInt32(bytes,(int)(a-entry)),(start,end)=>end>start
                && end-start<=1024*1024 && (app.Binary is ElfFile elf ? elf.IsMappedVirtualRange(start,end-start)
                    :app.Binary.TryMapVirtualAddressToRaw(start,out var first)
                        && app.Binary.TryMapVirtualAddressToRaw(end-1,out var last) && last-first==(long)(end-start-1)));
        }
        return null;
        }
    }

    internal static bool Describe(IReadOnlyList<Arm64Instruction> code,Func<ulong,uint> word,Func<ulong,ulong,bool> moduleRange)
        =>DescribeExit(code,word,moduleRange)!=null;

    internal static Exit? DescribeExit(IReadOnlyList<Arm64Instruction> code,Func<ulong,uint> word,Func<ulong,ulong,bool> moduleRange)
    {
        if(code.Count is 0 or >128 || code.Where((i,n)=>i.Address!=code[0].Address+(ulong)n*4).Any())return null;
        var frame=new ElfUnwindIndex.Frame(0,code[0].Address,code[^1].Address+4,0,[],null);
        var graph=NativeExceptionRegionGraph.Describe(frame,null,code,new Dictionary<ulong,NativeExceptionCall>());
        if(!graph.IsComplete)return null;
        var states=new Range[]?[code.Count];var initial=Enumerable.Range(0,31).Select(r=>new Range(0,ulong.MaxValue,Pointer:true,Origin:r,Inputs:1U<<r)).ToArray();
        states[0]=initial;
        var pending=new Queue<int>();pending.Enqueue(0);var queued=new bool[code.Count];queued[0]=true;var work=0;var memory=false;
        while(pending.TryDequeue(out var n))
        {
            if(++work>4096)return null;
            queued[n]=false;var values=(Range[])states[n]!.Clone();var i=code[n];var bits=word(i.Address);
            Range Get(Arm64Register r)=>r is >=Arm64Register.X0 and <=Arm64Register.X30?values[r-Arm64Register.X0]
                :r is >=Arm64Register.W0 and <=Arm64Register.W30?Narrow(values[r-Arm64Register.W0])
                :r is Arm64Register.X31 or Arm64Register.W31?new(0,0):new(0,ulong.MaxValue);
            void Set(Arm64Register r,Range range)
            {
                if(r is >=Arm64Register.X0 and <=Arm64Register.X30)values[r-Arm64Register.X0]=range;
                else if(r is >=Arm64Register.W0 and <=Arm64Register.W30)values[r-Arm64Register.W0]=Narrow(range);
            }
            switch(i.Mnemonic)
            {
                case Arm64Mnemonic.ADRP:
                    var page=unchecked((ulong)((long)(i.Address&~0xfffUL)+i.Op1Imm));Set(i.Op0Reg,new(page,page,Module:true));break;
                case Arm64Mnemonic.MOV:
                    if(i.Op1Kind==Arm64OperandKind.Immediate)Set(i.Op0Reg,new((ulong)i.Op1Imm,(ulong)i.Op1Imm));
                    else if(i.Op1Kind==Arm64OperandKind.Register)Set(i.Op0Reg,Get(i.Op1Reg));else return null;
                    break;
                case Arm64Mnemonic.MOVK:
                    var previous=Get(i.Op0Reg);var shift=(int)((bits>>21)&3)*16;
                    if(previous.Min!=previous.Max || previous.Pointer || previous.Module)return null;
                    var constant=(previous.Min&~(0xffffUL<<shift))|((ulong)((bits>>5)&0xffff)<<shift);
                    Set(i.Op0Reg,new(constant,constant));break;
                case Arm64Mnemonic.UBFX:
                    if(i.Op2Kind!=Arm64OperandKind.Immediate || i.Op3Kind!=Arm64OperandKind.Immediate || i.Op3Imm is <=0 or >16)return null;
                    Set(i.Op0Reg,new(0,(1UL<<(int)i.Op3Imm)-1));break;
                case Arm64Mnemonic.LSR:
                    if(i.Op2Kind!=Arm64OperandKind.Immediate || i.Op2Imm is <=0 or >=64)return null;
                    Set(i.Op0Reg,new(0,Get(i.Op1Reg).Max>>(int)i.Op2Imm));break;
                case Arm64Mnemonic.LSL:
                    if(Get(i.Op1Reg) is not {Min:1,Max:1,Pointer:false,Module:false}
                        || Get(i.Op2Reg).Pointer || Get(i.Op2Reg).Module)return null;
                    Set(i.Op0Reg,new(0,ulong.MaxValue));break;
                case Arm64Mnemonic.ADD:
                    var left=Get(i.Op1Reg);var right=i.Op2Kind==Arm64OperandKind.Immediate?new Range((ulong)i.Op2Imm,(ulong)i.Op2Imm):Get(i.Op2Reg);
                    var amount=i.FinalOpShiftType==Arm64ShiftType.LSL?(int)i.Op3Imm:0;
                    if(left.Pointer || right.Pointer || left.Module&&right.Module || amount is <0 or >4
                        || i.FinalOpExtendType!=Arm64ExtendType.NONE || i.FinalOpShiftType is not (Arm64ShiftType.NONE or Arm64ShiftType.LSL)
                        || i.Op2Kind==Arm64OperandKind.Immediate && (bits&(1U<<22))!=0
                        || right.Max>(ulong.MaxValue>>amount) || left.Max>ulong.MaxValue-(right.Max<<amount))return null;
                    Set(i.Op0Reg,new(left.Min+(right.Min<<amount),left.Max+(right.Max<<amount),left.Module||right.Module));break;
                case Arm64Mnemonic.LDR:
                case Arm64Mnemonic.LDXR:
                case Arm64Mnemonic.STXR:
                    var address=Get(i.MemBase);var width=Arm64MemoryAccessWidth.Of(i);
                    if(i.Mnemonic is Arm64Mnemonic.LDXR or Arm64Mnemonic.STXR)width=i.Mnemonic==Arm64Mnemonic.STXR
                        ?i.Op1Reg is >=Arm64Register.X0 and <=Arm64Register.X30?8:4:i.Op0Reg is >=Arm64Register.X0 and <=Arm64Register.X30?8:4;
                    if(!address.Module || address.Pointer || width==0 || i.MemIndexMode!=Arm64MemoryIndexMode.Offset
                        || i.MemAddendReg!=Arm64Register.INVALID || i.MemOffset<0 || address.Max>ulong.MaxValue-(ulong)i.MemOffset-(ulong)width
                        || !moduleRange(address.Min+(ulong)i.MemOffset,address.Max+(ulong)i.MemOffset+(ulong)width))return null;
                    if(i.Mnemonic==Arm64Mnemonic.STXR && (Get(i.Op1Reg).Pointer || Get(i.Op1Reg).Module))return null;
                    Set(i.Op0Reg,new(0,i.Op0Reg is >=Arm64Register.W0 and <=Arm64Register.W30?uint.MaxValue:ulong.MaxValue));memory=true;break;
                case Arm64Mnemonic.ORR:
                    if(Get(i.Op1Reg).Pointer || Get(i.Op1Reg).Module || Get(i.Op2Reg).Pointer || Get(i.Op2Reg).Module)return null;
                    Set(i.Op0Reg,new(0,ulong.MaxValue));break;
                case Arm64Mnemonic.CBZ:
                case Arm64Mnemonic.CBNZ:break;
                case Arm64Mnemonic.RET:
                    if(i.Op0Reg is not (Arm64Register.X30 or Arm64Register.INVALID))return null;
                    break;
                default:return null;
            }
            foreach(var at in graph.Nodes[i.Address].Successors)
            {
                var next=(int)((at-code[0].Address)/4);var changed=false;
                if(states[next] is not { } old){states[next]=(Range[])values.Clone();changed=true;}
                else for(var r=0;r<31;r++)
                {
                    var merged=new Range(Math.Min(old[r].Min,values[r].Min),Math.Max(old[r].Max,values[r].Max),
                        old[r].Module&&values[r].Module,old[r].Pointer||values[r].Pointer,
                        old[r].Origin==values[r].Origin?old[r].Origin:-2,old[r].Inputs|values[r].Inputs);
                    if(merged!=old[r]){old[r]=merged;changed=true;}
                }
                if(changed&&!queued[next]){pending.Enqueue(next);queued[next]=true;}
            }
        }
        var returns=code.Select((i,n)=>(i,n)).Where(p=>p.i.Mnemonic==Arm64Mnemonic.RET&&states[p.n]!=null).ToArray();
        if(!memory || returns.Length==0)return null;
        var sources=new int[31];var inputs=new uint[31];
        for(var r=0;r<31;r++)
        {
            var origins=returns.Select(p=>states[p.n]![r]).Select(v=>v.Pointer?v.Origin:-1).Distinct().ToArray();
            sources[r]=origins.Length==1?origins[0]:-2;
            inputs[r]=returns.Select(p=>states[p.n]![r]).Aggregate(0U,(mask,v)=>mask|v.Inputs);
        }
        return new(Array.AsReadOnly(sources),Array.AsReadOnly(inputs));
    }

    private static Range Narrow(Range range)=>range.Min==range.Max
        ?range with{Min=(uint)range.Min,Max=(uint)range.Max,Module=false,Origin=range.Pointer?-2:range.Origin}
        :range with{Min=0,Max=Math.Min(range.Max,uint.MaxValue),Module=false,Origin=range.Pointer?-2:range.Origin};
}
