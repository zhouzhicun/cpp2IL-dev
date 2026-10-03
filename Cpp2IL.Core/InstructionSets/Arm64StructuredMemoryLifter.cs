using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.InstructionSets;

/// <summary>LD/ST1-4 multiple/single structures and LD1R-4R. Addresses and source lanes precede writeback.</summary>
internal static class Arm64StructuredMemoryLifter
{
    internal static bool TryLift(uint word, ulong address, MethodAnalysisContext context,
        Func<ulong,OpCode,List<IOperand>,Instruction> add, Func<int,Register>? gp=null,
        Func<int,IOperand>? stackMemory=null)
    {
        if ((word & 0xBF000000U) == 0x0D000000U)
            return TryLiftSingle(word, address, context, add, gp, stackMemory);
        // SIMD multiple structures: bit31=0, bits29:24=001100, bit21=0.
        if ((word & 0xBF200000U) != 0x0C000000U) return false;
        var post=(word&0x00800000U)!=0; var load=(word&0x00400000U)!=0;
        var quad=(word&0x40000000U)!=0; var rm=(int)((word>>16)&31);
        if (!post && rm!=0) return false;
        var (repeat,structure)=((word>>12)&15) switch
        {
            0 => (1,4), 2 => (4,1), 4 => (1,3), 6 => (3,1),
            7 => (1,1), 8 => (1,2), 10 => (2,1), _ => (0,0)
        };
        var size=(int)((word>>10)&3); var bytes=1<<size;
        if (repeat==0 || size==3 && !quad && structure!=1) return false;
        var rn=(int)((word>>5)&31); var rt=(int)(word&31);
        if(rn==31 && post && rm!=31)
        {
            add(address,OpCode.NotImplemented,[new StringLiteral("Structured SIMD memory: dynamic SP writeback requires stack-frame analysis.")]);
            return true;
        }
        var registerBytes=quad?16:8; var total=registerBytes*repeat*structure;
        var count=registerBytes/bytes; var t=context.AppContext.SystemTypes; var ordinal=0;
        Register R(string name)=>new(null,name);
        Register Fresh()=>R("STRUCT_MEM_"+ordinal++);
        Instruction Emit(OpCode op,params IOperand[] operands)=>add(address,op,operands.ToList());
        Register Binary(OpCode op,IOperand a,IOperand b)
        {
            var r=Fresh(); var i=Emit(op,r,a,b);
            if(op is OpCode.ShiftLeft or OpCode.ShiftRightUnsigned) i.IntegerShiftWidth=64;
            else i.IntegerArithmeticWidth=64;
            return r;
        }
        gp??=n=>R("X"+n);
        stackMemory??=offset=>new StackOffset(offset);
        var baseRegister=rn==31?R("SP"):gp(rn); var pointer=Fresh();
        if(rn!=31) Emit(OpCode.Move,pointer,baseRegister);
        // Rm may alias Rn. Capture its old value before publishing the updated base.
        IOperand increment=new Immediate(total);
        if(post && rm!=31) { var saved=Fresh(); Emit(OpCode.Move,saved,gp(rm)); increment=saved; }
        var words=new Dictionary<int,Register[]>();
        IOperand Lane(int register,int lane)
        {
            if(!words.TryGetValue(register,out var snapshot))
            {
                snapshot=new Register[quad?4:2];
                for(var n=0;n<snapshot.Length;n++)
                {
                    var part=Fresh(); snapshot[n]=Fresh();
                    Emit(OpCode.ExtractIntegerWord,part,t.SystemUInt32Type,R($"V{register}"+(n<2?"":"_H")),new Immediate(n%2*4));
                    Emit(OpCode.Convert,snapshot[n],t.SystemUInt64Type,part,t.SystemUInt32Type);
                }
                words[register]=snapshot;
            }
            var bit=lane*bytes*8;
            if(bytes==8) return Binary(OpCode.Or,snapshot[bit/32],Binary(OpCode.ShiftLeft,snapshot[bit/32+1],new Immediate(32)));
            IOperand value=snapshot[bit/32];
            if(bit%32!=0) value=Binary(OpCode.ShiftRightUnsigned,value,new Immediate(bit%32));
            return bytes==4?value:Binary(OpCode.And,value,new Immediate((1L<<(bytes*8))-1));
        }
        var results=new Dictionary<int,IOperand[]>(); var offset=0;
        for(var r=0;r<repeat;r++)
        for(var lane=0;lane<count;lane++)
        for(var s=0;s<structure;s++)
        {
            var register=(rt+r*structure+s)%32;
            IOperand memory=rn==31?stackMemory(offset):new MemoryOperand(pointer,addend:offset);
            Instruction transfer;
            if(load)
            {
                var value=Fresh(); transfer=Emit(OpCode.Move,value,memory);
                if(!results.TryGetValue(register,out var halves))
                    results[register]=halves=[new Immediate(0),new Immediate(0)];
                var normalized=Fresh(); Emit(OpCode.Convert,normalized,t.SystemUInt64Type,value,
                    bytes==1?t.SystemByteType:bytes==2?t.SystemUInt16Type:bytes==4?t.SystemUInt32Type:t.SystemUInt64Type);
                var bit=lane*bytes*8; IOperand shifted=normalized;
                if(bit%64!=0) shifted=Binary(OpCode.ShiftLeft,shifted,new Immediate(bit%64));
                halves[bit/64]=Binary(OpCode.Or,halves[bit/64],shifted);
            }
            else transfer=Emit(OpCode.Move,memory,Lane(register,lane));
            transfer.MemoryAccessSize=bytes;
            transfer.NativeMemoryAccess=new(bytes,64,false,false,false);
            transfer.NativeMemoryLane=new(total,offset,bytes,false);
            offset+=bytes;
        }
        foreach(var (register,halves) in results)
        {
            Emit(OpCode.Move,R($"V{register}"),halves[0]);
            Emit(OpCode.Move,R($"V{register}_L"),halves[0]);
            Emit(OpCode.Move,R($"V{register}_H"),halves[1]);
        }
        if(post)
        {
            if(rn==31) Emit(OpCode.ShiftStack,increment);
            else Emit(OpCode.Add,baseRegister,pointer,increment).IntegerArithmeticWidth=64;
        }
        return true;
    }

    private static bool TryLiftSingle(uint word, ulong address, MethodAnalysisContext context,
        Func<ulong,OpCode,List<IOperand>,Instruction> add, Func<int,Register>? gp,
        Func<int,IOperand>? stackMemory)
    {
        var post=(word&0x00800000U)!=0; var load=(word&0x00400000U)!=0;
        var q=(int)((word>>30)&1); var r=(int)((word>>21)&1); var rm=(int)((word>>16)&31);
        var opcode=(int)((word>>13)&7); var s=(int)((word>>12)&1); var size=(int)((word>>10)&3);
        if(!post && rm!=0) return false;
        var scale=opcode>>1; var structure=((opcode&1)<<1|r)+1;
        var replicate=scale==3; var lane=0;
        if(replicate)
        {
            if(!load || s!=0) return false;
            scale=size;
        }
        else switch(scale)
        {
            case 0: lane=q*8+s*4+size; break;
            case 1:
                if((size&1)!=0) return false;
                lane=q*4+s*2+(size>>1); break;
            case 2:
                if((size&2)!=0) return false;
                if((size&1)==0) lane=q*2+s;
                else { if(s!=0) return false; lane=q; scale=3; }
                break;
        }
        var rn=(int)((word>>5)&31); var rt=(int)(word&31); var bytes=1<<scale;
        if(rn==31 && post && rm!=31)
        {
            add(address,OpCode.NotImplemented,[new StringLiteral("Structured SIMD memory: dynamic SP writeback requires stack-frame analysis.")]);
            return true;
        }
        var t=context.AppContext.SystemTypes; var ordinal=0;
        Register R(string name)=>new(null,name);
        Register Fresh()=>R("SINGLE_STRUCT_MEM_"+ordinal++);
        Instruction Emit(OpCode op,params IOperand[] operands)=>add(address,op,operands.ToList());
        Register Binary(OpCode op,IOperand a,IOperand b)
        {
            var result=Fresh(); var instruction=Emit(op,result,a,b);
            if(op is OpCode.ShiftLeft or OpCode.ShiftRightUnsigned) instruction.IntegerShiftWidth=64;
            else instruction.IntegerArithmeticWidth=64;
            return result;
        }
        gp??=n=>R("X"+n); stackMemory??=offset=>new StackOffset(offset);
        var baseRegister=rn==31?R("SP"):gp(rn); var pointer=Fresh();
        if(rn!=31) Emit(OpCode.Move,pointer,baseRegister);
        var total=bytes*structure; IOperand increment=new Immediate(total);
        // Address and register increment are both the values before this instruction.
        if(post && rm!=31) { var saved=Fresh(); Emit(OpCode.Move,saved,gp(rm)); increment=saved; }
        var results=new Dictionary<int,IOperand[]>();
        IOperand Half(int register,int half)
        {
            var words=new Register[2];
            for(var n=0;n<2;n++)
            {
                var part=Fresh(); words[n]=Fresh();
                Emit(OpCode.ExtractIntegerWord,part,t.SystemUInt32Type,R($"V{register}"+(half==0?"":"_H")),new Immediate(n*4));
                Emit(OpCode.Convert,words[n],t.SystemUInt64Type,part,t.SystemUInt32Type);
            }
            return Binary(OpCode.Or,words[0],Binary(OpCode.ShiftLeft,words[1],new Immediate(32)));
        }
        var bit=lane*bytes*8; var bitInHalf=bit%64;
        var laneMask=bytes==8?ulong.MaxValue:(1UL<<(bytes*8))-1;
        for(var n=0;n<structure;n++)
        {
            var register=(rt+n)%32; var offset=n*bytes;
            IOperand memory=rn==31?stackMemory(offset):new MemoryOperand(pointer,addend:offset);
            Instruction transfer;
            if(load)
            {
                var loaded=Fresh(); transfer=Emit(OpCode.Move,loaded,memory);
                var value=Fresh(); Emit(OpCode.Convert,value,t.SystemUInt64Type,loaded,
                    bytes==1?t.SystemByteType:bytes==2?t.SystemUInt16Type:bytes==4?t.SystemUInt32Type:t.SystemUInt64Type);
                IOperand[] halves;
                if(replicate)
                {
                    IOperand repeated=value;
                    for(var shift=bytes*8;shift<64;shift+=bytes*8)
                        repeated=Binary(OpCode.Or,repeated,Binary(OpCode.ShiftLeft,value,new Immediate(shift)));
                    // A 64-bit replicate result clears bits 127:64. Q is not a lane index here.
                    halves=[repeated,q==0?new Immediate(0):repeated];
                }
                else
                {
                    // Single-lane forms always update a 128-bit register. Q selects the lane;
                    // in particular Q=0 must preserve the unselected upper 64 bits.
                    halves=[Half(register,0),Half(register,1)];
                    var preserved=Binary(OpCode.And,halves[bit/64],new Immediate(unchecked((long)~(laneMask<<bitInHalf))));
                    IOperand inserted=bitInHalf==0?value:Binary(OpCode.ShiftLeft,value,new Immediate(bitInHalf));
                    halves[bit/64]=Binary(OpCode.Or,preserved,inserted);
                }
                results[register]=halves;
            }
            else
            {
                IOperand value=Half(register,bit/64);
                if(bitInHalf!=0) value=Binary(OpCode.ShiftRightUnsigned,value,new Immediate(bitInHalf));
                if(bytes!=8) value=Binary(OpCode.And,value,new Immediate(unchecked((long)laneMask)));
                transfer=Emit(OpCode.Move,memory,value);
            }
            transfer.MemoryAccessSize=bytes;
            transfer.NativeMemoryAccess=new(bytes,64,false,false,false);
            transfer.NativeMemoryLane=new(total,offset,bytes,false);
        }
        foreach(var (register,halves) in results)
        {
            Emit(OpCode.Move,R($"V{register}"),halves[0]);
            Emit(OpCode.Move,R($"V{register}_L"),halves[0]);
            Emit(OpCode.Move,R($"V{register}_H"),halves[1]);
        }
        if(post)
        {
            if(rn==31) Emit(OpCode.ShiftStack,increment);
            else Emit(OpCode.Add,baseRegister,pointer,increment).IntegerArithmeticWidth=64;
        }
        return true;
    }
}
