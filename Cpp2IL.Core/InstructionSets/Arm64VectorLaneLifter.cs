using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.InstructionSets;

/// <summary>Lane permutations, narrowing and integer reductions with complete source snapshots.</summary>
internal static class Arm64VectorLaneLifter
{
    internal static bool TryLift(uint word, ulong address, MethodAnalysisContext context,
        Func<ulong,OpCode,List<IOperand>,Instruction> add)
    {
        var permute = word & 0xBF20FC00U;
        var permutation = permute is 0x0E001800U or 0x0E005800U or 0x0E002800U or 0x0E006800U or 0x0E003800U or 0x0E007800U;
        var extract = (word & 0xBFE08400U) == 0x2E000000U;
        var unary = word & 0xBF3FFC00U;
        var narrow = unary == 0x0E212800U; // XTN/XTN2; saturating forms require FPSR.QC too.
        var reduction = unary is 0x0E31B800U or 0x0E30A800U or 0x2E30A800U or 0x0E31A800U or 0x2E31A800U
            or 0x0E303800U or 0x2E303800U;
        if (!permutation && !extract && !narrow && !reduction) return false;
        var quad = (word & 0x40000000U) != 0; var size = (int)((word>>22)&3); var bits = 8<<size;
        var count = (quad?128:64)/bits; var immediate = (int)((word>>11)&15);
        if (permutation && size==3 && !quad || extract && !quad && immediate>=8
            || narrow && size==3 || reduction && (size==3 || size==2 && !quad)) return false;
        var t=context.AppContext.SystemTypes; var rd=word&31; var rn=(word>>5)&31; var rm=(word>>16)&31;
        // Preserve word-lane provenance before lowering to integer bits. Managed float
        // aggregates may contain only the lanes actually consumed by the method; eagerly
        // extracting all four words would require nonexistent padding fields.
        var helpers=context.DeclaringType?.DeclaringAssembly.GetTypeByFullName(IlGenerator.HelpersFullName);
        if (quad && (permutation && bits==32 || extract && immediate%4==0)
            && helpers?.Methods.FirstOrDefault(m=>m.Name=="SimdPAIR2") is { } pair
            && helpers.Methods.FirstOrDefault(m=>m.Name=="SimdJOINPAIRS2") is { } join)
        {
            var indices=new int[4]; var upper=(permute&0x4000)!=0;
            for(var i=0;i<4;i++)
                indices[i]=extract ? i+immediate/4 : (permute&0x3000) switch
                {
                    0x3000 => (i%2)*4+i/2+(upper?2:0),
                    0x2000 => (i%2)*4+i/2*2+(upper?1:0),
                    _ => i/2*4+i%2*2+(upper?1:0)
                };
            Register Source(int lane)=>new(null,$"V{(lane<4?rn:rm)}"+(lane%4<2?"":"_H"));
            var pairs=new[]{new Register(null,"SHUFFLE_L"),new Register(null,"SHUFFLE_H")};
            for(var half=0;half<2;half++)
                add(address,OpCode.Call,[pair,pairs[half],Source(indices[half*2]),Source(indices[half*2+1])])
                    .NativeSimdOperation=new(2,32,indices[half*2]%2,indices[half*2+1]%2);
            add(address,OpCode.Move,[new Register(null,$"V{rd}_L"),pairs[0]]);
            add(address,OpCode.Move,[new Register(null,$"V{rd}_H"),pairs[1]]);
            add(address,OpCode.Call,[join,new Register(null,$"V{rd}"),pairs[0],pairs[1]])
                .NativeSimdOperation=new(4,32,null,null);
            return true;
        }
        var ordinal=0;
        Register Fresh() => new(null,"VECTOR_LANE_"+ordinal++);
        Instruction Emit(OpCode op,params IOperand[] operands) => add(address,op,operands.ToList());
        Register Binary(OpCode op,IOperand a,IOperand b)
        {
            var r=Fresh(); var i=Emit(op,r,a,b);
            if(op is OpCode.ShiftLeft or OpCode.ShiftRightUnsigned) i.IntegerShiftWidth=64;
            else if(op is OpCode.CheckLess or OpCode.CheckGreater or OpCode.CheckLessUnsigned or OpCode.CheckGreaterUnsigned) i.IntegerComparisonWidth=64;
            else i.IntegerArithmeticWidth=64;
            return r;
        }
        Immediate C(long n)=>new(n);
        var snapshots=new Dictionary<uint,Register[]>();
        Register[] Snapshot(uint register)
        {
            if(snapshots.TryGetValue(register,out var old)) return old;
            var words=new Register[4];
            for(var n=0;n<4;n++)
            {
                var low=Fresh(); words[n]=Fresh();
                Emit(OpCode.ExtractIntegerWord,low,t.SystemUInt32Type,new Register(null,n<2?$"V{register}":$"V{register}_H"),C(n%2*4));
                Emit(OpCode.Convert,words[n],t.SystemUInt64Type,low,t.SystemUInt32Type);
            }
            snapshots[register]=words; return words;
        }
        IOperand Lane(uint register,int lane,int width)
        {
            var words=Snapshot(register); var start=lane*width;
            if(width==64) return Binary(OpCode.Or,words[start/32],Binary(OpCode.ShiftLeft,words[start/32+1],C(32)));
            IOperand value=words[start/32];
            if(start%32!=0) value=Binary(OpCode.ShiftRightUnsigned,value,C(start%32));
            return width==32?value:Binary(OpCode.And,value,C((1L<<width)-1));
        }
        IOperand Signed(IOperand value,int width)
        {
            var narrowValue=Fresh(); var result=Fresh();
            var type=width==8?t.SystemSByteType:width==16?t.SystemInt16Type:t.SystemInt32Type;
            Emit(OpCode.Convert,narrowValue,type,value); Emit(OpCode.Convert,result,t.SystemInt64Type,narrowValue,type); return result;
        }
        IOperand Choose(IOperand condition,IOperand yes,IOperand no)
        {
            var mask=Fresh(); Emit(OpCode.Convert,mask,t.SystemInt64Type,condition);
            Emit(OpCode.Negate,mask,mask).IntegerArithmeticWidth=64;
            return Binary(OpCode.Or,Binary(OpCode.And,yes,mask),Binary(OpCode.And,no,Binary(OpCode.Xor,mask,C(-1))));
        }
        var lanes=new List<IOperand>(); var outputBits=bits;
        if(permutation)
        {
            var upper=(permute&0x4000)!=0;
            for(var i=0;i<count;i++)
            {
                if((permute&0x3000)==0x3000) // ZIP: interleave lower/upper halves.
                    lanes.Add(Lane(i%2==0?rn:rm,i/2+(upper?count/2:0),bits));
                else if((permute&0x3000)==0x2000) // TRN: even/odd lanes from each source.
                    lanes.Add(Lane(i%2==0?rn:rm,i/2*2+(upper?1:0),bits));
                else // UZP: concatenate even/odd lanes.
                    lanes.Add(Lane(i<count/2?rn:rm,i%(count/2)*2+(upper?1:0),bits));
            }
        }
        else if(extract)
        {
            outputBits=8; count=quad?16:8;
            for(var i=0;i<count;i++) lanes.Add(Lane(i+immediate<count?rn:rm,(i+immediate)%count,8));
        }
        else if(narrow)
        {
            count=64/bits;
            if(quad) for(var i=0;i<count;i++) lanes.Add(Lane(rd,i,bits));
            for(var i=0;i<count;i++) lanes.Add(Binary(OpCode.And,Lane(rn,i,bits*2),C((1L<<bits)-1)));
        }
        else
        {
            var sum=unary is 0x0E31B800U or 0x0E303800U or 0x2E303800U;
            var widening=unary is 0x0E303800U or 0x2E303800U;
            var signed=(word&0x20000000U)==0 && unary!=0x0E31B800U;
            IOperand Read(int i) {var v=Lane(rn,i,bits); return signed?Signed(v,bits):v;}
            IOperand result=Read(0);
            for(var i=1;i<count;i++)
            {
                var next=Read(i);
                if(sum) result=Binary(OpCode.Add,result,next);
                else
                {
                    var minimum=unary is 0x0E31A800U or 0x2E31A800U;
                    var cmp=minimum?signed?OpCode.CheckLess:OpCode.CheckLessUnsigned:signed?OpCode.CheckGreater:OpCode.CheckGreaterUnsigned;
                    result=Choose(Binary(cmp,result,next),result,next);
                }
            }
            outputBits=widening?bits*2:bits;
            lanes.Add(Binary(OpCode.And,result,C(outputBits==64?-1L:(1L<<outputBits)-1)));
        }
        var halves=new IOperand[]{C(0),C(0)};
        for(var i=0;i<lanes.Count;i++)
        {
            var offset=i*outputBits; var lane=lanes[i];
            if(offset%64!=0) lane=Binary(OpCode.ShiftLeft,lane,C(offset%64));
            halves[offset/64]=Binary(OpCode.Or,halves[offset/64],lane);
        }
        Emit(OpCode.Move,new Register(null,$"V{rd}"),halves[0]);
        Emit(OpCode.Move,new Register(null,$"V{rd}_L"),halves[0]);
        Emit(OpCode.Move,new Register(null,$"V{rd}_H"),halves[1]);
        return true;
    }
}
