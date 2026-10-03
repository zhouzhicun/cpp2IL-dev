using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.InstructionSets;

/// <summary>CRC32/CRC32C, reflected polynomial, low byte first; no synthetic initial/final complement.</summary>
internal static class Arm64CrcLifter
{
    internal static bool TryLift(uint word,ulong address,MethodAnalysisContext context,
        Func<ulong,OpCode,List<IOperand>,Instruction> add, Func<int,Register>? gp=null)
    {
        if((word&0x7FE0E000U)!=0x1AC04000U) return false;
        var size=(int)((word>>10)&3); var wide=(word&0x80000000U)!=0;
        if(wide!=(size==3)) return false;
        var rd=word&31; var rn=(word>>5)&31; var rm=(word>>16)&31;
        var polynomial=(word&0x1000)!=0?0x82F63B78L:0xEDB88320L;
        Instruction Emit(OpCode op,params IOperand[] operands)=>add(address,op,operands.ToList());
        gp??=n=>new Register(null,"X"+n);
        IOperand Reg(uint n)=>n==31?new Immediate(0):gp((int)n);
        var t=context.AppContext.SystemTypes;
        var crc=new Register(null,"CRC_ACC"); var data=new Register(null,"CRC_DATA");
        Emit(OpCode.Convert,crc,t.SystemUInt32Type,Reg(rn));
        Emit(OpCode.Convert,data,t.SystemUInt64Type,Reg(rm));
        for(var b=0;b<(1<<size);b++)
        {
            var octet=new Register(null,"CRC_BYTE_"+b);
            Emit(OpCode.ShiftRightUnsigned,octet,data,new Immediate(b*8)).IntegerShiftWidth=64;
            Emit(OpCode.And,octet,octet,new Immediate(255)).IntegerArithmeticWidth=64;
            Emit(OpCode.Xor,crc,crc,octet).IntegerArithmeticWidth=32;
            for(var bit=0;bit<8;bit++)
            {
                var mask=new Register(null,$"CRC_MASK_{b}_{bit}");
                Emit(OpCode.And,mask,crc,new Immediate(1)).IntegerArithmeticWidth=32;
                Emit(OpCode.Negate,mask,mask).IntegerArithmeticWidth=32;
                Emit(OpCode.And,mask,mask,new Immediate(polynomial)).IntegerArithmeticWidth=32;
                Emit(OpCode.ShiftRightUnsigned,crc,crc,new Immediate(1)).IntegerShiftWidth=32;
                Emit(OpCode.Xor,crc,crc,mask).IntegerArithmeticWidth=32;
            }
        }
        if(rd!=31) Emit(OpCode.Convert,gp((int)rd),t.SystemUInt32Type,crc);
        return true;
    }
}
