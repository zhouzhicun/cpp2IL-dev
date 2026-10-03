using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.InstructionSets;

/// <summary>Explicit architectural NZCV state, shared with arithmetic and conditional branches.</summary>
internal static class Arm64SystemRegisterLifter
{
    internal static bool TryLift(uint word, ulong address, MethodAnalysisContext context,
        Func<ulong,OpCode,List<IOperand>,Instruction> add, Func<int,Register>? gp=null)
    {
        var opcode=word&0xFFFFFFE0U;
        if(opcode is not (0xD53B4200U or 0xD51B4200U)) return false;
        var register=word&31; var read=opcode==0xD53B4200U;
        gp??=n=>new Register(null,"X"+n);
        Instruction Emit(OpCode op,params IOperand[] operands)=>add(address,op,operands.ToList());
        if(read && register==31) {Emit(OpCode.Nop); return true;}
        var names=new[]{"N","Z","C","V"}; var t=context.AppContext.SystemTypes;
        if(read)
        {
            var result=new Register(null,"NZCV_RESULT"); Emit(OpCode.Move,result,new Immediate(0));
            for(var i=0;i<4;i++)
            {
                var bit=new Register(null,"NZCV_BIT_"+i);
                Emit(OpCode.Convert,bit,t.SystemUInt64Type,new Register(null,names[i]));
                Emit(OpCode.ShiftLeft,bit,bit,new Immediate(31-i)).IntegerShiftWidth=64;
                Emit(OpCode.Or,result,result,bit).IntegerArithmeticWidth=64;
            }
            Emit(OpCode.Move,gp((int)register),result);
        }
        else
        {
            IOperand value=register==31?new Immediate(0):gp((int)register);
            for(var i=0;i<4;i++)
            {
                var bit=new Register(null,"NZCV_BIT_"+i);
                Emit(OpCode.And,bit,value,new Immediate(1L<<(31-i))).IntegerArithmeticWidth=64;
                Emit(OpCode.CheckNotEqual,new Register(null,names[i]),bit,new Immediate(0)).IntegerComparisonWidth=64;
            }
        }
        return true;
    }
}
