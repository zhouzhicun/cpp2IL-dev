using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;
namespace Cpp2IL.PostProcessing;
public sealed record ZeroReturnProof(string Rule,ulong Start,ulong End,string ReturnType,long Size,string NativeHex);
public static class NativeProof
{
    public static ZeroReturnProof? ZeroReturn(MethodAnalysisContext method,TypeMemoryLayout layout,byte[] bytes,ulong start)
    {
        if(!method.IsStatic||method.Parameters.Count!=0||method.GenericParameters.Count!=0||method.DeclaringType?.GenericParameters.Count!=0
            ||!ReferenceEquals(method.ReturnType,layout.Type)||layout.PointerSize!=8||layout.IsVariableSize||layout.InstanceSize is not (>16 and <=256)
            ||layout.UnknownReasons.Count!=0||method.ReturnType.GenericParameters.Count!=0||method.NativeUnwindIssue!=null
            ||method.NativeUnwindInfo is {} frame&&(frame.Lsda!=0||frame.ExceptionDataIssue!=null||frame.CallSites.Any(s=>s.LandingPad!=0))
            ||!new Arm64CallingConventionResolver().ReturnsViaHiddenBuffer(method)
            ||bytes.Length<8||bytes.Length>256||bytes.Length%4!=0||start%4!=0)return null;
        var instructions=Disassembler.Disassemble(bytes,start,new Disassembler.Options(true,true,false)).ToArray();
        if(instructions.Length*4!=bytes.Length)return null;
        var ret=instructions[^1];
        if(ret.Mnemonic!=Arm64Mnemonic.RET||!(ret.Op0Kind==Arm64OperandKind.None||ret.Op0Reg==Arm64Register.X30))return null;
        var covered=new bool[(int)layout.InstanceSize.Value];
        foreach(var i in instructions.Take(instructions.Length-1))
        {
            var width=i.Mnemonic switch {Arm64Mnemonic.STR=>8,Arm64Mnemonic.STP=>16,_=>0};
            if(width==0||i.Op0Reg!=Arm64Register.X31||width==16&&i.Op1Reg!=Arm64Register.X31
                ||i.MemBase!=Arm64Register.X8||i.MemIndexMode!=Arm64MemoryIndexMode.Offset||i.MemAddendReg!=Arm64Register.INVALID
                ||i.MemOffset<0||i.MemOffset>covered.Length-width)return null;
            for(int p=0;p<width;p++)covered[(int)i.MemOffset+p]=true;
        }
        return covered.All(b=>b)?new("arm64.complete-zero-indirect-return.v1",start,start+(ulong)bytes.Length,method.ReturnType.FullName,covered.Length,Convert.ToHexString(bytes)):null;
    }
}
