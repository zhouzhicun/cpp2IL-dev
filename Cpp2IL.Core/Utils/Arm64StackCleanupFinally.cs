using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

/// <summary>A nonempty, nonthrowing cleanup of a metadata-bounded stack value.
/// The actual managed call is moved into finally, never discarded as a no-op.</summary>
internal static class Arm64StackCleanupFinally
{
    internal static bool Apply(MethodAnalysisContext method,MethodDefinition definition,
        Dictionary<Instruction,List<CilInstruction>> generated)
    {
        if(definition.CilMethodBody is not {ExceptionHandlers.Count:0} body)return false;
        var tracing=Environment.GetEnvironmentVariable("CPP2IL_TRACE_STACK_FINALLY")=="1";
        void Trace(string message){if(tracing)Logging.Logger.InfoNewline($"0x{method.UnderlyingPointer:X}: {message}","StackFinally");}
        foreach(var pair in generated.ToArray())
        {
            if(tracing && pair.Key.IsCall && pair.Key.Operands[0] is MethodAnalysisContext debug
                && debug.IsVoid && debug.DeclaringType?.IsValueType==true)
                Trace($"value call 0x{pair.Key.Address:X} {debug.FullNameWithSignature}: [{string.Join("; ",pair.Value)}]");
            if(!pair.Key.IsCall || pair.Key.Operands[0] is not MethodAnalysisContext callee
                || callee.IsStatic || !callee.IsVoid || callee.Parameters.Count!=0
                || callee.DeclaringType is not {IsValueType:true} owner
                || pair.Value.Count!=2 || pair.Value[0].OpCode.Code is not (CilCode.Ldloca or CilCode.Ldloca_S)
                || pair.Value[1].OpCode!=CilOpCodes.Call
                || pair.Value[1].Operand is not IMethodDescriptor descriptor
                || descriptor.FullName!=callee.ToMethodDescriptor().FullName)continue;
            var layout=TypeMemoryLayoutIndex.GetOrCreate(method.AppContext).GetLayout(owner);
            Trace($"layout {owner.FullName}: size {layout.InstanceSize}, native 0x{callee.UnderlyingPointer:X}");
            if(layout.InstanceSize is not >0 or >4096)continue;
            var bytes=(int)layout.InstanceSize.Value;
            if(method.RawBytes.Length<4 || pair.Key.Address<method.UnderlyingPointer
                || pair.Key.Address-method.UnderlyingPointer>(ulong)(method.RawBytes.Length-4))continue;
            var nativeCall=Disassembler.Disassemble(method.RawBytes.AsSpan().Slice((int)(pair.Key.Address-method.UnderlyingPointer),4),
                pair.Key.Address,new(true,true,false)).ToList();
            if(nativeCall.Count!=1 || nativeCall[0].Mnemonic!=Arm64Mnemonic.BL)continue;
            var target=nativeCall[0].BranchTarget;
            MethodAnalysisContext Base(MethodAnalysisContext m)=>m is ConcreteGenericMethodAnalysisContext c?Base(c.BaseMethodContext):m;
            var original=Base(callee).Definition;
            if(original==null || !method.AppContext.MethodsByAddress.TryGetValue(target,out var bindings)
                || !bindings.Any(m=>ReferenceEquals(Base(m).Definition,original)))continue;
            var boundary=Arm64FunctionBoundaryProber.GetOrCreate(method.AppContext).Probe(target);
            if(boundary.UnwindIssue!=null || boundary.Unwind is not { } frame || frame.Start!=target
                || frame.End-target!=12 || frame.Lsda!=0
                || !method.AppContext.Binary.TryMapVirtualAddressToRaw(target,out var raw))continue;
            var binary=method.AppContext.Binary.GetRawBinaryContent();
            if(raw<0 || raw>binary.Length-12)continue;
            var native=Disassembler.Disassemble(binary.Slice((int)raw,12),target,new(true,true,false)).ToList();
            if(!IsConstantFieldStore(native,bytes,out var offset,out var width)
                || layout.InstanceFields.Count(f=>f.Offset==offset && f.Size==width && f.FieldType.FullName is
                    "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64")!=1)continue;
            Trace($"candidate 0x{pair.Key.Address:X} target 0x{target:X}, buffer {bytes}, field {offset}/{width}");
            var proof=Arm64TransparentFinally.FindStackCleanup(method,pair.Key.Address,target,bytes);
            if(proof==null){Trace("native cleanup proof rejected");continue;}
            var code=body.Instructions.ToArray();var clean=Array.IndexOf(code,pair.Value[0]);
            if(clean<0 || clean+2>=code.Length || code[clean+1]!=pair.Value[1])continue;
            bool Protected(ulong at)=>proof.ProtectedRegions.Any(r=>at>=r.Start&&at<r.End);
            var entry=CilRegionFinally.FindProtectedEntry(body,generated.Where(p=>Protected(p.Key.Address)).SelectMany(p=>p.Value));
            if(entry==null)continue;
            var map=new Dictionary<CilInstruction,Instruction>(ReferenceEqualityComparer.Instance);
            foreach(var p in generated)foreach(var i in p.Value)if(!map.TryAdd(i,p.Key))return false;
            bool Coverage(IReadOnlyList<CilInstruction> region,IReadOnlyList<CilInstruction> reachable)
            {
                var members=region.ToHashSet();var live=reachable.ToHashSet();
                return !generated.Any(p=>Protected(p.Key.Address)&&p.Value.Any(i=>live.Contains(i)&&!members.Contains(i)))
                    && region.All(i=>i.OpCode.FlowControl is not (CilFlowControl.Call or CilFlowControl.Throw)
                        || map.TryGetValue(i,out var source)&&Protected(source.Address));
            }
            if(!CilRegionFinally.TryApply(body,entry,code[clean],code[clean+2],
                added=>generated.Add(new Instruction(-1,OpCode.Nop){Address=proof.LandingPads.Min()},added.ToList()),
                Coverage,tracing?Trace:null))continue;
            method.PutExtraData("NativeStackCleanupFinallyProof",proof);Trace("CIL finally emitted");return true;
        }
        return false;
    }

    internal static bool IsConstantFieldStore(IReadOnlyList<Arm64Instruction> code,int bytes,out long offset,out int width)
    {
        offset=0;width=0;
        if(code.Count!=3 || code[1].Address!=code[0].Address+4 || code[2].Address!=code[0].Address+8)return false;
        var move=code[0];var store=code[1];
        if(move.Mnemonic!=Arm64Mnemonic.MOV || move.Op1Kind!=Arm64OperandKind.Immediate
            || move.Op2Kind!=Arm64OperandKind.None || store.Mnemonic!=Arm64Mnemonic.STR
            || store.Op0Reg!=move.Op0Reg || store.MemBase!=Arm64Register.X0
            || store.MemIndexMode!=Arm64MemoryIndexMode.Offset || store.MemAddendReg!=Arm64Register.INVALID
            || code[2].Mnemonic!=Arm64Mnemonic.RET || code[2].Op0Reg is not (Arm64Register.X30 or Arm64Register.INVALID))return false;
        width=move.Op0Reg is >=Arm64Register.W1 and <=Arm64Register.W17?4
            :move.Op0Reg is >=Arm64Register.X1 and <=Arm64Register.X17?8:0;
        offset=store.MemOffset;
        return width!=0 && offset>=0 && offset<=bytes-width && offset%width==0;
    }
}
