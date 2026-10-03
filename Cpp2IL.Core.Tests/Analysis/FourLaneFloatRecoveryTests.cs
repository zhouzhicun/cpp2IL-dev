using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class FourLaneFloatRecoveryTests
{
    private ApplicationAnalysisContext _app=null!;
    [OneTimeSetUp] public void Load()=>_app=TestGameLoader.LoadSimple2019Game();

    [Test, Combinatorial]
    public void DecodedColorInterpolationPreservesEveryLaneAndAliasedBroadcast([Values(0,1,2,3)] int lane,
        [Values(false,true)] bool spill,[Values(false,true)] bool partial,[Values(0,1,2,3)] int operation)
    {
        var t=_app.SystemTypes; var assembly=_app.Assemblies.First();
        var vector=new InjectedTypeAnalysisContext(assembly,"Tests","Four"+Guid.NewGuid().ToString("N"),t.SystemValueTypeType,
            TypeAttributes.Public|TypeAttributes.SequentialLayout);
        var componentCount=partial?3:4;
        for(var i=0;i<componentCount;i++) vector.InjectFieldContext("lane"+i,t.SystemSingleType,FieldAttributes.Public).Offset=4*i;
        var element=new GenericInstanceTypeAnalysisContext(vector,[]); var arrayType=new SzArrayTypeAnalysisContext(element);
        var helpers=assembly.GetTypeByFullName(IlGenerator.HelpersFullName)
            ??assembly.InjectType("Cpp2ILInjected","Cpp2ILHelpers",t.SystemObjectType,TypeAttributes.Public);
        foreach(var name in new[]{"SimdFSUB2","SimdFMUL2","SimdFADD2","SimdEXTRACTS2","SimdJOINPAIRS2","SimdPAIR2"})
            if(helpers.Methods.All(m=>m.Name!=name))
                helpers.Methods.Add(new InjectedMethodAnalysisContext(helpers,name,t.SystemObjectType,MethodAttributes.Static,[t.SystemObjectType,t.SystemObjectType]));
        var method=vector.InjectMethodContext("Run",t.SystemSingleType,MethodAttributes.Public|MethodAttributes.Static,arrayType,arrayType,t.SystemSingleType);
        var p=method.Parameters.Select((v,i)=>new LocalVariable(v.ParameterName,new Register(null,"P"+i),v.ParameterType){ParameterIndex=i}).ToArray();
        method.Locals=[..p];method.ParameterLocals=[..p];method.AnalysisWarnings=[];
        var registers=new Dictionary<string,LocalVariable>{{"V0",p[2]}};
        List<Instruction> code=[];
        for(var vectorIndex=0;vectorIndex<2;vectorIndex++)
        {
            var address=new LocalVariable("address"+vectorIndex,new Register(null,"A"+vectorIndex),new ByRefTypeAnalysisContext(element));
            method.Locals.Add(address);
            code.Add(new(code.Count,OpCode.Move,address,new AddressOf(new ArrayAccess(p[vectorIndex],new Immediate(0)))));
            for(var half=0;half<2;half++)
            {
                var name=$"V{(vectorIndex==0?1:3)}_{(half==0?"L":"H")}";
                var local=new LocalVariable(name,new Register(null,name));method.Locals.Add(local);registers[name]=local;
                code.Add(new(code.Count,OpCode.Move,local,new FieldReference(vector.Fields[half*2],address,half*8))
                    {MemoryAccessSize=8,NativeMemoryLane=new(16,half*8,8,false)});
                if(spill)
                {
                    var slot=new LocalVariable("slot"+method.Locals.Count,new Register(null,"stack_"+(-32+vectorIndex*16+half*8).ToString("X")));
                    var reload=new LocalVariable("reload"+method.Locals.Count,new Register(null,name));
                    method.Locals.AddRange([slot,reload]);
                    code.Add(new(code.Count,OpCode.Move,slot,local){MemoryAccessSize=8,NativeMemoryLane=new(16,half*8,8,false)});
                    code.Add(new(code.Count,OpCode.Move,reload,slot){MemoryAccessSize=8,NativeMemoryLane=new(16,half*8,8,false)});
                    registers[name]=reload;
                    for(var component=0;component<2 && half*2+component<componentCount;component++)
                        code.Add(new(code.Count,OpCode.Move,new FieldReference(vector.Fields[half*2+component],address,half*8+component*4),new FloatLiteral(999)));
                }
                if(half==0)registers[vectorIndex==0?"V1":"V3"]=registers[name];
            }
        }
        // Real ScreenFader native sequence. FMUL writes V0 while broadcasting the old S0.
        uint[] words=operation switch
        {
            1=>[0x4E831820,0x5E0C0401,0x5E140402,0x5E1C0403], // UZP1 V0.4S,V1.4S,V3.4S
            2=>[0x4E833820,0x5E0C0401,0x5E140402,0x5E1C0403], // ZIP1
            3=>[0x6E034020,0x5E0C0401,0x5E140402,0x5E1C0403], // EXT #8
            _=>[0x4EA1D462,0x4F809040,0x4E20D420,0x5E0C0401,0x5E140402,0x5E1C0403]
        };
        var bytes=words.SelectMany(BitConverter.GetBytes).ToArray();method.RawBytes=new BinarySlice(bytes);
        var arm=Disassembler.Disassemble(bytes,0,new Disassembler.Options(true,true,false)).ToList();
        List<Instruction> lifted=[];var lifter=new NewArmV8InstructionSet();
        for(var i=0;i<arm.Count;i++)lifter.ConvertInstructionStatement(arm[i],arm,i,lifted,[],method);
        foreach(var instruction in lifted)
        {
            var destination=(Register)instruction.Destination!;
            for(var i=0;i<instruction.Operands.Count;i++)
                if(i != (instruction.OpCode==OpCode.Call?1:0) && instruction.Operands[i] is Register source)
                    instruction.SetOperand(i,registers[source.Name]);
            var local=new LocalVariable("v"+method.Locals.Count,destination);
            instruction.SetOperand(instruction.OpCode==OpCode.Call?1:0,local);
            registers[destination.Name]=local;method.Locals.Add(local);code.Add(instruction);
        }
        code.Add(new(-1,OpCode.Return,registers["V"+lane]));method.ControlFlowGraph=new(code);
        int[] sourceLanes=operation switch{1=>[0,2,4,6],2=>[0,4,1,5],3=>[2,3,4,5],_=>[0,1,2,3]};
        if(partial && sourceLanes[lane]%4==3)
        {
            Assert.That(PackedFloatSnapshotRecovery.Run(method),Is.False,"the missing fourth field cannot be fabricated");
            return;
        }
        Assert.That(PackedFloatSnapshotRecovery.Run(method),Is.True);
        DeadCodeEliminator.Run(method);LocalVariables.RemoveUnused(method);
        Assert.That(method.ControlFlowGraph.Instructions.Any(i=>i.OpCode==OpCode.Call),Is.False);
        var run=new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var runtimeElement=run.GetParameters()[0].ParameterType.GetElementType()!;
        Array Values(float[] values)
        {
            var result=Array.CreateInstance(runtimeElement,1);var value=Activator.CreateInstance(runtimeElement)!;
            for(var i=0;i<componentCount;i++)runtimeElement.GetField("lane"+i)!.SetValue(value,values[i]);
            result.SetValue(value,0);return result;
        }
        float[] a=[-3.25f,0.125f,7f,-0f], b=[2.5f,200f,-10.75f,1f];
        foreach(var factor in operation==0?new[]{0f,0.25f,0.5f,1f,-2f,3f}:new[]{0f})
        {
            var selected=sourceLanes[lane];
            var expected=operation==0?a[lane]+(b[lane]-a[lane])*factor:selected<4?a[selected]:b[selected-4];
            Assert.That(run.Invoke(null,[Values(a),Values(b),factor]),Is.EqualTo(expected));
        }
    }
}
