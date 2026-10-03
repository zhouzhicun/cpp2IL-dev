using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class AdjacentStructVectorTests
{
    private ApplicationAnalysisContext _app=null!;
    [OneTimeSetUp] public void Load()=>_app=TestGameLoader.LoadSimple2019Game();

    [TestCase(false),TestCase(true)]
    public void EightByteTransferAcrossTwoEmbeddedVectorsUsesBothManagedFields(bool gap)
    {
        var t=_app.SystemTypes;var assembly=_app.Assemblies.First();
        var vector=new InjectedTypeAnalysisContext(assembly,"Tests","Vec"+Guid.NewGuid().ToString("N"),t.SystemValueTypeType,
            TypeAttributes.Public|TypeAttributes.SequentialLayout);
        for(var i=0;i<3;i++)vector.InjectFieldContext("v"+i,t.SystemSingleType,FieldAttributes.Public).Offset=i*4;
        var valueType=new GenericInstanceTypeAnalysisContext(vector,[]);
        var holder=new InjectedTypeAnalysisContext(assembly,"Tests","Holder"+Guid.NewGuid().ToString("N"),t.SystemObjectType,TypeAttributes.Public|TypeAttributes.SequentialLayout);
        var left=holder.InjectFieldContext("left",valueType,FieldAttributes.Public);left.Offset=16;
        if(gap)holder.InjectFieldContext("padding",t.SystemInt32Type,FieldAttributes.Public);
        holder.InjectFieldContext("right",valueType,FieldAttributes.Public).Offset=gap?32:28;
        // Closed synthetic layouts use the same layout-template calculation as real generics.
        var holderType=new GenericInstanceTypeAnalysisContext(holder,[]);
        var method=holder.InjectMethodContext("Run",t.SystemVoidType,MethodAttributes.Public|MethodAttributes.Static,holderType);
        var p=new LocalVariable(method.Parameters[0].ParameterName,new Register(null,"P"),holderType){ParameterIndex=0};
        var address=new LocalVariable("address",new Register(null,"A"),new ByRefTypeAnalysisContext(valueType));
        var pair=new LocalVariable("pair",new Register(null,"V0_H"));var result=new LocalVariable("result",new Register(null,"RESULT"));
        var helpers=assembly.GetTypeByFullName(IlGenerator.HelpersFullName)
            ??assembly.InjectType("Cpp2ILInjected","Cpp2ILHelpers",t.SystemObjectType,TypeAttributes.Public);
        var add=helpers.Methods.FirstOrDefault(m=>m.Name=="SimdFADD2")
            ??new InjectedMethodAnalysisContext(helpers,"SimdFADD2",t.SystemObjectType,MethodAttributes.Static,[t.SystemObjectType,t.SystemObjectType]);
        var field=new FieldReference(vector.Fields[2],address,8);
        var read=new Instruction(1,OpCode.Move,pair,field){MemoryAccessSize=8,NativeMemoryLane=new(16,8,8,false)};
        var bits=(long)((ulong)(uint)BitConverter.SingleToInt32Bits(3f)<<32 | (uint)BitConverter.SingleToInt32Bits(2f));
        var operation=new Instruction(2,OpCode.Call,add,result,pair,new Immediate(bits)){NativeSimdOperation=new(2,32,null,null)};
        var store=new Instruction(3,OpCode.Move,field,result){MemoryAccessSize=8,NativeMemoryLane=new(16,8,8,false)};
        method.Locals=[p,address,pair,result];method.ParameterLocals=[p];method.AnalysisWarnings=[];
        method.ControlFlowGraph=new([new(0,OpCode.Move,address,new AddressOf(new FieldReference(left,p,16))),read,operation,store,new(4,OpCode.Return)]);
        Assert.That(PackedFloatSnapshotRecovery.Run(method),Is.EqualTo(!gap));
        if(gap)return;
        DeadCodeEliminator.Run(method);LocalVariables.RemoveUnused(method);
        var run=new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var runtimeHolder=run.GetParameters()[0].ParameterType;var instance=Activator.CreateInstance(runtimeHolder)!;
        foreach(var side in new[]{"left","right"})
        {
            var member=runtimeHolder.GetField(side)!;var value=Activator.CreateInstance(member.FieldType)!;
            for(var i=0;i<3;i++)member.FieldType.GetField("v"+i)!.SetValue(value,(float)(i+1+(side=="right"?3:0)));
            member.SetValue(instance,value);
        }
        run.Invoke(null,[instance]);
        foreach(var side in new[]{"left","right"})
        {
            var member=runtimeHolder.GetField(side)!;var value=member.GetValue(instance)!;
            float[] expected=side=="left"?[1,2,5]:[7,5,6];
            for(var i=0;i<3;i++)Assert.That(member.FieldType.GetField("v"+i)!.GetValue(value),Is.EqualTo(expected[i]));
        }
    }
}
