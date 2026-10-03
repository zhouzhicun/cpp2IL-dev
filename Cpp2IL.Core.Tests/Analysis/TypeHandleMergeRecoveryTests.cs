using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class TypeHandleMergeRecoveryTests
{
    [TestCase("valid")] [TestCase("escape")] [TestCase("narrow")] [TestCase("offset")]
    [TestCase("cycle")] [TestCase("unknown")] [TestCase("runtime-class")] [TestCase("double-dereference")] [TestCase("store-address")]
    [TestCase("value-dereference")]
    public void ExplicitMetadataSlotLoadAfterMergeUsesManagedTypeValues(string shape)
    {
        var app=TestGameLoader.LoadSimple2019Game();var t=app.SystemTypes;
        var owner=new InjectedTypeAnalysisContext(app.Assemblies.First(),"Independent","TypeSelect"+Guid.NewGuid().ToString("N"),t.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Run",t.SystemTypeType,MethodAttributes.Public|MethodAttributes.Static,t.SystemBooleanType);
        var choice=new LocalVariable(method.Parameters[0].ParameterName,new(null,"P0"),t.SystemBooleanType){ParameterIndex=0};
        var slot=new LocalVariable("slot",new(null,"SLOT"),new RuntimeClassTypeAnalysisContext(t.SystemInt32Type,t.SystemInt32Type.DeclaringAssembly));
        var handle=new LocalVariable("handle",new(null,"HANDLE"),app.AllTypes.First(x=>x.FullName=="System.RuntimeTypeHandle"));
        var result=new LocalVariable("result",new(null,"RESULT"),t.SystemTypeType);
        var entry=new Block();var left=new Block();var right=new Block();var join=new Block();
        IOperand first=shape switch {"unknown"=>new Immediate(123),"runtime-class"=>slot.Type!,"cycle"=>slot,"value-dereference"=>t.SystemStringType,_=>new Immediate(0x1000)};
        var callTarget=t.SystemTypeType.Methods.Single(m=>m.Name=="GetTypeFromHandle"&&m.Parameters.Count==1);
        var call=new Instruction(5,OpCode.Call,callTarget,result,handle){CallArgumentLayout=CallArgumentLayout.Signature};
        entry.Instructions=[new(0,OpCode.ConditionalJump,right,choice)];
        left.Instructions=[new(1,OpCode.Move,slot,first),new(2,OpCode.Jump,join)];
        right.Instructions=[new(3,OpCode.Move,slot,new Immediate(0x2000)),new(4,OpCode.Jump,join)];
        join.Instructions=[new(5,OpCode.Move,handle,new MemoryOperand(slot,addend:shape=="offset"?8:0)) {MemoryAccessSize=shape=="narrow"?4:8},call,new(6,OpCode.Return,result)];
        if(shape=="double-dereference")call.SetOperand(2,new MemoryOperand(handle));
        if(shape=="escape") join.Instructions.Insert(0,new(4,OpCode.Move,new MemoryOperand(new Immediate(0x1000)),slot));
        if(shape=="store-address") join.Instructions.Insert(0,new(4,OpCode.Move,new MemoryOperand(slot),new Immediate(42)));
        var cfg=method.ControlFlowGraph=new ISILControlFlowGraph([]);cfg.EntryBlock.Successors.Clear();cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks=[cfg.EntryBlock,entry,left,right,join,cfg.ExitBlock];
        void Link(Block a,Block b){a.Successors.Add(b);b.Predecessors.Add(a);}
        Link(cfg.EntryBlock,entry);Link(entry,left);Link(entry,right);Link(left,join);Link(right,join);Link(join,cfg.ExitBlock);
        for(var i=0;i<cfg.Blocks.Count;i++){cfg.Blocks[i].ID=i;cfg.Blocks[i].CalculateBlockType();}
        method.Locals=[choice,slot,handle,result];method.ParameterLocals=[choice];method.AnalysisWarnings=[];
        Assert.That(TypeHandleMergeRecovery.Run(method, address => address == 0x1000 ? t.SystemStringType : address == 0x2000 ? t.SystemInt32Type : null),Is.EqualTo(shape=="valid"));
        if(shape!="valid"){Assert.That(call.OpCode,Is.EqualTo(OpCode.Call));return;}
        Assert.That(slot.Type,Is.SameAs(t.SystemTypeType));
        var emitted=new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        Assert.That(emitted.Invoke(null,[false]),Is.EqualTo(typeof(string)));
        Assert.That(emitted.Invoke(null,[true]),Is.EqualTo(typeof(int)));
    }
}
