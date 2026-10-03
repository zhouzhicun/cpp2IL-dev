using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ArrayElementIsInstTests
{
    [TestCase(false, false)] [TestCase(true, false)] [TestCase(false, true)] [TestCase(true, true)]
    public void DynamicTypeFailureGuardSurvivesCheckCleanup(bool copy, bool beforeSemanticRecovery)
    {
        var app=TestGameLoader.LoadSimple2019Game();var t=app.SystemTypes;
        var array=new LocalVariable("array",new(null,"A"),new SzArrayTypeAnalysisContext(t.SystemObjectType));
        var value=new LocalVariable("value",new(null,"V"),t.SystemObjectType);
        var result=new LocalVariable("result",new(null,"R"),t.SystemObjectType);
        var alias=new LocalVariable("alias",new(null,"S"),t.SystemObjectType);
        var condition=new LocalVariable("condition",new(null,"C"),t.SystemBooleanType);
        var start=new Block();var pass=new Block();var fail=new Block();
        var branch=new Instruction(4,OpCode.ConditionalJump,fail,condition);
        start.Instructions=[new(1,OpCode.ArrayElementIsInst,result,value,array),
            copy?new(2,OpCode.Move,alias,result):new(2,OpCode.Nop),
            new(3,OpCode.CheckEqual,condition,copy?alias:result,new Immediate(0)),branch];
        if(beforeSemanticRecovery)start.Instructions[0]=new(1,OpCode.Call,new StringLiteral("il2cpp_codegen_object_is_inst"),result,value,new Immediate(123));
        pass.Instructions=[new(5,OpCode.Return)];
        fail.Instructions=[new(6,OpCode.Throw,app.AllTypes.Single(x=>x.FullName=="System.ArrayTypeMismatchException"))];
        var cfg=new ISILControlFlowGraph([]);cfg.EntryBlock.Successors.Clear();cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks=[cfg.EntryBlock,start,pass,fail,cfg.ExitBlock];
        void Link(Block a,Block b){a.Successors.Add(b);b.Predecessors.Add(a);}
        Link(cfg.EntryBlock,start);Link(start,pass);Link(start,fail);Link(pass,cfg.ExitBlock);Link(fail,cfg.ExitBlock);
        for(var i=0;i<cfg.Blocks.Count;i++){cfg.Blocks[i].ID=i;cfg.Blocks[i].CalculateBlockType();}
        InjectedCheckRemover.Run(cfg);
        Assert.That(branch.OpCode,Is.EqualTo(OpCode.ConditionalJump));
        Assert.That(start.Successors,Does.Contain(fail));
        Assert.That(fail.Instructions.Single().OpCode,Is.EqualTo(OpCode.Throw));
    }

    [TestCase("valid")] [TestCase("offset")] [TestCase("narrow")]
    [TestCase("escape")] [TestCase("intervening-call")] [TestCase("mutable-array")] [TestCase("ordered")]
    public void RuntimeElementTypePreservesCovarianceAndObjectIdentity(string shape)
    {
        var app=TestGameLoader.LoadSimple2019Game();var t=app.SystemTypes;
        var owner=new InjectedTypeAnalysisContext(app.Assemblies.First(),"Independent","DynamicElement"+Guid.NewGuid().ToString("N"),t.SystemObjectType,TypeAttributes.Public);
        var arrayType=new SzArrayTypeAnalysisContext(t.SystemObjectType);
        var method=owner.InjectMethodContext("Run",t.SystemObjectType,MethodAttributes.Public|MethodAttributes.Static,arrayType,t.SystemObjectType);
        var array=new LocalVariable(method.Parameters[0].ParameterName,new(null,"P0"),arrayType){ParameterIndex=0};
        var value=new LocalVariable(method.Parameters[1].ParameterName,new(null,"P1"),t.SystemObjectType){ParameterIndex=1};
        var klass=new LocalVariable("klass",new(null,"K"),t.SystemIntPtrType);
        var element=new LocalVariable("element",new(null,"E"),t.SystemIntPtrType);
        var result=new LocalVariable("result",new(null,"R"),t.SystemObjectType);
        var call=new Instruction(3,OpCode.Call,new Immediate(123),result,value,element);
        var offset=RuntimeLayoutContract.Offset(app,"Il2CppClass.element_class",0x40);
        method.ControlFlowGraph=new([
            new(1,OpCode.Move,klass,new MemoryOperand(array)){MemoryAccessSize=8},
            new(2,OpCode.Move,element,new MemoryOperand(klass,addend:shape=="offset"?offset+8:offset)){MemoryAccessSize=shape=="narrow"?4:8},
            call,new(4,OpCode.Return,result)]);
        var block=method.ControlFlowGraph.Blocks.Single(b=>b.Instructions.Contains(call));
        if(shape=="ordered")block.Instructions[1].NativeMemoryAccess=new(8,64,false,false,true);
        if(shape=="escape")block.Instructions.Insert(2,new(2,OpCode.Move,new MemoryOperand(new Immediate(456)),element));
        if(shape=="intervening-call")block.Instructions.Insert(2,new(2,OpCode.CallVoid,new Immediate(456)));
        if(shape=="mutable-array")block.Instructions.Insert(0,new(0,OpCode.Move,array,new Immediate(0)));
        method.Locals=[array,value,klass,element,result];method.ParameterLocals=[array,value];method.AnalysisWarnings=[];
        var changed=ArrayElementIsInstRecovery.TryRewrite(method,call,element,new MatchContext(method));
        Assert.That(changed,Is.EqualTo(shape=="valid"));
        if(!changed)return;
        Assert.That(call.OpCode,Is.EqualTo(OpCode.ArrayElementIsInst));
        // The raw reads become dead once the semantic operation owns the test.
        LocalVariables.RemoveUnused(method);
        var run=new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        object text=new string('x',3);object boxed=123;
        Assert.That(run.Invoke(null,[new string[1],text]),Is.SameAs(text));
        Assert.That(run.Invoke(null,[new string[1],boxed]),Is.Null);
        Assert.That(run.Invoke(null,[new object[1],boxed]),Is.SameAs(boxed));
        Assert.That(run.Invoke(null,[new string[1],null]),Is.Null);
        var error=Assert.Throws<TargetInvocationException>(()=>run.Invoke(null,[null,text]));
        Assert.That(error!.InnerException,Is.TypeOf<NullReferenceException>());
    }
}
