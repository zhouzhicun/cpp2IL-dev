using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Tests.Analysis;

public class ManagedCatchRecoveryTests
{
    [TestCase("capture",true)] [TestCase("parameter",true)]
    [TestCase("try-result",false)] [TestCase("parameter-redefined",false)]
    [TestCase("capture-redefined",false)] [TestCase("use-before-def",false)]
    [TestCase("address-capture",false)] [TestCase("unknown-call",false)]
    [TestCase("capture-address-escapes",false)] [TestCase("nonreference-capture",false)]
    [TestCase("normal-enters-handler",false)]
    public void ExceptionEntryOnlyUsesImmutablePreTryInputs(string shape,bool expected)
    {
        var app=TestGameLoader.LoadSimple2019Game(); var t=app.SystemTypes;
        var exType=app.Assemblies.Select(a=>a.GetTypeByFullName("System.Exception")).First(x=>x!=null)!;
        var owner=new InjectedTypeAnalysisContext(app.Assemblies.First(),"Independent","CatchScope",t.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Run",t.SystemVoidType,MethodAttributes.Public|MethodAttributes.Static,t.SystemObjectType);
        var work=owner.InjectMethodContext("Work",t.SystemObjectType,MethodAttributes.Public|MethodAttributes.Static);
        var consume=owner.InjectMethodContext("Consume",t.SystemVoidType,MethodAttributes.Public|MethodAttributes.Static,t.SystemObjectType,exType);
        var markerMethod=new InjectedMethodAnalysisContext(owner,"__ManagedCatchValue",exType,MethodAttributes.Private|MethodAttributes.Static,[]);
        var parameter=new LocalVariable("parameter",new(null,"X2"),t.SystemObjectType) { ParameterIndex=0 };
        var captured=new LocalVariable("captured",new(null,"X19"),t.SystemObjectType);
        if(shape=="nonreference-capture") parameter.Type=captured.Type=t.SystemIntPtrType;
        var result=new LocalVariable("result",new(null,"X0"),t.SystemObjectType);
        var caught=new LocalVariable("caught",new(null,"X20"),exType);
        var condition=new LocalVariable("analysisOnly",new(null,"__MANAGED_CATCH_DISPATCH"),t.SystemBooleanType);
        var late=new LocalVariable("late",new(null,"LATE"),t.SystemObjectType);
        var marker=new Instruction(0,OpCode.Call,markerMethod,caught) { CallArgumentLayout=CallArgumentLayout.Signature };
        var gate=new Instruction(0,OpCode.ConditionalJump,marker,condition);
        var copy=new Instruction(0,OpCode.Move,captured,shape=="address-capture"?new AddressOf(parameter):parameter) { IntegerMoveWidth=64 };
        var operation=new Instruction(0,OpCode.Call,work,result) { CallArgumentLayout=CallArgumentLayout.Signature };
        var input=shape switch { "parameter"=>parameter,"try-result"=>result,"use-before-def"=>late,_=>captured };
        var call=new Instruction(0,OpCode.CallVoid,consume,input,caught) { CallArgumentLayout=CallArgumentLayout.Signature };
        if(shape=="unknown-call") call.SetOperand(0,new Immediate(0x4000));
        var code=new List<Instruction> { copy,gate,operation };
        if(shape=="parameter-redefined") code.Add(new(0,OpCode.Move,parameter,result));
        if(shape=="capture-redefined") code.Add(new(0,OpCode.Move,captured,result));
        if(shape=="capture-address-escapes") code.Add(new(0,OpCode.CallVoid,work,new AddressOf(captured))
            { CallArgumentLayout=CallArgumentLayout.Signature });
        code.Add(shape=="normal-enters-handler" ? new(0,OpCode.Jump,marker) : new(0,OpCode.Return));
        code.Add(marker); code.Add(call);
        if(shape=="use-before-def") code.Add(new(0,OpCode.Move,late,parameter));
        code.Add(new(0,OpCode.Return));
        for(var n=0;n<code.Count;n++) { code[n].Index=n; code[n].Address=0x1000UL+(ulong)n*4; }
        method.ControlFlowGraph=new(code); method.Locals=[parameter,captured,result,caught,condition,late];
        method.ParameterLocals=[parameter]; method.ParameterOperands=[new Register(null,"X2")];
        var proof=new TypedCatchProof(operation.Address,marker.Address,Arm64Register.X20,exType,
            new Dictionary<Arm64Register,Arm64Register> { [Arm64Register.X19]=Arm64Register.X2 },
            new HashSet<ulong>(),new HashSet<ulong>(),operation.Address,operation.Address+4);
        method.PutExtraData(ManagedCatchRecovery.Key,new ManagedCatchRecovery.Plan(proof,gate,marker));
        if(shape=="normal-enters-handler")
        {
            var error=Assert.Throws<InvalidOperationException>(()=>ManagedCatchRecovery.ForEmission(method));
            Assert.That(error!.Message,Does.Contain("entry remains normally reachable"));
            return;
        }
        var regions=ManagedCatchRecovery.ForEmission(method);
        Assert.That(regions!=null,Is.EqualTo(expected));
        if(!expected)
        {
            Assert.That(method.ControlFlowGraph.Instructions,Does.Not.Contain(marker));
            Assert.That(gate.OpCode,Is.EqualTo(OpCode.Jump));
            Assert.That(method.ControlFlowGraph.Instructions,Does.Contain(operation));
        }
    }
}
