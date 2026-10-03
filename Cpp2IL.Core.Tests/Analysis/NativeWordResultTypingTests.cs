using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
namespace Cpp2IL.Core.Tests.Analysis;
public class NativeWordResultTypingTests
{
    private ApplicationAnalysisContext _app=null!;
    [OneTimeSetUp]public void Load()=>_app=TestGameLoader.LoadSimple2019Game();
    [Test,Combinatorial]
    public void WordOperationsOnLoopBackEdgesConvergeWithoutLosingEntryValues([Values]bool unsignedInput,[Values]bool signedReturn,[Values]bool explicitPreheader)
    {
        var t=_app.SystemTypes;var inputType=unsignedInput?t.SystemUInt32Type:t.SystemInt32Type;
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","LoopWords"+Guid.NewGuid().ToString("N"),t.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Run",signedReturn?t.SystemInt32Type:t.SystemUInt64Type,MethodAttributes.Public|MethodAttributes.Static,inputType,t.SystemInt32Type,inputType);
        var seed=new Register(null,"X0");var count=new Register(null,"X1");var mask=new Register(null,"X2");
        var value=new Register(null,"X8");var remaining=new Register(null,"X9");var temp=new Register(null,"X10");var flag=new Register(null,"FLAG");
        var add=new Instruction(2,OpCode.Add,temp,value,mask){IntegerArithmeticWidth=32};
        List<Instruction> body=[new(0,OpCode.Move,value,seed),new(1,OpCode.Move,remaining,count),new(2,OpCode.Jump,add),add,
            new(3,OpCode.Xor,value,temp,new Immediate(0x80000000L)){IntegerArithmeticWidth=32},
            new(4,OpCode.Subtract,remaining,remaining,new Immediate(1)){IntegerArithmeticWidth=32},
            new(5,OpCode.CheckGreater,flag,remaining,new Immediate(0)){IntegerComparisonWidth=32},
            new(6,OpCode.ConditionalJump,add,flag),new(7,OpCode.Return,value)];
        if(!explicitPreheader)body.RemoveAt(2);
        for(var index=0;index<body.Count;index++)body[index].Index=index;
        method.ParameterOperands=[seed,count,mask];method.AnalysisWarnings=[];method.ControlFlowGraph=new(body);method.DominatorInfo=new(method.ControlFlowGraph);
        SsaForm.Build(method);LocalVariables.CreateAll(method);
        var settled=false;
        for(var round=0;round<32;round++)if(!Cpp2IL.Core.Analysis.Inference.TypeInference.RunOnce(method)){settled=true;break;}
        Assert.That(settled,Is.True,"word results must not invalidate one another through phi/back-edge readers");
        LocalVariables.ResolveTypesAndFields(method);for(var i=0;i<3;i++){SsaSimplifier.Run(method);ConstantFolder.Run(method);DeadCodeEliminator.Run(method);}
        SsaForm.Remove(method);CopyCoalescer.Run(method);LocalVariables.RemoveUnused(method);
        var run=new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;var random=new Random(395);var bytes=new byte[4];
        for(var trial=0;trial<2000;trial++)
        {
            random.NextBytes(bytes);var a=BitConverter.ToUInt32(bytes);random.NextBytes(bytes);var b=BitConverter.ToUInt32(bytes);var n=trial%31+1;
            var expected=a;for(var i=0;i<n;i++)expected=unchecked(expected+b)^0x80000000U;
            object answer=signedReturn?(object)unchecked((int)expected):(ulong)expected;
            Assert.That(run.Invoke(null,[unsignedInput?(object)a:unchecked((int)a),n,unsignedInput?(object)b:unchecked((int)b)]),Is.EqualTo(answer),$"{unsignedInput}/{signedReturn}/{trial} seed={a:X} mask={b:X} count={n}\n{string.Join("\n",method.ControlFlowGraph.Instructions)}");
        }
    }
    [Test,Combinatorial]
    public void NativeAluResultsKeepWordZeroExtensionAndSignedConsumers([Values("add","sub","mul","and","or","xor","lsl","lsr","asr")]string op,[Values]bool wide,[Values]bool signedReturn)
    {
        var t=_app.SystemTypes;var inputType=wide?t.SystemUInt64Type:t.SystemUInt32Type;
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","NativeWords"+Guid.NewGuid().ToString("N"),t.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Run",signedReturn?t.SystemInt32Type:t.SystemUInt64Type,MethodAttributes.Public|MethodAttributes.Static,inputType,inputType);
        uint code=op switch{"add"=>0x0b010008U,"sub"=>0x4b010008U,"mul"=>0x1b017c08U,"and"=>0x0a010008U,"or"=>0x2a010008U,"xor"=>0x4a010008U,"lsl"=>0x1ac12008U,"lsr"=>0x1ac12408U,_=>0x1ac12808U};
        if(wide)code|=0x80000000;
        var native=Disassembler.Disassemble(new[]{code,0xaa0803e0U}.SelectMany(BitConverter.GetBytes).ToArray(),0xf000).ToList();var body=new List<Instruction>();
        for(var i=0;i<native.Count;i++)new NewArmV8InstructionSet().ConvertInstructionStatement(native[i],native,i,body,[],method);
        body.Add(new(body.Count,OpCode.Return,new Register(null,"X0")));method.ParameterOperands=[new Register(null,"X0"),new Register(null,"X1")];method.AnalysisWarnings=[];method.ControlFlowGraph=new(body);method.DominatorInfo=new(method.ControlFlowGraph);
        SsaForm.Build(method);LocalVariables.CreateAll(method);LocalVariables.ResolveTypesAndFields(method);
        for(var i=0;i<3;i++){SsaSimplifier.Run(method);ConstantFolder.Run(method);DeadCodeEliminator.Run(method);}SsaForm.Remove(method);CopyCoalescer.Run(method);LocalVariables.RemoveUnused(method);
        var run=new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;var random=new Random(393);var bytes=new byte[8];ulong[] edges=[0,1,ulong.MaxValue,0x80000000,0x7fffffff,0x8000000000000000,0x7fffffffffffffff,32,64];
        for(var n=0;n<1000;n++)
        {
            random.NextBytes(bytes);var a=n<edges.Length?edges[n]:BitConverter.ToUInt64(bytes);random.NextBytes(bytes);var b=n<edges.Length?edges[edges.Length-1-n]:BitConverter.ToUInt64(bytes);if(!wide){a=(uint)a;b=(uint)b;}
            var shift=(int)b&(wide?63:31);ulong value=op switch{"add"=>unchecked(a+b),"sub"=>unchecked(a-b),"mul"=>unchecked(a*b),"and"=>a&b,"or"=>a|b,"xor"=>a^b,"lsl"=>a<<shift,"lsr"=>a>>shift,_=>wide?(ulong)((long)a>>shift):(uint)((int)a>>shift)};
            if(!wide)value=(uint)value;object expected=signedReturn?(object)unchecked((int)value):value;
            Assert.That(run.Invoke(null,[wide?(object)a:(uint)a,wide?(object)b:(uint)b]),Is.EqualTo(expected),$"{op}/{wide}/{signedReturn}/{n}");
        }
    }
}
