using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public partial class StackHfaArgumentCaptureTests
{
    private ApplicationAnalysisContext _app=null!;
    private readonly List<ulong> _sharedAddresses=[];
    [OneTimeSetUp] public void Load()=>_app=TestGameLoader.LoadSimple2019Game();
    [TearDown] public void ClearSharedAddresses(){foreach(var address in _sharedAddresses)_app.MethodsByAddress.Remove(address);_sharedAddresses.Clear();}
    private sealed record Fixture(MethodAnalysisContext Method,MethodAnalysisContext Callee,Instruction Call,List<Instruction> Stores,List<Instruction> Body,int Width,int Count);
    private Fixture Build(int width=4,int count=3,bool reverse=false)
    {
        var scalar=width==4?_app.SystemTypes.SystemSingleType:_app.SystemTypes.SystemDoubleType;
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","Stacked"+Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType,TypeAttributes.Public|TypeAttributes.SequentialLayout);
        for(var i=0;i<count;i++)owner.InjectFieldContext("Part"+i,scalar,FieldAttributes.Public);
        var type=new GenericInstanceTypeAnalysisContext(owner,[]);
        var method=owner.InjectMethodContext("Flow",type,MethodAttributes.Public|MethodAttributes.Static,Enumerable.Repeat(scalar,count).ToArray());
        var callee=owner.InjectMethodContext("Observe",type,MethodAttributes.Public|MethodAttributes.Static,[..Enumerable.Repeat(scalar,8),type]);
        var inputs=Enumerable.Range(0,count).Select(i=>new Register(null,"V"+i)).ToArray();method.ParameterOperands=[..inputs];
        var stores=inputs.Select((value,i)=>new Instruction(-1,OpCode.Move,new Register(null,$"stack_-{64-i*width:X}"),value)
            {MemoryAccessSize=width,NativeMemoryAccess=new(width,width*8,false,true,false)}).ToList();
        var result=new Register(null,"RESULT");
        var call=new Instruction(-1,OpCode.Call,new List<IOperand>{callee,result}
            .Concat(Enumerable.Repeat<IOperand>(width==4?new FloatLiteral(0):new DoubleLiteral(0),8)).Append(new Register(null,"stack_-40")).ToList());
        List<Instruction> body=[..(reverse?stores.AsEnumerable().Reverse():stores),
            // The source register changes after its original bytes have reached the outgoing area.
            new(-1,OpCode.Move,inputs[0],width==4?new FloatLiteral(123):new DoubleLiteral(123)),call,new(-1,OpCode.Return,result)];
        method.AnalysisWarnings=[];var fixture=new Fixture(method,callee,call,stores,body,width,count);Refresh(fixture);return fixture;
    }
    private static void Refresh(Fixture f)
    {
        for(var i=0;i<f.Body.Count;i++)f.Body[i].Index=i;
        f.Method.ControlFlowGraph=new ISILControlFlowGraph(f.Body);f.Method.DominatorInfo=new DominatorInfo(f.Method.ControlFlowGraph);
    }

    [TestCase(4,2,false,false)] [TestCase(4,3,true,false)] [TestCase(4,4,false,false)]
    [TestCase(8,2,true,false)] [TestCase(8,3,false,false)] [TestCase(8,4,true,false)]
    [TestCase(4,2,true,true)] [TestCase(4,3,false,true)] [TestCase(4,4,true,true)]
    [TestCase(8,2,false,true)] [TestCase(8,3,true,true)] [TestCase(8,4,false,true)]
    public void ExecutedCalleeReceivesEveryOriginalStackedComponent(int width,int count,bool reverse,bool shared)
    {
        var f=Build(width,count,reverse);
        if(shared)UseSharedTarget(f);
        var originalTarget=f.Call.Operands[0];
        Assert.That(StackHfaArgumentCapture.Run(f.Method,new Arm64CallingConventionResolver()),Is.True);
        Assert.That(StackHfaArgumentCapture.Run(f.Method,new Arm64CallingConventionResolver()),Is.False);
        Assert.That(f.Call.Operands[0],Is.SameAs(originalTarget));
        // The later resolver identifies the actual callee; early capture must not choose one.
        f.Call.SetOperand(0,f.Callee);
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Single(i=>i.OpCode==OpCode.PackFloatAggregate).PreserveAggregateLanes,Is.True);
        SsaForm.Build(f.Method);LocalVariables.CreateAll(f.Method);
        foreach(var p in f.Method.ParameterLocals)p.Type=width==4?_app.SystemTypes.SystemSingleType:_app.SystemTypes.SystemDoubleType;
        ((LocalVariable)f.Call.Destination!).Type=f.Callee.ReturnType;
        Assert.That(HfaValueRecovery.Run(f.Method),Is.True);
        for(var i=0;i<3;i++)DeadCodeEliminator.Run(f.Method);
        SsaSimplifier.Run(f.Method);SsaForm.Remove(f.Method);CopyCoalescer.Run(f.Method);Simplifier.Simplify(f.Method);
        DeadCodeEliminator.Run(f.Method);LocalVariables.RemoveUnused(f.Method);
        var harness=new AggregateExecutionHarness(_app);var target=harness.Method(f.Callee);target.CilMethodBody=new CilMethodBody();
        target.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg,target.Parameters[8]);target.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run=harness.Emit(f.Method).GetMethod("Flow")!;var random=new Random(327+width+count);
        for(var trial=0;trial<3000;trial++)
        {
            var arguments=Enumerable.Range(0,count).Select(i=>{
                var bits=trial%7==0?long.MinValue:trial%7==1?0x7ff8000000000001:random.NextInt64(long.MinValue,long.MaxValue);
                return width==4?(object)BitConverter.Int32BitsToSingle((int)(bits>>32)):BitConverter.Int64BitsToDouble(bits);
            }).ToArray();
            var value=run.Invoke(null,arguments)!;
            Assert.That(AggregateExecutionHarness.Flatten(value).Select(AggregateExecutionHarness.Bits),
                Is.EqualTo(arguments.Select(AggregateExecutionHarness.Bits)));
        }
    }

    private void UseSharedTarget(Fixture f,string mismatch="none")
    {
        var parameters=f.Callee.Parameters.Select(p=>p.ParameterType).ToList();
        var returns=f.Callee.ReturnType;
        var attributes=MethodAttributes.Public|MethodAttributes.Static;
        switch(mismatch)
        {
            case "parameter-count":parameters.Add(_app.SystemTypes.SystemInt32Type);break;
            case "prefix-type":parameters[0]=_app.SystemTypes.SystemDoubleType;break;
            case "aggregate-type":parameters[^1]=Build(8,3).Method.ReturnType;break;
            case "receiver":attributes=MethodAttributes.Public;break;
            case "return-abi":returns=_app.SystemTypes.SystemUInt64Type;break;
        }
        var owner=(InjectedTypeAnalysisContext)((GenericInstanceTypeAnalysisContext)f.Method.ReturnType).GenericType;
        var other=owner.InjectMethodContext("SharedObserver",returns,attributes,parameters.ToArray());
        var address=ulong.MaxValue;
        while(_app.MethodsByAddress.ContainsKey(address))address--;
        _app.MethodsByAddress.Add(address,[f.Callee,other]);_sharedAddresses.Add(address);
        f.Call.SetOperand(0,new Immediate(unchecked((long)address)));
        if(mismatch=="unknown-target")_app.MethodsByAddress.Remove(address);
        if(mismatch=="operand-count")f.Call.AddOperands([new Immediate(0),new Immediate(0)]);
        if(mismatch=="raw-layout")f.Call.SetOperands(new List<IOperand>{f.Call.Operands[0],f.Call.Operands[1]}
            .Concat(Enumerable.Range(0,8).Select(i=>(IOperand)new Register(null,"X"+i)))
            .Concat(Enumerable.Range(0,8).Select(i=>(IOperand)new Register(null,"V"+i))).ToList());
    }

    [TestCase("parameter-count")] [TestCase("prefix-type")] [TestCase("aggregate-type")] [TestCase("receiver")]
    [TestCase("return-abi")] [TestCase("unknown-target")] [TestCase("operand-count")] [TestCase("raw-layout")]
    public void SharedCandidatesMustAgreeBeforeStackComponentsAreCaptured(string mismatch)
    {
        var f=Build();UseSharedTarget(f,mismatch);Refresh(f);
        var original=f.Call.Operands.ToArray();
        Assert.That(StackHfaArgumentCapture.Run(f.Method,new Arm64CallingConventionResolver()),Is.False);
        Assert.That(f.Call.Operands,Is.EqualTo(original));
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Any(i=>i.OpCode==OpCode.PackFloatAggregate),Is.False);
    }

    [TestCase("missing")] [TestCase("partial")] [TestCase("overlap")] [TestCase("ordered")] [TestCase("unknown-width")]
    [TestCase("mismatch")] [TestCase("call")] [TestCase("indirect-write")] [TestCase("escape")] [TestCase("wrong-origin")]
    public void UnprovedStackContentsAreNotPacked(string kind)
    {
        var f=Build();var at=f.Body.IndexOf(f.Call);
        switch(kind)
        {
            case "missing":f.Body.Remove(f.Stores[1]);break;
            case "partial":f.Stores[1].MemoryAccessSize=2;break;
            case "overlap":f.Body.Insert(at,new(-1,OpCode.Move,new Register(null,"stack_-3E"),new Immediate(0)){MemoryAccessSize=4,NativeMemoryAccess=new(4,32,false,false,false)});break;
            case "ordered":f.Stores[1].NativeMemoryAccess=new(4,32,false,true,true);break;
            case "unknown-width":f.Stores[1].MemoryAccessSize=0;break;
            case "mismatch":f.Stores[1].NativeMemoryAccess=new(8,64,false,true,false);break;
            case "call":f.Body.Insert(at,new(-1,OpCode.CallVoid,new Immediate(100)));break;
            case "indirect-write":f.Body.Insert(at,new(-1,OpCode.Move,new MemoryOperand(new Register(null,"X9")),new Immediate(0)));break;
            case "escape":f.Body.Insert(at,new(-1,OpCode.Move,new Register(null,"X9"),new AddressOf(new Register(null,"stack_-40"))));break;
            case "wrong-origin":f.Call.SetOperand(10,new Register(null,"stack_-30"));break;
        }
        Refresh(f);Assert.That(StackHfaArgumentCapture.Run(f.Method,new Arm64CallingConventionResolver()),Is.False);
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Any(i=>i.OpCode==OpCode.PackFloatAggregate),Is.False);
    }

    [TestCase(4,2)] [TestCase(4,3)] [TestCase(4,4)] [TestCase(8,2)] [TestCase(8,3)] [TestCase(8,4)]
    public void ExecutedIncomingStackAggregateSurvivesStackNormalizationAndMissingEarlierLocals(int width,int count)
    {
        var f=Build(width,count);var method=f.Callee;method.AnalysisWarnings=[];
        var scalar=width==4?_app.SystemTypes.SystemSingleType:_app.SystemTypes.SystemDoubleType;
        var convention=new Arm64CallingConventionResolver();method.ParameterOperands=convention.ResolveForManaged(method).ToList();
        var components=Enumerable.Range(0,count).Select(i=>new Register(null,"VALUE"+i)).ToArray();
        var body=components.Select((part,i)=>new Instruction(i,OpCode.Move,part,new StackOffset(i*width))
            {MemoryAccessSize=width,NativeMemoryAccess=new(width,width*8,false,true,false)}).ToList();
        var result=new Register(null,"RESULT");
        body.Add(new(count,OpCode.PackFloatAggregate,new List<IOperand>{result,method.ReturnType}.Concat(components.Cast<IOperand>()).ToList()));
        body.Add(new(count+1,OpCode.Return,result));method.ControlFlowGraph=new ISILControlFlowGraph(body);
        StackAnalyzer.Analyze(method);method.DominatorInfo=new DominatorInfo(method.ControlFlowGraph);
        SsaForm.Build(method);LocalVariables.CreateAll(method);HfaParameterRecovery.Run(method,convention);
        Assert.That(method.ParameterLocals.Count,Is.EqualTo(1));Assert.That(method.ParameterLocals[0].ParameterIndex,Is.EqualTo(8));
        LocalVariables.ResolveTypesAndFields(method);Assert.That(method.ParameterLocals[0].Type!.FullName,Is.EqualTo(method.Parameters[8].ParameterType.FullName));
        HfaValueRecovery.Run(method);DeadCodeEliminator.Run(method);SsaForm.Remove(method);CopyCoalescer.Run(method);
        Simplifier.Simplify(method);DeadCodeEliminator.Run(method);LocalVariables.RemoveUnused(method);
        var run=new AggregateExecutionHarness(_app).Emit(method).GetMethod("Observe")!;var random=new Random(329+width+count);
        for(var trial=0;trial<3000;trial++)
        {
            var leaves=Enumerable.Range(0,count).Select(i=>{
                var bits=trial%7==0?long.MinValue:trial%7==1?0x7ff8000000000001:random.NextInt64(long.MinValue,long.MaxValue);
                return width==4?(object)BitConverter.Int32BitsToSingle((int)(bits>>32)):BitConverter.Int64BitsToDouble(bits);
            }).ToArray();
            var at=0;var input=AggregateExecutionHarness.Make(run.GetParameters()[8].ParameterType,leaves,ref at);
            object zero=width==4?(object)0f:0d;var actual=run.Invoke(null,[..Enumerable.Repeat(zero,8),input])!;
            Assert.That(AggregateExecutionHarness.Flatten(actual).Select(AggregateExecutionHarness.Bits),Is.EqualTo(leaves.Select(AggregateExecutionHarness.Bits)));
        }
    }

    [TestCase(4)] [TestCase(8)]
    public void CapturedComponentsAreNotRereadAfterTheirOwnerChanges(int width)
    {
        var f=Build(width,3);var type=f.Method.ReturnType;var scalar=width==4?_app.SystemTypes.SystemSingleType:_app.SystemTypes.SystemDoubleType;
        var owner=(InjectedTypeAnalysisContext)((GenericInstanceTypeAnalysisContext)type).GenericType;
        var method=owner.InjectMethodContext("Snapshot",type,MethodAttributes.Public|MethodAttributes.Static,type);method.AnalysisWarnings=[];
        var input=new LocalVariable(method.Parameters[0].ParameterName,new Register(null,"INPUT"),type);
        var result=new LocalVariable("result",new Register(null,"RESULT"),type);
        var fields=GenericInstanceFieldLayout.Layout(type,8).OrderBy(f=>f.Offset).ToArray();
        var lanes=fields.Select((field,i)=>new LocalVariable("lane"+i,new Register(null,"CAPTURE"+i),scalar)).ToArray();
        var instructions=lanes.Select((lane,i)=>new Instruction(i,OpCode.Move,lane,new FieldReference(fields[i].Field,input,(int)fields[i].Offset))).ToList();
        for(var i=0;i<3;i++)instructions.Add(new(3+i,OpCode.Move,new FieldReference(fields[i].Field,input,(int)fields[i].Offset),width==4?new FloatLiteral(123):new DoubleLiteral(123)));
        var pack=new Instruction(6,OpCode.PackFloatAggregate,new List<IOperand>{result,type}.Concat(lanes).ToList()){PreserveAggregateLanes=true};
        instructions.Add(pack);instructions.Add(new(7,OpCode.Return,result));method.ControlFlowGraph=new ISILControlFlowGraph(instructions);
        method.ParameterLocals=[input];method.Locals=[input,result,..lanes];
        Assert.That(new Cpp2IL.Core.Analysis.Idioms.HfaArgument().Anchors(pack),Is.False);
        Assert.That(HfaValueRecovery.Run(method),Is.True);DeadCodeEliminator.Run(method);CopyCoalescer.Run(method);Simplifier.Simplify(method);
        DeadCodeEliminator.Run(method);LocalVariables.RemoveUnused(method);
        var run=new AggregateExecutionHarness(_app).Emit(method).GetMethod("Snapshot")!;var random=new Random(330);
        for(var trial=0;trial<3000;trial++)
        {
            var values=Enumerable.Range(0,3).Select(i=>{var bits=random.NextInt64(long.MinValue,long.MaxValue);return width==4?(object)BitConverter.Int32BitsToSingle((int)bits):BitConverter.Int64BitsToDouble(bits);}).ToArray();
            var at=0;var argument=AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType,values,ref at);
            var actual=run.Invoke(null,[argument])!;
            Assert.That(AggregateExecutionHarness.Flatten(actual).Select(AggregateExecutionHarness.Bits),Is.EqualTo(values.Select(AggregateExecutionHarness.Bits)));
        }
    }
}
