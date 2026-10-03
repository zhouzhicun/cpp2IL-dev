using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Graphs;
using System;

namespace Cpp2IL.Core.Tests.Analysis;
public class NarrowAggregateFieldAccessTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase(8, true)]
    [TestCase(4, false)]
    [TestCase(16, false)]
    [TestCase(0, false)] // synthetic whole-aggregate call argument
    public void ResolvesOnlyExactNativePointerAccess(int width, bool expected)
    {
        InjectedTypeAnalysisContext Struct(string name) => new(_app.Assemblies.First(), "Tests", name, _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        var byRef = Struct("PointerWrapper");
        byRef.InjectFieldContext("value", _app.SystemTypes.SystemIntPtrType, FieldAttributes.Public);
        var span = Struct("SpanLike");
        span.InjectFieldContext("pointer", new GenericInstanceTypeAnalysisContext(byRef, []), FieldAttributes.Public);
        span.InjectFieldContext("length", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Owner", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var field = owner.InjectFieldContext("buffer", new GenericInstanceTypeAnalysisContext(span, []), FieldAttributes.Public);
        var aggregate = new FieldReference(field, new LocalVariable("owner", new Register(null, "owner"), owner), 16);
        var instruction = new Instruction(0, OpCode.Move, new Register(null, "X0"), aggregate);
        var inserted = new List<(Instruction Before, Instruction Inserted)>();
        var leaf = NarrowAggregateFieldAccess.Resolve(aggregate, width, 8, instruction, inserted);
        Assert.That(leaf != null, Is.EqualTo(expected));
        Assert.That(inserted.Count, Is.EqualTo(expected ? 2 : 0));
        if (expected) Assert.That(leaf!.Field.FieldType, Is.SameAs(_app.SystemTypes.SystemIntPtrType));
    }
    [Test] public void LeavesHfaLanesToTheirOwnRecovery()
    {
        var vector = _app.AllTypes.First(t => t.FullName == "UnityEngine.Vector3");
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "VectorOwner", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var field = owner.InjectFieldContext("value", vector, FieldAttributes.Public);
        var aggregate = new FieldReference(field, new LocalVariable("owner", new Register(null, "owner"), owner), 16);
        Assert.That(NarrowAggregateFieldAccess.Resolve(aggregate, 4, 8, new Instruction(0, OpCode.Nop), []), Is.Null);
    }

    [TestCase(4)] [TestCase(8)]
    public void ExecutedNativeReadAtNestedFieldStartReturnsTheLeafInsteadOfTheAggregate(int width)
    {
        var scalar = width == 4 ? _app.SystemTypes.SystemInt32Type : _app.SystemTypes.SystemInt64Type;
        var inner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Pair"+width, _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public|TypeAttributes.SequentialLayout);
        inner.InjectFieldContext("Key", scalar, FieldAttributes.Public);inner.InjectFieldContext("Payload", _app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
        var outer = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Container"+width, _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public|TypeAttributes.SequentialLayout);
        outer.InjectFieldContext("Prefix", _app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
        outer.InjectFieldContext("Current", new GenericInstanceTypeAnalysisContext(inner, []), FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(outer, []);
        var method = outer.InjectMethodContext("Read", scalar, MethodAttributes.Public|MethodAttributes.Static, type);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "INPUT"), type);
        var frame = new LocalVariable("frame", new Register(null, "stack_-40"), type);
        var part = new LocalVariable("part", new Register(null, "stack_-38"));
        var result = new LocalVariable("result", new Register(null, "RESULT"), scalar);
        var read = new Instruction(1, OpCode.Move, result, part) { MemoryAccessSize=width, NativeMemoryAccess=new(width,width*8,false,false,false) };
        method.ControlFlowGraph = new ISILControlFlowGraph([new(0, OpCode.Move, frame, input), read, new(2, OpCode.Return, result)]);
        method.ParameterLocals=[input];method.Locals=[input,frame,part,result];method.AnalysisWarnings=[];
        Assert.That(StructSlotFieldTyping.Run(method), Is.True);
        Assert.That(read.Operands[1], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)read.Operands[1]).Field.Name, Is.EqualTo("Key"));
        method.Locals.AddRange(method.ControlFlowGraph.Instructions.Select(i=>i.Destination).OfType<LocalVariable>().Where(l=>!method.Locals.Contains(l)));
        DeadCodeEliminator.Run(method);LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Read")!;
        var random = new Random(271);
        for(var trial=0;trial<3000;trial++)
        {
            object value = width==4?(object)(int)random.NextInt64(int.MinValue,(long)int.MaxValue+1):random.NextInt64(long.MinValue,long.MaxValue);
            object[] leaves=[random.NextInt64(long.MinValue,long.MaxValue),value,random.NextInt64(long.MinValue,long.MaxValue)];var at=0;
            var argument=AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType,leaves,ref at);
            Assert.That(run.Invoke(null,[argument]), Is.EqualTo(value));
            Assert.That(AggregateExecutionHarness.Flatten(argument), Is.EqualTo(leaves));
        }
    }

    [TestCase("unknown")] [TestCase("ordered")] [TestCase("floating")] [TestCase("wide")] [TestCase("narrow")] [TestCase("explicit")]
    public void ScalarLeafRequiresExactOrdinaryNativeAccess(string kind)
    {
        var inner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "ScalarPair", _app.SystemTypes.SystemValueTypeType,
            TypeAttributes.Public|(kind=="explicit"?TypeAttributes.ExplicitLayout:TypeAttributes.SequentialLayout));
        inner.InjectFieldContext("First", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        inner.InjectFieldContext("Rest", _app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "PairOwner", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var field=owner.InjectFieldContext("Value",new GenericInstanceTypeAnalysisContext(inner,[]),FieldAttributes.Public);
        var aggregate=new FieldReference(field,new LocalVariable("owner",new Register(null,"OWNER"),owner),16);
        var width=kind=="wide"?8:kind=="narrow"?2:4;
        var instruction=new Instruction(0,OpCode.Move,new Register(null,"RESULT"),aggregate)
            {MemoryAccessSize=width,NativeMemoryAccess=kind=="unknown"?null:new(width,32,false,kind=="floating",kind=="ordered")};
        Assert.That(NarrowAggregateFieldAccess.Resolve(aggregate,width,8,instruction,[]), Is.Null);
    }

    [TestCase(4,false)] [TestCase(4,true)] [TestCase(8,false)] [TestCase(8,true)]
    public void ExecutedFloatingReadOfStaticOrInstanceAggregateSelectsExactFirstLeaf(int width,bool isStatic)
    {
        var scalar=width==4?_app.SystemTypes.SystemSingleType:_app.SystemTypes.SystemDoubleType;
        var value=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","FloatingPair"+Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType,TypeAttributes.Public|TypeAttributes.SequentialLayout);
        value.InjectFieldContext("First",scalar,FieldAttributes.Public);value.InjectFieldContext("Second",scalar,FieldAttributes.Public);
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","FloatingOwner"+Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var field=owner.InjectFieldContext("Storage",new GenericInstanceTypeAnalysisContext(value,[]),FieldAttributes.Public|(isStatic?FieldAttributes.Static:0));
        var method=owner.InjectMethodContext("Read",scalar,MethodAttributes.Public|MethodAttributes.Static,isStatic?[]:[owner]);
        var input=isStatic?null:new LocalVariable(method.Parameters[0].ParameterName,new Register(null,"INPUT"),owner);
        var result=new LocalVariable("result",new Register(null,"RESULT"),scalar);
        var read=new Instruction(0,OpCode.Move,result,new FieldReference(field,input!,0))
            {MemoryAccessSize=width,NativeMemoryAccess=new(width,width*8,false,true,false)};
        var insertions=new List<(Instruction Before,Instruction Inserted)>();
        var leaf=NarrowAggregateFieldAccess.Resolve((FieldReference)read.Operands[1],width,8,read,insertions);
        Assert.That(leaf,Is.Not.Null);Assert.That(leaf!.Field.Name,Is.EqualTo("First"));read.SetOperand(1,leaf);
        method.ControlFlowGraph=new ISILControlFlowGraph([..insertions.Select(i=>i.Inserted),read,new(1,OpCode.Return,result)]);
        method.Locals=insertions.Select(i=>i.Inserted.Destination).OfType<LocalVariable>().Append(result).ToList();
        method.ParameterLocals=input==null?[]:[input];if(input!=null)method.Locals.Add(input);method.AnalysisWarnings=[];
        var emitted=new AggregateExecutionHarness(_app).Emit(method);var run=emitted.GetMethod("Read")!;
        var storage=isStatic?emitted.Assembly.GetTypes().SelectMany(t=>t.GetFields(BindingFlags.Public|BindingFlags.Static)).Single(f=>f.Name=="Storage")
            :run.GetParameters()[0].ParameterType.GetField("Storage")!;
        var random=new Random(326);
        for(var trial=0;trial<3000;trial++)
        {
            long bits=trial%5==0?long.MinValue:trial%5==1?0x7ff8000000000001:random.NextInt64(long.MinValue,long.MaxValue);
            object first=width==4?(object)BitConverter.Int32BitsToSingle((int)(bits>>32)):BitConverter.Int64BitsToDouble(bits);
            object second=width==4?(object)BitConverter.Int32BitsToSingle((int)bits):BitConverter.Int64BitsToDouble(~bits);
            var at=0;var aggregate=AggregateExecutionHarness.Make(storage.FieldType,[first,second],ref at);
            var instance=isStatic?null:Activator.CreateInstance(run.GetParameters()[0].ParameterType);storage.SetValue(instance,aggregate);
            var actual=run.Invoke(null,isStatic?[]:[instance])!;
            Assert.That(AggregateExecutionHarness.Bits(actual),Is.EqualTo(AggregateExecutionHarness.Bits(first)));
            Assert.That(AggregateExecutionHarness.Flatten(storage.GetValue(instance)!).Select(AggregateExecutionHarness.Bits),
                Is.EqualTo(new[]{first,second}.Select(AggregateExecutionHarness.Bits)));
        }
    }

    [TestCase("wide")] [TestCase("partial")] [TestCase("unknown")] [TestCase("integer")] [TestCase("ordered")]
    public void FloatingLeavesRejectUnprovedOrMultiLaneTransfers(string kind)
    {
        var vector=_app.AllTypes.First(t=>t.FullName=="UnityEngine.Vector3");
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Tests","FloatingReject",_app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var field=owner.InjectFieldContext("Value",vector,FieldAttributes.Public|FieldAttributes.Static);
        var aggregate=new FieldReference(field,null!,0);var width=kind=="wide"?8:kind=="partial"?2:4;
        var instruction=new Instruction(0,OpCode.Move,new Register(null,"RESULT"),aggregate)
            {MemoryAccessSize=width,NativeMemoryAccess=kind=="unknown"?null:new(width,width*8,false,kind!="integer",kind=="ordered")};
        Assert.That(NarrowAggregateFieldAccess.Resolve(aggregate,width,8,instruction,[]),Is.Null);
    }
}
