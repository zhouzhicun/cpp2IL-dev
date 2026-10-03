using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public static class ConstructionObserver
{
    public static int Calls;
    public static object? Receiver, Tag;
    public static bool Flag;
    public static long Word, Bits;
    public static Exception? Failure;
    public static void RecordEmpty(object receiver){Calls++;Receiver=receiver;if(Failure!=null)throw Failure;}
    public static void Record(object receiver, bool flag, long word, double value, object tag)
    {
        Calls++; Receiver=receiver;Flag=flag;Word=word;Bits=BitConverter.DoubleToInt64Bits(value);Tag=tag;
        if(Failure!=null)throw Failure;
    }
}

public class ObjectConstructionRecoveryTests
{
    private ApplicationAnalysisContext _app=null!;
    [OneTimeSetUp] public void Load()=>_app=TestGameLoader.LoadSimple2019Game();
    private sealed record Fixture(MethodAnalysisContext Method,MethodAnalysisContext Ctor,TypeAnalysisContext Type,
        Instruction Allocation,Instruction Call,List<Instruction> Body,List<LocalVariable> Parameters);
    private Fixture Build(string shape="equal",bool reverseBlocks=false)
    {
        var t=_app.SystemTypes;
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Unrelated","Instance"+Guid.NewGuid().ToString("N"),t.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Run",t.SystemObjectType,MethodAttributes.Public|MethodAttributes.Static,t.SystemInt32Type,t.SystemInt64Type,t.SystemDoubleType,t.SystemObjectType);
        var ctor=owner.InjectMethodContext(".ctor",t.SystemVoidType,MethodAttributes.Public|MethodAttributes.SpecialName|MethodAttributes.RTSpecialName,
            t.SystemBooleanType,t.SystemInt64Type,t.SystemDoubleType,t.SystemObjectType);
        var parameters=method.Parameters.Select((p,i)=>new LocalVariable(p.ParameterName,new Register(null,"INPUT"+i),p.ParameterType)).ToList();
        LocalVariable Local(string name,TypeAnalysisContext type)=>new(name,new Register(null,name),type);
        var receiver=Local("receiver",owner);var condition=Local("isNull",t.SystemBooleanType);var flag=Local("flag",t.SystemBooleanType);var word=Local("word",t.SystemInt64Type);
        var allocation=new Instruction(-1,OpCode.Newobj,receiver,owner);
        var failure=new Instruction(-1,OpCode.Throw,t.SystemExceptionType);
        var compare=new Instruction(-1,OpCode.CheckNotEqual,flag,parameters[0],new Immediate(17)){IntegerComparisonWidth=32};
        var shift=new Instruction(-1,OpCode.ShiftRightUnsigned,word,parameters[1],new Immediate(32)){IntegerShiftWidth=64};
        var call=new Instruction(-1,OpCode.CallVoid,ctor,receiver,flag,word,parameters[2],parameters[3]);
        List<Instruction> body=[];
        if(shape=="entry-jump")body.Add(new(-1,OpCode.Jump,allocation));
        body.Add(allocation);
        if(shape!="plain")
        {
            var guardOp=shape=="not-equal"?OpCode.CheckNotEqual:OpCode.CheckEqual;
            body.Add(new(-1,guardOp,condition,receiver,new Immediate(0)));
            if(shape=="not")body.Add(new(-1,OpCode.Not,condition,condition));
            body.Add(new(-1,OpCode.ConditionalJump,shape is "not-equal" or "not"?compare:failure,condition));
            if(shape is "not-equal" or "not")body.Add(failure);
        }
        body.Add(compare);
        if(shape=="alias")
        {
            var alias=Local("alias",owner);body.Add(new(-1,OpCode.Move,alias,receiver));call.SetOperand(1,alias);
        }
        if(shape=="overwritten")
        {
            var saved=Local("saved",t.SystemInt64Type);body.Add(new(-1,OpCode.Move,saved,parameters[1]));
            body.Add(new(-1,OpCode.Move,parameters[1],new Immediate(0)));shift.SetOperand(1,saved);
        }
        body.Add(shift);body.Add(call);body.Add(new(-1,OpCode.Return,receiver));
        if(shape is not ("plain" or "not-equal" or "not"))body.Add(failure);
        var f=new Fixture(method,ctor,owner,allocation,call,body,parameters);Refresh(f);
        if(reverseBlocks)
        {
            var block=method.ControlFlowGraph!.FindBlockByInstruction(call)!;
            method.ControlFlowGraph.Blocks.Remove(block);method.ControlFlowGraph.Blocks.Insert(1,block);
        }
        return f;
    }
    private static void Refresh(Fixture f)
    {
        for(var i=0;i<f.Body.Count;i++)f.Body[i].Index=i;
        f.Method.ControlFlowGraph=new ISILControlFlowGraph(f.Body);f.Method.ParameterLocals=f.Parameters;
        f.Method.Locals=f.Body.SelectMany(i=>i.Operands).OfType<LocalVariable>().Concat(f.Parameters).Distinct().ToList();f.Method.AnalysisWarnings=[];
    }

    [TestCase("type", true)] [TestCase("method", true)] [TestCase("nested", true)]
    [TestCase("foreign", false)] [TestCase("bare", false)] [TestCase("inferred", false)]
    public void NamedGenericAllocationRequiresExactMetadataAndCallerOwnedArguments(string kind, bool expected)
    {
        var f = Build("plain"); var t = _app.SystemTypes;
        var box = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Box`1", t.SystemObjectType, TypeAttributes.Public);
        var definitionParameter = new GenericParameterTypeAnalysisContext("TBox", 0, LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_VAR,
            GenericParameterAttributes.None, box);
        box.GenericParameters.Add(definitionParameter);
        var parameterOwner = kind == "foreign" ? box : f.Type;
        var parameter = kind == "method"
            ? new GenericParameterTypeAnalysisContext("T", 0, LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, f.Method)
            : new GenericParameterTypeAnalysisContext("T", 0, LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, parameterOwner);
        if (kind == "method") f.Method.GenericParameters.Add(parameter);
        else if (kind != "foreign") f.Type.GenericParameters.Add(parameter);
        TypeAnalysisContext argument = kind == "nested" ? new GenericInstanceTypeAnalysisContext(box, [new SzArrayTypeAnalysisContext(parameter)]) : parameter;
        var instance = new GenericInstanceTypeAnalysisContext(box, [argument]);
        var ctor = box.InjectMethodContext(".ctor", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName,
            f.Ctor.Parameters.Select(p => p.ParameterType).ToArray());
        f.Call.SetOperand(0, new ConcreteGenericMethodAnalysisContext(ctor, [argument], []));
        ((LocalVariable)f.Allocation.Operands[0]).Type = instance;
        IOperand metadata = new RuntimeClassTypeAnalysisContext(instance, box.DeclaringAssembly);
        if (kind == "bare") metadata = new RuntimeClassTypeAnalysisContext(parameter, box.DeclaringAssembly);
        if (kind == "inferred") metadata = new LocalVariable("unprovedClass", new Register(null, "CLASS"), (TypeAnalysisContext)metadata);
        f.Allocation.SetOperand(1, metadata);
        Assert.That(ObjectConstructionRecovery.Run(f.Method), Is.EqualTo(expected));
        Assert.That(f.Allocation.OpCode, Is.EqualTo(expected ? OpCode.ConstructObject : OpCode.Newobj));
        Assert.That(f.Call.OpCode, Is.EqualTo(expected ? OpCode.Nop : OpCode.CallVoid));
    }

    [TestCase("same", true)] [TestCase("different", false)]
    [TestCase("inferred_only", false)] [TestCase("ungrounded_cycle", false)]
    [TestCase("escaped", false)]
    public void AllocationClassPhiRequiresMatchingMetadataOnEveryPath(string kind, bool expected)
    {
        var f = Build("plain"); var t = _app.SystemTypes;
        var klass = new LocalVariable("klass", new Register(null, "KLASS"), new RuntimeClassTypeAnalysisContext(f.Type, f.Type.DeclaringAssembly!));
        var unknown = new LocalVariable("unknown", new Register(null, "UNKNOWN"), klass.Type);
        IOperand first = kind == "ungrounded_cycle" ? klass : f.Type;
        IOperand second = kind switch { "different" => t.SystemObjectType, "inferred_only" => unknown,
            "ungrounded_cycle" => klass, _ => f.Type };
        var phi = new Instruction(-1, OpCode.Phi, klass, first, second);
        f.Allocation.SetOperand(1, klass);
        var body = f.Method.ControlFlowGraph!.FindBlockByInstruction(f.Allocation)!;
        body.Instructions.Insert(0, phi); f.Method.Locals.AddRange([klass, unknown]);
        if (kind == "escaped") body.Instructions.Insert(1, new(-1, OpCode.CallVoid, new Immediate(0xCA), new AddressOf(klass)));
        var cfg = f.Method.ControlFlowGraph;
        var entry = new Block(); var left = new Block(); var right = new Block();
        cfg.EntryBlock.Successors.Clear(); body.Predecessors.Clear();
        entry.Instructions = [new(-1, OpCode.ConditionalJump, left, f.Parameters[0])];
        left.Instructions = [new(-1, OpCode.Jump, body)]; right.Instructions = [new(-1, OpCode.Jump, body)];
        void Link(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        Link(cfg.EntryBlock, entry); Link(entry, left); Link(entry, right); Link(left, body); Link(right, body);
        cfg.Blocks.InsertRange(1, [entry, left, right]);
        for (var i = 0; i < cfg.Blocks.Count; i++) cfg.Blocks[i].ID = i;
        Assert.That(ObjectConstructionRecovery.Run(f.Method), Is.EqualTo(expected));
        Assert.That(f.Allocation.OpCode, Is.EqualTo(expected ? OpCode.ConstructObject : OpCode.Newobj));
        if (expected) Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.Nop));
    }

    [Test]
    public void ConstructorWaitsForAnArgumentProducerCall()
    {
        var f = Build("plain");
        var producer = ((InjectedTypeAnalysisContext)f.Type).InjectMethodContext("ProduceFlag", _app.SystemTypes.SystemBooleanType, MethodAttributes.Public | MethodAttributes.Static);
        var original = f.Body.Single(i => i.OpCode == OpCode.CheckNotEqual);
        original.OpCode = OpCode.Call;
        original.SetOperands(producer, original.Operands[0]);
        Refresh(f);
        Assert.That(ObjectConstructionRecovery.Run(f.Method), Is.True);
        Assert.That(f.Allocation.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.ConstructObject));
        var harness = new AggregateExecutionHarness(_app);
        var produced = harness.Method(producer);
        produced.CilMethodBody = new AsmResolver.DotNet.Code.Cil.CilMethodBody();
        produced.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I4_1);
        produced.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var ctor = harness.Constructor(f.Ctor);
        ctor.CilMethodBody!.Instructions.Add(CilOpCodes.Ldarg_0);
        for (var arg = 0; arg < 4; arg++) ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, ctor.Parameters[arg]);
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Call, ctor.DeclaringModule!.DefaultImporter.ImportMethod(typeof(ConstructionObserver).GetMethod("Record")!));
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        ConstructionObserver.Calls = 0; ConstructionObserver.Failure = null;
        var run = harness.Emit(f.Method).GetMethod("Run")!;
        var value = run.Invoke(null, [0, 0x123456789abcdefL, 7.25, "payload"]);
        Assert.That(ConstructionObserver.Calls, Is.EqualTo(1));
        Assert.That(ConstructionObserver.Flag, Is.True);
        Assert.That(ConstructionObserver.Word, Is.EqualTo(0x1234567));
        Assert.That(ConstructionObserver.Receiver, Is.SameAs(value));
    }

    [TestCase(false, false)] [TestCase(true, false)]
    [TestCase(false, true)] [TestCase(true, true)]
    public void TailMergedConstructorPreservesBranchArgumentAndObjectIdentity(bool reversePredecessors, bool argumentDiamond)
    {
        var f = MergedConstructors(reversePredecessors, argumentDiamond);
        Assert.That(ObjectConstructionRecovery.Run(f.Method), Is.True);
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Count(i => i.OpCode == OpCode.ConstructObject), Is.EqualTo(argumentDiamond ? 1 : 2));
        Assert.That(f.Method.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.Newobj), Is.False);
        SsaForm.Remove(f.Method);
        var harness = new AggregateExecutionHarness(_app);
        var ctor = harness.Constructor(f.Ctor);
        ctor.CilMethodBody!.Instructions.Add(CilOpCodes.Ldarg_0);
        for (var a = 0; a < 4; a++) ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, ctor.Parameters[a]);
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Call, ctor.DeclaringModule!.DefaultImporter.ImportMethod(typeof(ConstructionObserver).GetMethod("Record")!));
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Method).GetMethod("Run")!;
        foreach (var choice in new[] { 0, 1 })
        {
            ConstructionObserver.Calls = 0; ConstructionObserver.Failure = null;
            var result = run.Invoke(null, [choice, 0L, 2.25, "tag"]);
            Assert.That(ConstructionObserver.Calls, Is.EqualTo(1));
            Assert.That(ConstructionObserver.Word, Is.EqualTo(choice == 0 ? 6L : 10L));
            Assert.That(ConstructionObserver.Receiver, Is.SameAs(result));
        }
        ConstructionObserver.Failure = new InvalidOperationException("constructor failure");
        try
        {
            ConstructionObserver.Calls = 0;
            Assert.That(() => run.Invoke(null, [1, 0L, 2.25, "tag"]), Throws.TargetInvocationException);
            Assert.That(ConstructionObserver.Calls, Is.EqualTo(1));
        }
        finally { ConstructionObserver.Failure = null; }
    }

    [TestCase("effect")] [TestCase("critical-edge")] [TestCase("different-type")]
    [TestCase("cyclic-phi")]
    public void TailMergedConstructorRejectsUnprovedDistribution(string reason)
    {
        var f = MergedConstructors(false); var cfg = f.Method.ControlFlowGraph!;
        var join = cfg.FindBlockByInstruction(f.Call)!;
        if (reason == "effect") join.Instructions.Insert(join.Instructions.IndexOf(f.Call), new(-1, OpCode.CallVoid, new Immediate(0xCA)));
        if (reason == "critical-edge") join.Predecessors[0].Successors.Add(cfg.ExitBlock);
        if (reason == "different-type") f.Allocation.SetOperand(1, _app.SystemTypes.SystemObjectType);
        if (reason == "cyclic-phi") join.Instructions.First(i => i.OpCode == OpCode.Phi).SetOperand(1, f.Call.Operands[1]);
        Assert.That(ObjectConstructionRecovery.Run(f.Method), Is.False);
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.CallVoid));
    }

    private Fixture MergedConstructors(bool reverse, bool argumentDiamond = false)
    {
        var f = Build("plain"); var t = _app.SystemTypes;
        var left = (LocalVariable)f.Allocation.Destination!;
        var right = new LocalVariable("right", new Register(null, "RIGHT"), f.Type);
        var joined = new LocalVariable("joined", new Register(null, "JOINED"), f.Type);
        var word = new LocalVariable("word", new Register(null, "WORD"), t.SystemInt64Type);
        var rightAllocation = new Instruction(-1, OpCode.Newobj, right, f.Type);
        var anchor = new Instruction(-1, OpCode.Nop);
        f.Call.SetOperands(f.Ctor, joined, new Immediate(0), word, f.Parameters[2], f.Parameters[3]);
        f.Body.Clear();
        f.Body.AddRange([new(-1, OpCode.ConditionalJump, rightAllocation, f.Parameters[0]),
            f.Allocation, new(-1, OpCode.Jump, anchor), rightAllocation, new(-1, OpCode.Jump, anchor),
            anchor, f.Call, new(-1, OpCode.Return, joined)]);
        if (argumentDiamond)
        {
            f.Body.Remove(f.Allocation); f.Body.Insert(0, f.Allocation);
            rightAllocation.OpCode = OpCode.Nop; rightAllocation.SetOperands();
            f.Call.SetOperand(1, left); f.Body[^1].SetOperand(0, left);
        }
        Refresh(f);
        var join = f.Method.ControlFlowGraph!.FindBlockByInstruction(f.Call)!;
        if (reverse) join.Predecessors.Reverse();
        bool IsLeft(Cpp2IL.Core.Graphs.Block p) => !p.Instructions.Contains(rightAllocation);
        if (!argumentDiamond) join.Instructions.Insert(0, new(-1, OpCode.Phi, new List<IOperand> { joined }.Concat(join.Predecessors.Select(p =>
            (IOperand)(IsLeft(p) ? left : right))).ToList()));
        join.Instructions.Insert(1, new(-1, OpCode.Phi, new List<IOperand> { word }.Concat(join.Predecessors.Select(p =>
            (IOperand)new Immediate(IsLeft(p) ? 6 : 10))).ToList()));
        return f;
    }

    [Test]
    public void ArgumentProducerCannotObserveAnUninitializedReceiverBeforeDelayedConstruction()
    {
        var f = Build("plain");
        var producer = ((InjectedTypeAnalysisContext)f.Type).InjectMethodContext("Observe", _app.SystemTypes.SystemBooleanType,
            MethodAttributes.Public | MethodAttributes.Static, f.Type);
        var original = f.Body.Single(i => i.OpCode == OpCode.CheckNotEqual);
        original.OpCode = OpCode.Call;
        original.SetOperands(producer, original.Operands[0], f.Allocation.Operands[0]);
        Refresh(f);
        Assert.That(ObjectConstructionRecovery.Run(f.Method), Is.False);
        Assert.That(f.Allocation.OpCode, Is.EqualTo(OpCode.Newobj));
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.CallVoid));
    }

    [TestCase(false)] [TestCase(true)]
    public void SynthesizedValueConstructorUsesTheSameDefinitionOrderProof(bool fieldArgument)
    {
        var f = Build("plain");
        f.Type.BaseType = _app.SystemTypes.SystemValueTypeType;
        Assert.That(f.Type.IsValueType, Is.True);
        if (fieldArgument)
        {
            var field = ((InjectedTypeAnalysisContext)f.Type).InjectFieldContext("Input", _app.SystemTypes.SystemBooleanType, FieldAttributes.Public | FieldAttributes.Static);
            f.Call.SetOperand(2, new FieldReference(field, new LocalVariable("display", new Register(null, "DISPLAY"), f.Type), 0));
        }
        Assert.That(ObjectConstructionRecovery.Run(f.Method), Is.True);
        var construction = fieldArgument ? f.Call : f.Allocation;
        Assert.That(construction.OpCode, Is.EqualTo(OpCode.ConstructObject));
        Assert.That(construction.Operands[1], Is.SameAs(f.Ctor));
        Assert.That((fieldArgument ? f.Allocation : f.Call).OpCode, Is.EqualTo(OpCode.Nop));
    }

    [Test]
    public void DelegateConstructorKeepsItsManagedFunctionPointer()
    {
        var f = Build("plain");
        var target = ((InjectedTypeAnalysisContext)f.Type).InjectMethodContext("Target", _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static);
        f.Ctor.Parameters[^1].ParameterType = _app.SystemTypes.SystemIntPtrType;
        f.Call.SetOperand(f.Call.Operands.Count - 1, target);
        Assert.That(ObjectConstructionRecovery.Run(f.Method), Is.True);
        Assert.That(f.Allocation.Operands[^1], Is.SameAs(target));
        Assert.That(f.Call.OpCode, Is.EqualTo(OpCode.Nop));
    }

    [TestCase("plain",false)] [TestCase("plain",true)] [TestCase("equal",false)] [TestCase("equal",true)]
    [TestCase("not-equal",true)] [TestCase("not",true)] [TestCase("alias",true)] [TestCase("overwritten",true)]
    [TestCase("entry-jump",true)]
    public void ActualConstructorRunsOnceWithPreparedArgumentsIndependentOfBlockOrder(string shape,bool reverseBlocks)
    {
        var f=Build(shape,reverseBlocks);
        Assert.That(ObjectConstructionRecovery.Run(f.Method),Is.True);
        Assert.That(f.Allocation.OpCode,Is.EqualTo(OpCode.ConstructObject));Assert.That(f.Call.OpCode,Is.EqualTo(OpCode.Nop));
        Assert.That(ObjectConstructionRecovery.Run(f.Method),Is.False);
        DeadCodeEliminator.Run(f.Method);LocalVariables.RemoveUnused(f.Method);
        Assert.That(f.Allocation.Sources.OfType<LocalVariable>().Count(),Is.EqualTo(4));
        var harness=new AggregateExecutionHarness(_app);var ctor=harness.Constructor(f.Ctor);
        ctor.CilMethodBody!.Instructions.Add(CilOpCodes.Ldarg_0);
        for(var arg=0;arg<4;arg++)ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg,ctor.Parameters[arg]);
        ctor.CilMethodBody!.Instructions.Add(CilOpCodes.Call,ctor.DeclaringModule!.DefaultImporter.ImportMethod(typeof(ConstructionObserver).GetMethod("Record")!));
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run=harness.Emit(f.Method).GetMethod("Run")!;
        var random=new Random(335);long[] edge=[0,long.MinValue,long.MaxValue,-1,0x7ff8000000000001];
        for(var trial=0;trial<3000;trial++)
        {
            var x=trial%3==0?17:(int)random.NextInt64(int.MinValue,(long)int.MaxValue+1);
            var bits=trial%7<edge.Length?edge[trial%7]:random.NextInt64(long.MinValue,long.MaxValue);
            var payload=trial%5==0?long.MinValue:random.NextInt64(long.MinValue,long.MaxValue);var value=BitConverter.Int64BitsToDouble(payload);
            object? tag=trial%11==0?null:new object();var failure=trial%47==0?new InvalidOperationException("observed"):null;
            ConstructionObserver.Calls=0;ConstructionObserver.Failure=failure;object? result=null;Exception? caught=null;
            try{result=run.Invoke(null,[x,bits,value,tag]);}catch(TargetInvocationException e){caught=e.InnerException;}
            Assert.That(ConstructionObserver.Calls,Is.EqualTo(1));Assert.That(caught,Is.SameAs(failure));
            Assert.That(ConstructionObserver.Flag,Is.EqualTo(x!=17));Assert.That(ConstructionObserver.Word,Is.EqualTo((long)((ulong)bits>>32)));
            Assert.That(ConstructionObserver.Bits,Is.EqualTo(payload));Assert.That(ConstructionObserver.Tag,Is.SameAs(tag));
            Assert.That(ConstructionObserver.Receiver,Is.Not.Null);
            if(failure==null)Assert.That(result,Is.SameAs(ConstructionObserver.Receiver));
        }
    }

    [TestCase("call")] [TestCase("read")] [TestCase("write")] [TestCase("divide")] [TestCase("escape")]
    [TestCase("unknown-branch")] [TestCase("return")] [TestCase("two-ctors")] [TestCase("wrong-type")]
    [TestCase("receiver-redefined")] [TestCase("missing-argument")] [TestCase("field-argument")]
    [TestCase("byref-argument")] [TestCase("pointer-argument")] [TestCase("failure-effect")]
    [TestCase("loop")] [TestCase("other-entry")] [TestCase("extra-edge")] [TestCase("interior-target")]
    public void UnprovedOrderingOrOwnershipLeavesTheOriginalRegion(string shape)
    {
        var f=Build();var at=f.Body.IndexOf(f.Call);var t=_app.SystemTypes;
        var tmp=new LocalVariable("tmp",new Register(null,"TMP"),t.SystemInt64Type);
        switch(shape)
        {
            case "call":f.Body.Insert(at,new(-1,OpCode.CallVoid,f.Type.Methods.First(m=>m.Name=="Run"),f.Parameters[0]));break;
            case "read":f.Body.Insert(at,new(-1,OpCode.Move,tmp,new MemoryOperand(f.Parameters[3])));break;
            case "write":f.Body.Insert(at,new(-1,OpCode.Move,new MemoryOperand(f.Parameters[3]),new Immediate(0)));break;
            case "divide":f.Body.Insert(at,new(-1,OpCode.Divide,tmp,f.Parameters[1],new Immediate(0)));break;
            case "escape":f.Body.Insert(at,new(-1,OpCode.Move,tmp,new AddressOf(f.Parameters[1])));break;
            case "unknown-branch":f.Body.First(i=>i.OpCode==OpCode.CheckEqual).SetOperand(1,f.Parameters[3]);break;
            case "return":f.Body.Insert(at,new(-1,OpCode.Return,f.Allocation.Destination!));break;
            case "two-ctors":f.Body.Insert(at+1,new(-1,OpCode.CallVoid,f.Call.Operands.ToList()));break;
            case "wrong-type":f.Allocation.SetOperand(1,t.SystemObjectType);break;
            case "receiver-redefined":f.Body.Insert(at,new(-1,OpCode.Move,f.Allocation.Destination!,new Immediate(0)));break;
            case "missing-argument":f.Call.RemoveOperandAt(f.Call.Operands.Count-1);break;
            case "field-argument":
                var field=((InjectedTypeAnalysisContext)f.Type).InjectFieldContext("Payload",t.SystemObjectType,FieldAttributes.Public);
                f.Call.SetOperand(5,new FieldReference(field,(LocalVariable)f.Allocation.Destination!,16));break;
            case "byref-argument":f.Parameters[3].Type=new ByRefTypeAnalysisContext(t.SystemInt32Type);break;
            case "pointer-argument":f.Parameters[3].Type=t.SystemIntPtrType;break;
            case "failure-effect":f.Body.Insert(f.Body.Count-1,new(-1,OpCode.Move,new MemoryOperand(f.Parameters[3]),new Immediate(0)));break;
            case "loop":f.Body.Insert(at,new(-1,OpCode.Jump,f.Body[at-1]));break;
        }
        Refresh(f);
        if(shape=="failure-effect")
        {
            var jump=f.Body.First(i=>i.OpCode==OpCode.ConditionalJump);jump.SetOperand(0,f.Body[^2]);Refresh(f);
        }
        var cfg=f.Method.ControlFlowGraph!;
        if(shape=="other-entry")
        {
            var callBlock=cfg.FindBlockByInstruction(f.Call)!;cfg.EntryBlock.Successors.Add(callBlock);callBlock.Predecessors.Add(cfg.EntryBlock);
        }
        if(shape=="extra-edge")
        {
            var allocationBlock=cfg.FindBlockByInstruction(f.Allocation)!;
            var extra=new Block{ID=cfg.Blocks.Max(b=>b.ID)+1,Instructions=[new(-1,OpCode.Return)],Predecessors=[allocationBlock],Successors=[cfg.ExitBlock]};
            cfg.Blocks.Add(extra);allocationBlock.Successors.Add(extra);cfg.ExitBlock.Predecessors.Add(extra);
        }
        if(shape=="interior-target")
        {
            var guard=f.Body.First(i=>i.OpCode==OpCode.ConditionalJump);guard.SetOperand(0,f.Call);
        }
        var before=string.Join("\n",f.Method.ControlFlowGraph!.Instructions);var locals=f.Method.Locals.ToArray();
        Assert.That(ObjectConstructionRecovery.Run(f.Method),Is.False);
        Assert.That(string.Join("\n",f.Method.ControlFlowGraph.Instructions),Is.EqualTo(before));Assert.That(f.Method.Locals,Is.EqualTo(locals));
    }

    [TestCase(false)] [TestCase(true)]
    public void ParameterlessConstructorAlsoRunsExactlyOnce(bool reverseBlocks)
    {
        var f=Build("equal",reverseBlocks);
        var ctor=((InjectedTypeAnalysisContext)f.Type).InjectMethodContext(".ctor",_app.SystemTypes.SystemVoidType,
            MethodAttributes.Public|MethodAttributes.SpecialName|MethodAttributes.RTSpecialName);
        f.Call.SetOperands(ctor,f.Allocation.Destination!);
        Assert.That(ObjectConstructionRecovery.Run(f.Method),Is.True);
        DeadCodeEliminator.Run(f.Method);LocalVariables.RemoveUnused(f.Method);
        var harness=new AggregateExecutionHarness(_app);var definition=harness.Constructor(ctor);
        definition.CilMethodBody!.Instructions.Add(CilOpCodes.Ldarg_0);
        definition.CilMethodBody.Instructions.Add(CilOpCodes.Call,definition.DeclaringModule!.DefaultImporter.ImportMethod(typeof(ConstructionObserver).GetMethod("RecordEmpty")!));
        definition.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run=harness.Emit(f.Method).GetMethod("Run")!;
        for(var trial=0;trial<3000;trial++)
        {
            var failure=trial%43==0?new InvalidOperationException("empty-ctor"):null;
            ConstructionObserver.Calls=0;ConstructionObserver.Failure=failure;object? result=null;Exception? caught=null;
            try{result=run.Invoke(null,[trial,(long)trial,(double)trial,new object()]);}catch(TargetInvocationException e){caught=e.InnerException;}
            Assert.That(ConstructionObserver.Calls,Is.EqualTo(1));Assert.That(caught,Is.SameAs(failure));
            if(failure==null)Assert.That(result,Is.SameAs(ConstructionObserver.Receiver));
        }
    }
}
