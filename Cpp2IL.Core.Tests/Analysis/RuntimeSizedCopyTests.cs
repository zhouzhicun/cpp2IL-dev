using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

[NonParallelizable]
public class RuntimeSizedCopyTests
{
    private ApplicationAnalysisContext _app = null!;
    [SetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private (InjectedMethodAnalysisContext Method, GenericParameterTypeAnalysisContext T) Make()
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "RuntimeSized" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static);
        var t = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, method);
        method.GenericParameters.Add(t); method.ReturnType = t;
        method.Locals = []; method.ParameterLocals = []; method.AnalysisWarnings = [];
        return (method, t);
    }
    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);

    private (InjectedMethodAnalysisContext Method, Instruction Call, LocalVariable Array, Instruction Multiply, Instruction Header, Instruction Guard) ArrayCopy(string operation)
    {
        var (method, t) = Make();
        var arrayType = new SzArrayTypeAnalysisContext(t);
        method.Parameters.Add(new InjectedParameterAnalysisContext("array", arrayType, ParameterAttributes.None, 0, method));
        method.Parameters.Add(new InjectedParameterAnalysisContext("from", _app.SystemTypes.SystemUInt64Type, ParameterAttributes.None, 1, method));
        method.Parameters.Add(new InjectedParameterAnalysisContext("to", _app.SystemTypes.SystemUInt64Type, ParameterAttributes.None, 2, method));
        var array = Local("array", arrayType); array.ParameterIndex = 0;
        var from = Local("from", _app.SystemTypes.SystemUInt64Type); from.ParameterIndex = 1;
        var to = Local("to", _app.SystemTypes.SystemUInt64Type); to.ParameterIndex = 2;
        var length = Local("length", _app.SystemTypes.SystemInt32Type);
        var failedFrom = Local("failedFrom", _app.SystemTypes.SystemBooleanType);
        var failedTo = Local("failedTo", _app.SystemTypes.SystemBooleanType);
        var sourceBytes = Local("sourceBytes"); var destBytes = Local("destBytes");
        var data = Local("data"); var source = Local("source"); var destination = Local("destination");
        var result = Local("result", t); var empty = Local("empty", t);
        var failure = new Instruction(20, OpCode.Return, empty);
        var multiply = new Instruction(5, OpCode.Multiply, sourceBytes, from, new RuntimeTypeSize(t)) { IntegerArithmeticWidth = 64 };
        var header = new Instruction(7, OpCode.Add, data, array, new Immediate(32)) { IntegerArithmeticWidth = 64 };
        var guard = new Instruction(1, OpCode.CheckGreaterOrEqualUnsigned, failedFrom, from, length) { IntegerComparisonWidth = 64 };
        var call = new Instruction(10, OpCode.Call, new Immediate(1), Local("nativeResult"), destination,
            operation == "memset" ? new Immediate(0) : source, new RuntimeTypeSize(t))
            { NativePrototype = NativeCallPrototype.Find(operation), Address = 0x1234 };
        method.ControlFlowGraph = new([
            new(0, OpCode.Move, length, new ArrayLength(array)), guard, new(2, OpCode.ConditionalJump, failure, failedFrom),
            new(3, OpCode.CheckGreaterOrEqualUnsigned, failedTo, to, length) { IntegerComparisonWidth = 64 },
            new(4, OpCode.ConditionalJump, failure, failedTo), multiply,
            new(6, OpCode.Multiply, destBytes, new RuntimeTypeSize(t), to) { IntegerArithmeticWidth = 64 }, header,
            new(8, OpCode.Add, source, sourceBytes, data) { IntegerArithmeticWidth = 64 },
            new(9, OpCode.Add, destination, data, destBytes) { IntegerArithmeticWidth = 64 }, call,
            new(11, OpCode.Move, result, new ArrayAccess(array, new Immediate(0))), new(12, OpCode.Return, result), failure]);
        method.Locals = [array, from, to, length, failedFrom, failedTo, sourceBytes, destBytes, data, source, destination, result, empty];
        method.ParameterLocals = [array, from, to];
        return (method, call, array, multiply, header, guard);
    }

    [TestCase("memcpy")] [TestCase("memmove")] [TestCase("memset")]
    public void SymbolicArrayCopyExecutesWholeElementsAndPreservesWideBounds(string operation)
    {
        var graph = ArrayCopy(operation);
        Assert.That(RuntimeSizedCopyRecovery.Run(graph.Method), Is.True);
        Assert.That(graph.Call.Operands[0], Is.TypeOf<ArrayAccess>());
        Assert.That(graph.Call.Address, Is.EqualTo(0x1234));
        Assert.That(RuntimeSizedCopyRecovery.Run(graph.Method), Is.False);
        DeadCodeEliminator.Run(graph.Method.ControlFlowGraph!);
        var run = new AggregateExecutionHarness(_app).Emit(graph.Method).GetMethod("Run")!;
        object[] values = [(byte)7, 456, Guid.NewGuid(), "reference", new object(), (1L, 2L, 3L)];
        foreach (var value in values)
        {
            var type = value.GetType(); var array = Array.CreateInstance(type, 2); array.SetValue(value, 1);
            var closed = run.MakeGenericMethod(type);
            var expected = operation == "memset" ? type.IsValueType ? Activator.CreateInstance(type) : null : value;
            Assert.That(closed.Invoke(null, [array, 1UL, 0UL]), Is.EqualTo(expected), type.FullName);
            Assert.That(array.GetValue(0), Is.EqualTo(expected));
            // A wide native index may have a valid low word but must still fail its original guard.
            closed.Invoke(null, [array, 0x100000001UL, 0UL]);
            Assert.That(array.GetValue(0), Is.EqualTo(expected));
            closed.Invoke(null, [array, 1UL, 0x100000000UL]);
            Assert.That(array.GetValue(0), Is.EqualTo(expected));
        }
    }

    [TestCase("wrong-stride")] [TestCase("wrong-copy-size")] [TestCase("partial-header")]
    [TestCase("narrow-multiply")] [TestCase("narrow-address")] [TestCase("narrow-guard")]
    [TestCase("wrong-index")]
    public void SymbolicArrayCopyRejectsIncompleteProof(string variant)
    {
        var graph = ArrayCopy("memmove");
        var (_, other) = Make();
        if (variant == "wrong-stride") graph.Multiply.SetOperand(2, new RuntimeTypeSize(other));
        if (variant == "wrong-copy-size") graph.Call.SetOperand(4, new RuntimeTypeSize(other));
        if (variant == "partial-header") graph.Header.SetOperand(2, new Immediate(36));
        if (variant == "narrow-multiply") graph.Multiply.IntegerArithmeticWidth = 32;
        if (variant == "narrow-address") graph.Header.IntegerArithmeticWidth = 32;
        if (variant == "narrow-guard") graph.Guard.IntegerComparisonWidth = 32;
        if (variant == "wrong-index") graph.Guard.SetOperand(1, Local("different", _app.SystemTypes.SystemUInt64Type));
        Assert.That(RuntimeSizedCopyRecovery.Run(graph.Method), Is.False);
        Assert.That(graph.Call.OpCode, Is.EqualTo(OpCode.Call));
    }

    [TestCase("exact",true)] [TestCase("escaped",false)] [TestCase("wrong-copy-size",false)]
    [TestCase("input-alias",false)] [TestCase("live-return",false)] [TestCase("narrow-allocation",false)]
    public void PrivateRuntimeSizedCopyBufferPreservesWholeGenericValue(string variant,bool expected)
    {
        var (method,t)=Make();
        method.Parameters.Add(new InjectedParameterAnalysisContext("input",t,ParameterAttributes.None,0,method));
        var input=Local("input",t);input.ParameterIndex=0;
        var result=Local("result",t);var frame=Local("stack_-40");var sum=Local("sum");var aligned=Local("aligned");var buffer=Local("buffer");
        var nativeResult=Local("nativeResult");
        var first=new Instruction(3,OpCode.Call,new Immediate(1),nativeResult,buffer,new AddressOf(input),new RuntimeTypeSize(t))
            {NativePrototype=NativeCallPrototype.Find("memcpy"),Address=0x1000};
        var second=new Instruction(4,OpCode.Call,new Immediate(1),Local("copyReturn"),new AddressOf(result),buffer,
            new RuntimeTypeSize(variant=="wrong-copy-size" ? _app.SystemTypes.SystemInt64Type : t))
            {NativePrototype=NativeCallPrototype.Find("memcpy"),Address=0x1004};
        List<Instruction> code=[new(0,OpCode.Add,sum,new RuntimeTypeSize(t),new Immediate(15)){IntegerArithmeticWidth=64},
            new(1,OpCode.And,aligned,sum,new Immediate(0x1FFFFFFF0)){IntegerArithmeticWidth=64},
            new(2,OpCode.Subtract,buffer,new AddressOf(frame),aligned){IntegerArithmeticWidth=variant=="narrow-allocation" ? 32 : 64},first,second,new(5,OpCode.Return,result)];
        if(variant=="escaped")code.Insert(4,new(6,OpCode.CallVoid,new Immediate(123),buffer));
        if(variant=="input-alias")first.SetOperand(3,buffer);
        if(variant=="live-return")code.Insert(4,new(6,OpCode.CallVoid,new Immediate(123),nativeResult));
        method.Locals=[input,result,frame,sum,aligned,buffer,nativeResult];method.ParameterLocals=[input];method.ControlFlowGraph=new(code);
        Assert.That(RuntimeSizedCopyRecovery.Run(method),Is.EqualTo(expected));
        if(!expected){Assert.That(first.OpCode,Is.EqualTo(OpCode.Call));return;}
        Assert.That(second.OpCode,Is.EqualTo(OpCode.WriteLocal));Assert.That(first.Address,Is.EqualTo(0x1000));
        Assert.That(RuntimeSizedCopyRecovery.Run(method),Is.False);
        DeadCodeEliminator.Run(method.ControlFlowGraph!);
        var run=new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        foreach(var value in new object[]{123,"reference",new object(),(1L,2L,3L),Guid.NewGuid()})
            Assert.That(run.MakeGenericMethod(value.GetType()).Invoke(null,[value]),Is.EqualTo(value));
    }

    [Test]
    public void FieldCopyReadsTheFieldAtTheCopyNotWhenItsAddressWasTaken()
    {
        var type=_app.SystemTypes.SystemInt32Type;
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","CopiedField"+Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var field=owner.InjectFieldContext("value",type,FieldAttributes.Public);
        var method=owner.InjectMethodContext("Run",type,MethodAttributes.Public|MethodAttributes.Static,owner);
        var instance=Local("owner",owner);instance.ParameterIndex=0;
        var pointer=Local("address",new ByRefTypeAnalysisContext(type));var result=Local("result",type);
        var member=new FieldReference(field,instance,-1);
        var copy=new Instruction(2,OpCode.Call,new Immediate(1),Local("nativeResult"),new AddressOf(result),pointer,new RuntimeTypeSize(type))
            {NativePrototype=NativeCallPrototype.Find("memcpy")};
        method.Locals=[instance,pointer,result];method.ParameterLocals=[instance];method.AnalysisWarnings=[];
        method.ControlFlowGraph=new([new(0,OpCode.Move,pointer,new AddressOf(member)),new(1,OpCode.Move,member,new Immediate(9)),copy,new(3,OpCode.Return,result)]);
        Assert.That(RuntimeSizedCopyRecovery.Run(method),Is.True);
        DeadCodeEliminator.Run(method.ControlFlowGraph!);
        var run=new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var receiver=System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(run.GetParameters()[0].ParameterType);
        receiver.GetType().GetField("value")!.SetValue(receiver,3);
        Assert.That(run.Invoke(null,[receiver]),Is.EqualTo(9));
    }

    [TestCase("exact",true)] [TestCase("wrong-field-type",false)] [TestCase("escaped",false)]
    public void PrivateBufferCanWriteAProvenFieldAtItsConsumer(string variant,bool expected)
    {
        var type=_app.SystemTypes.SystemInt32Type;
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","WrittenBuffer"+Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var field=owner.InjectFieldContext("value",variant=="wrong-field-type" ? _app.SystemTypes.SystemInt64Type : type,FieldAttributes.Public);
        var method=owner.InjectMethodContext("Run",type,MethodAttributes.Public|MethodAttributes.Static,owner,type);
        var receiver=Local("owner",owner);receiver.ParameterIndex=0;
        var input=Local("input",type);input.ParameterIndex=1;
        var result=Local("result",type);var frame=Local("stack_-40");var sum=Local("sum");var aligned=Local("aligned");var buffer=Local("buffer");
        var member=new FieldReference(field,receiver,-1);
        var first=new Instruction(3,OpCode.Call,new Immediate(1),Local("nativeResult"),buffer,new AddressOf(input),new RuntimeTypeSize(type))
            {NativePrototype=NativeCallPrototype.Find("memcpy"),Address=0x1000};
        var second=new Instruction(4,OpCode.Call,new Immediate(1),Local("copyReturn"),new AddressOf(member),buffer,new RuntimeTypeSize(type))
            {NativePrototype=NativeCallPrototype.Find("memcpy"),Address=0x1004};
        List<Instruction> code=[new(0,OpCode.Add,sum,new RuntimeTypeSize(type),new Immediate(15)){IntegerArithmeticWidth=64},
            new(1,OpCode.And,aligned,sum,new Immediate(0x1FFFFFFF0)){IntegerArithmeticWidth=64},
            new(2,OpCode.Subtract,buffer,new AddressOf(frame),aligned){IntegerArithmeticWidth=64},first,second,
            new(5,OpCode.Move,result,member),new(6,OpCode.Return,result)];
        if(variant=="escaped")code.Insert(4,new(7,OpCode.CallVoid,new Immediate(123),buffer));
        method.Locals=[receiver,input,result,frame,sum,aligned,buffer];method.ParameterLocals=[receiver,input];method.ControlFlowGraph=new(code);
        Assert.That(RuntimeSizedCopyRecovery.Run(method),Is.EqualTo(expected));
        if(!expected)return;
        Assert.That(second.OpCode,Is.EqualTo(OpCode.Move));Assert.That(second.Address,Is.EqualTo(0x1004));
        Assert.That(second.Operands[0],Is.SameAs(member));
        DeadCodeEliminator.Run(method.ControlFlowGraph!);
        var run=new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var instance=System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(run.GetParameters()[0].ParameterType);
        Assert.That(run.Invoke(null,[instance,456]),Is.EqualTo(456));
        Assert.That(instance.GetType().GetField("value")!.GetValue(instance),Is.EqualTo(456));
    }

    [TestCase("exact", true)] [TestCase("no-layout", false)] [TestCase("offset", false)]
    [TestCase("wide", false)] [TestCase("signed", false)] [TestCase("ordered", false)] [TestCase("instance", false)]
    public void SizeRequiresExactRuntimeClassAndUnsignedWordAccess(string variant, bool expected)
    {
        var (method, t) = Make();
        if (variant != "no-layout") RuntimeLayoutContract.Attach(_app, new Dictionary<string, int> { ["Il2CppClass.stack_slot_size"] = 0xFC });
        var owner = Local("class", variant == "instance" ? t : new RuntimeClassTypeAnalysisContext(t, _app.Assemblies.First()));
        var size = Local("size");
        var load = new Instruction(0, OpCode.Move, size, new MemoryOperand(owner, addend: variant == "offset" ? 0x100 : 0xFC))
        { MemoryAccessSize = variant == "wide" ? 8 : 4,
          NativeMemoryAccess = new(variant == "wide" ? 8 : 4, variant == "wide" ? 64 : 32, variant == "signed", false, variant == "ordered") };
        method.ControlFlowGraph = new([load, new(1, OpCode.Return)]);
        Assert.That(RuntimeTypeSizeRecovery.Run(method), Is.EqualTo(expected));
        if (expected)
        {
            Assert.That(load.Operands[1], Is.EqualTo(new RuntimeTypeSize(t)));
            Assert.That(load.NativeMemoryAccess, Is.Null);
            Assert.That(RuntimeTypeSizeRecovery.Run(method), Is.False);
        }
    }

    [Test]
    public void ArrayStrideRetainsItsElementTypeAcrossClosedInstantiations()
    {
        var (method, t) = Make();
        RuntimeLayoutContract.Attach(_app, new Dictionary<string, int> { ["Il2CppClass.element_size"] = 0x104 });
        method.ReturnType = _app.SystemTypes.SystemUInt32Type;
        var array = new SzArrayTypeAnalysisContext(t);
        var owner = Local("arrayClass", new RuntimeClassTypeAnalysisContext(array, _app.Assemblies.First()));
        var size = Local("size"); method.Locals.AddRange([owner, size]);
        var load = new Instruction(0, OpCode.Move, size, new MemoryOperand(owner, addend: 0x104))
            { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false), Address = 0x1234 };
        method.ControlFlowGraph = new([load, new(1, OpCode.Return, size)]);
        Assert.That(RuntimeTypeSizeRecovery.Run(method), Is.True);
        Assert.That(load.Operands[1], Is.EqualTo(new RuntimeTypeSize(t)));
        Assert.That(load.Address, Is.EqualTo(0x1234));
        Assert.That(RuntimeTypeSizeRecovery.Run(method), Is.False);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        foreach (var (type, expected) in new[] { (typeof(byte), 1u), (typeof(int), 4u), (typeof(Guid), 16u),
                     (typeof(string), (uint)IntPtr.Size), (typeof(object[]), (uint)IntPtr.Size) })
            Assert.That(run.MakeGenericMethod(type).Invoke(null, null), Is.EqualTo(expected), type.FullName);
    }

    [TestCase("not-array")] [TestCase("instance")] [TestCase("wide")] [TestCase("signed")]
    [TestCase("ordered")] [TestCase("floating")] [TestCase("index")] [TestCase("offset")]
    [TestCase("missing-layout")]
    public void ArrayStrideRejectsUnprovedRuntimeAccess(string variant)
    {
        var (method, t) = Make();
        RuntimeLayoutContract.Attach(_app, new Dictionary<string, int>
            { [variant == "missing-layout" ? "Il2CppClass.stack_slot_size" : "Il2CppClass.element_size"] = variant == "missing-layout" ? 0xFC : 0x104 });
        var array = new SzArrayTypeAnalysisContext(t);
        TypeAnalysisContext represented = variant == "not-array" ? t : array;
        var owner = Local("arrayClass", variant == "instance" ? array : new RuntimeClassTypeAnalysisContext(represented, _app.Assemblies.First()));
        var load = new Instruction(0, OpCode.Move, Local("size"), new MemoryOperand(owner,
            variant == "index" ? Local("index") : null, variant == "offset" ? 0x108 : 0x104))
            { MemoryAccessSize = variant == "wide" ? 8 : 4,
                NativeMemoryAccess = new(variant == "wide" ? 8 : 4, variant == "wide" ? 64 : 32,
                    variant == "signed", variant == "floating", variant == "ordered") };
        method.ControlFlowGraph = new([load, new(1, OpCode.Return)]);
        Assert.That(RuntimeTypeSizeRecovery.Run(method), Is.False);
        Assert.That(load.Operands[1], Is.TypeOf<MemoryOperand>());
    }

    [Test]
    public void RecoveredOperationExecutesForReferenceAndSeveralValueSizes([Values("memcpy", "memmove", "memset")] string operation, [Values] bool mutateSource)
    {
        var (method, t) = Make();
        method.Parameters.Add(new InjectedParameterAnalysisContext("input", t, ParameterAttributes.None, 0, method));
        var input = Local("input", t); input.ParameterIndex = 0;
        var destination = Local("destination", t);
        var size = Local("size", _app.SystemTypes.SystemUInt32Type);
        var extendedSize = Local("extended", _app.SystemTypes.SystemUInt64Type);
        var call = new Instruction(3, OpCode.Call, new Immediate(1), Local("nativeResult"), new AddressOf(destination),
            operation == "memset" ? new Immediate(0) : new AddressOf(input), extendedSize)
            { NativePrototype = NativeCallPrototype.Find(operation), Address = 0x1000 };
        List<Instruction> instructions = [new(0, OpCode.Move, size, new RuntimeTypeSize(t)),
            new(1, OpCode.Move, extendedSize, size) { IntegerMoveWidth = 32 }, new(2, OpCode.Jump, call), call,
            new(5, OpCode.Return, destination)];
        if (mutateSource) instructions.Insert(instructions.Count - 1, new(4, OpCode.WriteLocal, input, new Immediate(0)));
        method.ControlFlowGraph = new(instructions);
        method.Locals = [input, destination, size, extendedSize]; method.ParameterLocals = [input];
        Assert.That(RuntimeSizedCopyRecovery.Run(method), Is.True);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.WriteLocal));
        Assert.That(call.Address, Is.EqualTo(0x1000));
        Assert.That(RuntimeSizedCopyRecovery.Run(method), Is.False);
        SsaSimplifier.Run(method);
        Simplifier.Simplify(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        object[] values = [123, 123456789012345L, Guid.NewGuid(), "reference", new object(), (42L, 43L, 44L)];
        foreach (var value in values)
        {
            var type = value.GetType();
            var actual = run.MakeGenericMethod(type).Invoke(null, [value]);
            var expected = operation == "memset" ? type.IsValueType ? Activator.CreateInstance(type) : null : value;
            Assert.That(actual, Is.EqualTo(expected), type.FullName);
        }
    }

    [Test]
    public void UsedNativeReturnStillNamesTheDestinationStorage()
    {
        var (method, t) = Make();
        var destination = Local("destination", t); var returned = Local("returned");
        var call = new Instruction(0, OpCode.Call, new Immediate(1), returned, new AddressOf(destination), new Immediate(0), new RuntimeTypeSize(t))
            { NativePrototype = NativeCallPrototype.Find("memset") };
        var use = new Instruction(1, OpCode.Return, returned);
        method.ControlFlowGraph = new([call, use]);
        Assert.That(RuntimeSizedCopyRecovery.Run(method), Is.True);
        var preserved = method.ControlFlowGraph.Instructions.Single(i => i.OpCode == OpCode.Move);
        Assert.That(preserved.Operands[0], Is.SameAs(returned));
        Assert.That(preserved.Operands[1], Is.TypeOf<AddressOf>());
        Assert.That(((AddressOf)preserved.Operands[1]).Target, Is.SameAs(destination));
    }

    [Test]
    public void NonDominatingSizeDoesNotEnableCopy()
    {
        var (method, t) = Make();
        var size = Local("size"); var destination = Local("destination", t);
        var call = new Instruction(3, OpCode.Call, new Immediate(1), Local("result"), new AddressOf(destination), new Immediate(0), size)
            { NativePrototype = NativeCallPrototype.Find("memset") };
        method.ControlFlowGraph = new([new(0, OpCode.ConditionalJump, call, Local("condition")),
            new(1, OpCode.Move, size, new RuntimeTypeSize(t)), new(2, OpCode.Jump, call), call, new(4, OpCode.Return)]);
        Assert.That(RuntimeSizedCopyRecovery.Run(method), Is.False);
    }

    [TestCase("other-T")] [TestCase("frame")] [TestCase("raw-pointer")] [TestCase("narrow-size")]
    [TestCase("changed-size")] [TestCase("nonzero")] [TestCase("checked-copy")]
    public void InsufficientOrConflictingExtentEvidenceKeepsNativeCall(string variant)
    {
        var (method, t) = Make();
        var (_, otherT) = Make();
        var destination = Local(variant == "frame" ? "stack_-80" : "destination", variant == "other-T" ? otherT : t);
        var size = Local("size");
        var define = new Instruction(0, OpCode.Move, size, new RuntimeTypeSize(t)) { IntegerMoveWidth = variant == "narrow-size" ? 16 : 64 };
        var call = new Instruction(2, OpCode.Call, new Immediate(1), Local("result"),
            variant == "raw-pointer" ? destination : new AddressOf(destination), new Immediate(variant == "nonzero" ? 1 : 0), size)
            { NativePrototype = NativeCallPrototype.Find(variant == "checked-copy" ? "__memcpy_chk" : "memset") };
        var instructions = new List<Instruction> { define };
        if (variant == "changed-size") instructions.Add(new(1, OpCode.Move, size, new Immediate(3)));
        instructions.Add(call); instructions.Add(new(3, OpCode.Return));
        method.ControlFlowGraph = new(instructions);
        Assert.That(RuntimeSizedCopyRecovery.Run(method), Is.False);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call));
    }

    [TestCase(false)] [TestCase(true)]
    public void SymbolicSizeEmissionUsesClosedInstantiation(bool wide)
    {
        var (method, t) = Make(); method.ReturnType = wide ? _app.SystemTypes.SystemUInt64Type : _app.SystemTypes.SystemUInt32Type;
        method.ControlFlowGraph = new([new(0, OpCode.Return, new RuntimeTypeSize(t))]);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        foreach (var (type, expected) in new[] { (typeof(byte), 1u), (typeof(int), 4u), (typeof(long), 8u),
                     (typeof(Guid), 16u), (typeof(string), (uint)IntPtr.Size) })
            Assert.That(run.MakeGenericMethod(type).Invoke(null, null), Is.EqualTo(expected));
    }

    [Test]
    public void NativeWideArithmeticZeroExtendsTheSymbolicSize()
    {
        var (method, t) = Make(); method.ReturnType = _app.SystemTypes.SystemUInt64Type;
        var result = Local("result", method.ReturnType); method.Locals.Add(result);
        method.ControlFlowGraph = new([new(0, OpCode.Add, result, new RuntimeTypeSize(t), new Immediate(0x100000000))
            { IntegerArithmeticWidth = 64 }, new(1, OpCode.Return, result)]);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        Assert.That(run.MakeGenericMethod(typeof(Guid)).Invoke(null, null), Is.EqualTo(0x100000010UL));
    }
}
