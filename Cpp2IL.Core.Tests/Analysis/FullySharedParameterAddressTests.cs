using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

[NonParallelizable]
public class FullySharedParameterAddressTests
{
    private ApplicationAnalysisContext _app = null!;
    private const ulong Entry = 0xFFFFFFFFFE001000;
    [SetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    [TearDown] public void Cleanup() => _app.MethodsByAddress.Remove(Entry);
    private sealed class NativeMethod(TypeAnalysisContext owner, TypeAnalysisContext result)
        : InjectedMethodAnalysisContext(owner,"Run",result,MethodAttributes.Public|MethodAttributes.Static,[])
    { public override ulong UnderlyingPointer => Entry; }
    private static LocalVariable Local(string name, TypeAnalysisContext? type=null) => new(name,new Register(null,name),type);

    private (MethodAnalysisContext Method, Instruction Phi, Instruction Branch, LocalVariable Input) Make(string variant)
    {
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","SelectedValue"+Guid.NewGuid().ToString("N"),_app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var method=new NativeMethod(owner,_app.SystemTypes.SystemVoidType);
        var t=new GenericParameterTypeAnalysisContext("T",0,Il2CppTypeEnum.IL2CPP_TYPE_MVAR,GenericParameterAttributes.None,method);
        method.GenericParameters.Add(t);method.ReturnType=t;
        method.Parameters.Add(new InjectedParameterAnalysisContext("input",t,ParameterAttributes.None,0,method));
        var marker=new InjectedTypeAnalysisContext(owner.DeclaringAssembly,"Unity.IL2CPP.Metadata","__Il2CppFullySharedGenericType",_app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        if(variant!="no-abi")_app.MethodsByAddress[Entry]=[method,new ConcreteGenericMethodAnalysisContext(method,[],[marker])];
        if(variant!="no-layout")RuntimeLayoutContract.Attach(_app,new Dictionary<string,int>{["Il2CppClass.byval_arg"]=32,
            ["Il2CppType.size"]=variant=="type-extent" ? 8 : 16,["Il2CppClass.size"]=variant=="class-extent" ? 40 : 312},
            "         0 | struct Il2CppType\n    11:7-7 |   unsigned int valuetype\n           | [sizeof=16, dsize=16, align=8,\n           |  nvsize=16, nvalign=8]\n");
        var input=Local("X0",t);input.ParameterIndex=0;
        var slot=Local("stack_-20",t);var klass=Local("class",new RuntimeClassTypeAnalysisContext(variant=="other-type" ? _app.SystemTypes.SystemObjectType : t,owner.DeclaringAssembly));
        var flags=Local("flags");var condition=Local("condition",_app.SystemTypes.SystemBooleanType);
        var valueAddress=Local("valueAddress");var referenceAddress=Local("referenceAddress");var merged=Local("merged");var result=Local("result",t);
        var store=new Instruction(0,OpCode.Move,slot,input){MemoryAccessSize=variant=="narrow-store" ? 4 : 8,
            NativeMemoryAccess=new(variant=="narrow-store" ? 4 : 8,variant=="narrow-store" ? 32 : 64,false,false,false)};
        var load=new Instruction(1,OpCode.Move,flags,new MemoryOperand(klass,addend:variant=="wrong-offset" ? 44 : 40))
            {MemoryAccessSize=4,NativeMemoryAccess=new(4,variant=="wide-load" ? 64 : 32,false,false,variant=="ordered")};
        var compare=new Instruction(2,variant=="unsigned" ? OpCode.CheckGreaterOrEqualUnsigned : variant is "inverted" or "value-taken" ? OpCode.CheckLess : OpCode.CheckGreaterOrEqual,
            condition,flags,new Immediate(0)){IntegerComparisonWidth=variant=="wide-compare" ? 64 : 32};
        var valueMove=new Instruction(4,OpCode.Move,valueAddress,input){IntegerMoveWidth=variant=="narrow-pointer" ? 32 : 64};
        var referenceMove=new Instruction(6,OpCode.Move,referenceAddress,new AddressOf(slot)){IntegerMoveWidth=64};
        if(variant=="value-taken") { valueMove.SetOperand(1,new AddressOf(slot));referenceMove.SetOperand(1,input); }
        var phi=new Instruction(8,OpCode.Phi,merged,referenceAddress,valueAddress){Address=0x1080};
        var branch=new Instruction(3,OpCode.ConditionalJump,referenceMove,condition);
        var copy=new Instruction(9,OpCode.Call,new Immediate(1),Local("nativeResult"),new AddressOf(result),merged,new RuntimeTypeSize(t))
            {NativePrototype=NativeCallPrototype.Find("memcpy"),Address=0x1090};
        List<Instruction> code=[store,load,compare,branch,valueMove,new(5,OpCode.Jump,phi),referenceMove,new(7,OpCode.Jump,phi),phi,copy,new(10,OpCode.Return,result)];
        if(variant=="clobbered-slot")code.Insert(2,new(11,OpCode.Move,slot,new Immediate(0)){MemoryAccessSize=8,NativeMemoryAccess=new(8,64,false,false,false)});
        if(variant=="observable-arm")code.Insert(5,new(12,OpCode.CallVoid,new Immediate(1234)));
        method.Locals=[input,slot,klass,flags,condition,valueAddress,referenceAddress,merged,result];method.ParameterLocals=[input];method.AnalysisWarnings=[];
        method.ControlFlowGraph=new(code);
        var join=method.ControlFlowGraph.FindBlockByInstruction(phi)!;
        phi.SetOperands([merged,..join.Predecessors.Select(p=>p.Instructions.Contains(referenceMove) ? (IOperand)referenceAddress : valueAddress)]);
        if(variant=="other-phi")join.Instructions.Insert(0,new(-1,OpCode.Phi,Local("otherChoice",_app.SystemTypes.SystemInt32Type),new Immediate(1),new Immediate(2)));
        return (method,phi,branch,input);
    }

    [TestCase("exact")] [TestCase("value-taken")]
    public void SharedRepresentationSelectionExecutesForValuesAndReferences(string variant)
    {
        var f=Make(variant);
        Assert.That(FullySharedParameterAddressRecovery.Run(f.Method),Is.True);
        Assert.That(f.Phi.Operands[1],Is.TypeOf<AddressOf>());
        Assert.That(((AddressOf)f.Phi.Operands[1]).Target,Is.SameAs(f.Input));
        Assert.That(f.Phi.Address,Is.EqualTo(0x1080));
        Assert.That(FullySharedParameterAddressRecovery.Run(f.Method),Is.False);
        Assert.That(RuntimeSizedCopyRecovery.Run(f.Method),Is.True);
        DeadCodeEliminator.Run(f.Method);SsaSimplifier.Run(f.Method);SsaForm.Remove(f.Method);Simplifier.Simplify(f.Method);LocalVariables.RemoveUnused(f.Method);
        var run=new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        var emitted=f.Method.GetExtraData<AsmResolver.DotNet.MethodDefinition>("AsmResolverMethod")!;
        Assert.That(emitted.CilMethodBody!.Instructions.Any(i=>i.Operand is AsmResolver.DotNet.IMethodDescriptor m && m.Name=="NoteDecompilerIssue"),Is.False);
        foreach(var value in new object[]{17,"text",new object(),Guid.NewGuid(),(1L,2L,3L)})
            Assert.That(run.MakeGenericMethod(value.GetType()).Invoke(null,[value]),Is.EqualTo(value));
        Assert.That(run.MakeGenericMethod(typeof(string)).Invoke(null,[null]),Is.Null);
    }

    [TestCase("no-abi")] [TestCase("no-layout")] [TestCase("other-type")] [TestCase("narrow-store")]
    [TestCase("wide-load")] [TestCase("ordered")] [TestCase("unsigned")] [TestCase("wide-compare")]
    [TestCase("narrow-pointer")] [TestCase("clobbered-slot")] [TestCase("inverted")] [TestCase("wrong-offset")]
    [TestCase("observable-arm")]
    [TestCase("type-extent")] [TestCase("class-extent")]
    public void IncompleteOrReversedProofKeepsNativeSelection(string variant)
    {
        var f=Make(variant);
        Assert.That(FullySharedParameterAddressRecovery.Run(f.Method),Is.False);
        Assert.That(f.Phi.OpCode,Is.EqualTo(OpCode.Phi));
        Assert.That(f.Branch.OpCode,Is.EqualTo(OpCode.ConditionalJump));
    }

    [Test]
    public void AnotherPhiKeepsItsOriginalControlFlow()
    {
        var f=Make("other-phi");
        Assert.That(FullySharedParameterAddressRecovery.Run(f.Method),Is.True);
        Assert.That(f.Phi.OpCode,Is.EqualTo(OpCode.Move));
        Assert.That(f.Branch.OpCode,Is.EqualTo(OpCode.ConditionalJump));
        Assert.That(f.Branch.Operands[1],Is.TypeOf<LocalVariable>());
    }
}
