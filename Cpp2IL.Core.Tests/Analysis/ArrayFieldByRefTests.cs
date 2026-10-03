using System;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;
using OpCode = Cpp2IL.Core.ISIL.OpCode;

namespace Cpp2IL.Core.Tests.Analysis;

public class ArrayFieldByRefTests
{
    [TestCase(false, 0, 3)] [TestCase(true, 0, 3)] [TestCase(true, 8, 3)]
    [TestCase(false, 0, 2)] [TestCase(true, 8, 2)]
    public void FixedAllocationProvesConstantFieldAddressWithoutARepeatedGuard(bool nativeHelper, int fieldOffset, int count)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Allocated" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("First", t.SystemInt64Type, FieldAttributes.Public); owner.InjectFieldContext("Second", t.SystemInt64Type, FieldAttributes.Public);
        var element = new GenericInstanceTypeAnalysisContext(owner, []); var arrayType = new SzArrayTypeAnalysisContext(element);
        var method = owner.InjectMethodContext("Run", arrayType, MethodAttributes.Public | MethodAttributes.Static);
        var consumer = owner.InjectMethodContext("Store", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, new ByRefTypeAnalysisContext(t.SystemInt64Type));
        var array = new LocalVariable("array", new(null, "ARRAY"), arrayType);
        var alias = new LocalVariable("alias", new(null, "ALIAS"), arrayType);
        var pointer = new LocalVariable("pointer", new(null, "POINTER"), new ByRefTypeAnalysisContext(t.SystemInt64Type));
        var allocation = nativeHelper ? new Instruction(0, OpCode.Call, new StringLiteral("SzArrayNew"), array, arrayType, new Immediate(count))
            : new(0, OpCode.NewArr, array, arrayType, new Immediate(count));
        var address = new Instruction(2, OpCode.Add, pointer, alias, new Immediate(32 + 2 * 16 + fieldOffset)) { IntegerArithmeticWidth = 64 };
        method.ParameterLocals = []; method.Locals = [array, alias, pointer]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([allocation, new(1, OpCode.Move, alias, array) { IntegerMoveWidth = 64 }, address,
            new(3, OpCode.CallVoid, consumer, pointer) { CallArgumentLayout = CallArgumentLayout.Signature }, new(4, OpCode.Return, array)]);
        Assert.That(ArrayElementAddressRecovery.Run(method), Is.EqualTo(count > 2));
        if (count <= 2) { Assert.That(address.OpCode, Is.EqualTo(OpCode.Add)); return; }
        Assert.That(ArrayElementAddressRecovery.Run(method), Is.False);
        ArrayRecovery.Run(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var harness = new AggregateExecutionHarness(_app); var helper = harness.Method(consumer); helper.CilMethodBody = new();
        helper.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); helper.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I8, 123456789L);
        helper.CilMethodBody.Instructions.Add(CilOpCodes.Stind_I8); helper.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(method).GetMethod("Run")!; var result = (Array)run.Invoke(null, [])!;
        for (var i = 0; i < result.Length; i++)
            Assert.That(AggregateExecutionHarness.Flatten(result.GetValue(i)!),
                Is.EqualTo(new long[] { i == 2 && fieldOffset == 0 ? 123456789L : 0, i == 2 && fieldOffset == 8 ? 123456789L : 0 }));
    }

    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app=TestGameLoader.LoadSimple2019Game();
    private sealed record Flow(MethodAnalysisContext Method, MethodAnalysisContext Consumer, Instruction Address,
        Instruction Multiply, Instruction Compare, LocalVariable Intermediate, int FieldOffset);
    private Flow Build(bool nested, int leaf=1)
    {
        var t=_app.SystemTypes;
        GenericInstanceTypeAnalysisContext Record(params (string Name,TypeAnalysisContext Type)[] fields)
        {
            var d=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Tests","Record"+Guid.NewGuid().ToString("N"),t.SystemValueTypeType,TypeAttributes.Public|TypeAttributes.SequentialLayout);
            foreach(var f in fields)d.InjectFieldContext(f.Name,f.Type,FieldAttributes.Public);
            return new(d,[]);
        }
        var pair=Record(("Value",t.SystemInt64Type),("Other",t.SystemInt64Type));
        var element=nested?Record(("Head",t.SystemInt64Type),("Payload",pair),("Tail",t.SystemInt64Type))
            :Record(("Head",t.SystemInt64Type),("Value",t.SystemInt64Type),("Tail",t.SystemInt64Type));
        var fieldOffset=nested?8+leaf*8:leaf*8;
        var method=((InjectedTypeAnalysisContext)element.GenericType).InjectMethodContext("Run",t.SystemInt32Type,MethodAttributes.Public|MethodAttributes.Static,new SzArrayTypeAnalysisContext(element),t.SystemUInt64Type);
        var p=method.Parameters.Select((x,i)=>new LocalVariable(x.ParameterName,new(null,"P"+i),x.ParameterType){ParameterIndex=i}).ToArray();
        var condition=new LocalVariable("condition",new(null,"COND"),t.SystemBooleanType);
        var bytes=new LocalVariable("bytes",new(null,"BYTES"),t.SystemUInt64Type);
        var intermediate=new LocalVariable("base",new(null,"BASE"));
        var pointer=new LocalVariable("pointer",new(null,"PTR"),new ByRefTypeAnalysisContext(t.SystemInt64Type));
        var consumer=((InjectedTypeAnalysisContext)element.GenericType).InjectMethodContext("Store",t.SystemVoidType,MethodAttributes.Public|MethodAttributes.Static,new ByRefTypeAnalysisContext(t.SystemInt64Type));
        var compare=new Instruction(0,OpCode.CheckGreaterOrEqualUnsigned,condition,p[1],new ArrayLength(p[0])){IntegerComparisonWidth=64};
        var multiply=new Instruction(2,OpCode.Multiply,bytes,p[1],new Immediate(TypeSizes.UnboxedSize(element,8))){IntegerArithmeticWidth=64};
        var first=new Instruction(3,OpCode.Add,intermediate,p[0],bytes){IntegerArithmeticWidth=64,Address=0x1014};
        var address=new Instruction(4,OpCode.Add,pointer,intermediate,new Immediate(32+fieldOffset)){IntegerArithmeticWidth=64,Address=0x1018};
        var failure=new Instruction(7,OpCode.Return,new Immediate(-1));
        method.ControlFlowGraph=new([compare,new(1,OpCode.ConditionalJump,failure,condition),multiply,first,address,
            new(5,OpCode.CallVoid,consumer,pointer){CallArgumentLayout=CallArgumentLayout.Signature},new(6,OpCode.Return,new Immediate(1)),failure]);
        method.Locals=[..p,condition,bytes,intermediate,pointer];method.ParameterLocals=[..p];method.AnalysisWarnings=[];
        return new(method,consumer,address,multiply,compare,intermediate,fieldOffset);
    }

    // Real emitted CIL must pass the original field storage, not a copied struct field.
    [TestCase(false,0)] [TestCase(false,1)] [TestCase(true,0)] [TestCase(true,1)]
    public void CallWritesTheOriginalManagedFieldAndPreservesIndexGuard(bool nested,int leaf)
    {
        var f=Build(nested,leaf);
        Assert.That(ArrayElementAddressRecovery.Run(f.Method),Is.True);
        Assert.That(f.Address.Operands[1],Is.TypeOf<AddressOf>());
        Assert.That(((AddressOf)f.Address.Operands[1]).Target,Is.TypeOf<FieldReference>());
        Assert.That(f.Compare.IntegerComparisonWidth,Is.EqualTo(64));
        Assert.That(ArrayElementAddressRecovery.Run(f.Method),Is.False);
        DeadCodeEliminator.Run(f.Method);LocalVariables.RemoveUnused(f.Method);
        var harness=new AggregateExecutionHarness(_app);
        var helper=harness.Method(f.Consumer);helper.CilMethodBody=new CilMethodBody();
        helper.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        helper.CilMethodBody.Instructions.Add(CilOpCodes.Ldc_I8,99L);
        helper.CilMethodBody.Instructions.Add(CilOpCodes.Stind_I8);
        helper.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run=harness.Emit(f.Method).GetMethod("Run")!;
        var element=run.GetParameters()[0].ParameterType.GetElementType()!;
        foreach(var index in new ulong[]{0,1,2,3,0x100000000,ulong.MaxValue})
        {
            var array=Array.CreateInstance(element,3);
            for(var i=0;i<3;i++){var at=0;array.SetValue(AggregateExecutionHarness.Make(element,nested?[10L+i,20L+i,30L+i,40L+i]:[10L+i,20L+i,30L+i],ref at),i);}
            Assert.That(run.Invoke(null,[array,index]),Is.EqualTo(index<3?1:-1));
            for(var i=0;i<3;i++)
            {
                long[] expected=nested?[10L+i,20L+i,30L+i,40L+i]:[10L+i,20L+i,30L+i];
                if((ulong)i==index)expected[f.FieldOffset/8]=99;
                Assert.That(AggregateExecutionHarness.Flatten(array.GetValue(i)!),Is.EqualTo(expected));
            }
        }
        Assert.That(()=>run.Invoke(null,[null,0UL]),Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
        var cil=harness.Owner.Methods.Single(m=>m.Name=="Run").CilMethodBody!;
        Assert.That(cil.Instructions.Count(i=>i.OpCode==CilOpCodes.Ldelema),Is.EqualTo(1));
        Assert.That(cil.Instructions.Count(i=>i.OpCode==CilOpCodes.Ldflda),Is.EqualTo(nested?2:1));
    }

    [TestCase("stride")] [TestCase("padding")] [TestCase("narrow_scale")] [TestCase("narrow_guard")]
    [TestCase("referent")] [TestCase("bypass")]
    public void ConflictingEvidenceDoesNotBecomeAFieldReference(string variant)
    {
        var f=Build(false);
        if(variant=="stride")f.Multiply.SetOperand(2,new Immediate(32));
        if(variant=="padding")f.Address.SetOperand(2,new Immediate(41));
        if(variant=="narrow_scale")f.Multiply.IntegerArithmeticWidth=32;
        if(variant=="narrow_guard")f.Compare.IntegerComparisonWidth=32;
        if(variant=="referent")f.Consumer.Parameters[0].ParameterType=new ByRefTypeAnalysisContext(_app.SystemTypes.SystemInt32Type);
        if(variant=="bypass")
        {
            var cfg=f.Method.ControlFlowGraph!;var block=cfg.Blocks.Single(b=>b.Instructions.Contains(f.Address));
            cfg.EntryBlock.Successors.Add(block);block.Predecessors.Add(cfg.EntryBlock);
        }
        Assert.That(ArrayElementAddressRecovery.Run(f.Method),Is.False);
        Assert.That(f.Address.OpCode,Is.EqualTo(OpCode.Add));
    }

    [TestCase(0,true)] [TestCase(64,true)] [TestCase(32,false)]
    public void OnlyWholePointerCopiesCanAliasTheField(int width,bool expected)
    {
        var f=Build(false);
        var block=f.Method.ControlFlowGraph!.Blocks.Single(b=>b.Instructions.Contains(f.Address));
        var pointer=(LocalVariable)f.Address.Destination!;
        var copy=new LocalVariable("copied",new(null,"COPY"),pointer.Type);
        f.Method.Locals.Add(copy);
        var call=block.Instructions.Single(i=>i.IsCall);
        call.SetOperand(1,copy);
        block.Instructions.Insert(block.Instructions.IndexOf(call),new Instruction(-1,OpCode.Move,copy,pointer){IntegerMoveWidth=width});
        Assert.That(ArrayElementAddressRecovery.Run(f.Method),Is.EqualTo(expected));
        Assert.That(f.Address.OpCode,Is.EqualTo(expected?OpCode.Move:OpCode.Add));
    }

    [Test]
    public void SameFullNameFromAnotherAssemblyIsNotTheSameRefType()
    {
        var f=Build(false);
        var t=_app.SystemTypes;
        var other=_app.Assemblies.First(a=>a!=t.SystemInt64Type.DeclaringAssembly);
        var impostor=new InjectedTypeAnalysisContext(other,"System","Int64",t.SystemValueTypeType,TypeAttributes.Public|TypeAttributes.SequentialLayout);
        Assert.That(impostor.FullName,Is.EqualTo(t.SystemInt64Type.FullName));
        f.Consumer.Parameters[0].ParameterType=new ByRefTypeAnalysisContext(impostor);
        Assert.That(ArrayElementAddressRecovery.Run(f.Method),Is.False);
        Assert.That(f.Address.OpCode,Is.EqualTo(OpCode.Add));
    }

    [TestCase("address",32,false)] [TestCase("address",64,true)]
    [TestCase("array",32,false)] [TestCase("array",64,true)]
    [TestCase("index",32,false)] [TestCase("index",64,true)]
    public void NativeSourceCopiesMustPreserveTheCheckedAddress(string part,int width,bool expected)
    {
        var f=Build(false);
        var block=f.Method.ControlFlowGraph!.Blocks.Single(b=>b.Instructions.Contains(f.Address));
        var first=block.Instructions.Single(i=>i.Destination==f.Intermediate);
        var user=part=="address"?f.Address:part=="array"?first:f.Multiply;
        var source=(LocalVariable)user.Operands[1];
        var copy=new LocalVariable("sourceCopy",new(null,"SRC_COPY"),source.Type);
        f.Method.Locals.Add(copy);
        user.SetOperand(1,copy);
        block.Instructions.Insert(block.Instructions.IndexOf(user),new Instruction(-1,OpCode.Move,copy,source){IntegerMoveWidth=width});
        Assert.That(ArrayElementAddressRecovery.Run(f.Method),Is.EqualTo(expected));
        Assert.That(f.Address.OpCode,Is.EqualTo(expected?OpCode.Move:OpCode.Add));
    }

    [TestCase(false)] [TestCase(true)]
    public void ClosedGenericArgumentDeterminesStrideAndFieldOffset(bool wideArgument)
    {
        var f=Build(false);
        var t=_app.SystemTypes;
        var template=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Tests","Box"+Guid.NewGuid().ToString("N"),t.SystemValueTypeType,TypeAttributes.Public|TypeAttributes.SequentialLayout);
        var parameter=new GenericParameterTypeAnalysisContext("T",0,Il2CppTypeEnum.IL2CPP_TYPE_VAR,GenericParameterAttributes.None,template);
        template.GenericParameters.Add(parameter);
        template.InjectFieldContext("Head",parameter,FieldAttributes.Public);
        template.InjectFieldContext("Value",t.SystemInt64Type,FieldAttributes.Public);
        template.InjectFieldContext("Tail",t.SystemInt64Type,FieldAttributes.Public);
        var previous=((SzArrayTypeAnalysisContext)f.Method.ParameterLocals[0].Type!).ElementType;
        var argument=wideArgument?previous:t.SystemInt64Type;
        var element=new GenericInstanceTypeAnalysisContext(template,[argument]);
        var array=new SzArrayTypeAnalysisContext(element);
        f.Method.ParameterLocals[0].Type=array;
        f.Method.Parameters[0].ParameterType=array;
        var offset=wideArgument?24:8;
        f.Multiply.SetOperand(2,new Immediate(offset+16));
        f.Address.SetOperand(2,new Immediate(32+offset));
        Assert.That(ArrayElementAddressRecovery.Run(f.Method),Is.True);
        var field=(FieldReference)((AddressOf)f.Address.Operands[1]).Target;
        Assert.That(field.Field,Is.TypeOf<ConcreteGenericFieldAnalysisContext>());
        Assert.That(field.Field.FieldType,Is.SameAs(t.SystemInt64Type));
        Assert.That(field.Field.DeclaringType,Is.SameAs(element));
        Assert.That(field.Offset,Is.EqualTo(offset));
    }

    [TestCase(32,false)] [TestCase(64,false)] [TestCase(32,true)] [TestCase(64,true)]
    public void FloatingRegisterCopiesDoNotBecomeManagedRefAliases(int width,bool bitTransfer)
    {
        var f=Build(false);
        var block=f.Method.ControlFlowGraph!.Blocks.Single(b=>b.Instructions.Contains(f.Address));
        var pointer=(LocalVariable)f.Address.Destination!;
        var copy=new LocalVariable("fpCopy",new(null,"FP_COPY"),pointer.Type);
        f.Method.Locals.Add(copy);
        var call=block.Instructions.Single(i=>i.IsCall);
        call.SetOperand(1,copy);
        var move=new Instruction(-1,OpCode.Move,copy,pointer);
        if(bitTransfer)move.IntegerToFloatBitMoveWidth=width;else move.FloatingMoveWidth=width;
        block.Instructions.Insert(block.Instructions.IndexOf(call),move);
        Assert.That(ArrayElementAddressRecovery.Run(f.Method),Is.False);
        Assert.That(f.Address.OpCode,Is.EqualTo(OpCode.Add));
    }
}
