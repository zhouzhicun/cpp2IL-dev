using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class RuntimeFieldMetadataTests
{
    private static uint[] WriteWords() => [0xf81e0ffe,0xa9014ff4,0xaa0203f3,0x2a0303f4,0x97fea2cd,
        0xaa1303e1,0xaa1403e2,0xa9414ff4,0xf84207fe,0x1462d8a5];

    [TestCase("exact",true)] [TestCase("truncated",false)] [TestCase("unknown-address-helper",false)]
    [TestCase("wrong-tail",false)] [TestCase("size64",false)] [TestCase("restore",false)]
    [TestCase("data",false)] [TestCase("stack",false)] [TestCase("extra",false)]
    public void WriteWrapperMustProveCompleteAbiAndDependencies(string variant,bool expected)
    {
        var words=WriteWords();
        if(variant=="size64")words[3]=0xaa0303f4;
        if(variant=="restore")words[7]=0xa9414bf4;
        if(variant=="data")words[5]=0xaa1403e1;
        if(variant=="stack")words[8]=0xf84107fe;
        var body=Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),0x14E05F8,new(true,true,false)).ToList();
        if(variant=="truncated")body.RemoveAt(9);
        if(variant=="extra")body.Add(body[0]);
        var field=Arm64FieldDataProof.Describe(0x1000,Layout(),_=>Disassembler.Disassemble(Words().SelectMany(BitConverter.GetBytes).ToArray(),0x1000,new(true,true,false)).ToList());
        var summary=Arm64FieldWriteProof.Describe(0x14E05F8,_=>body,
            at=>at==0x148913C && variant!="unknown-address-helper" ? field : null,
            at=>at==0x2D968B0 && variant!="wrong-tail" ? "memcpy" : null);
        Assert.That(summary!=null,Is.EqualTo(expected));
        if(expected)
        {
            Assert.That(summary!.Kind,Is.EqualTo(NativeHelperKind.InstanceFieldWrite));
            Assert.That(summary.Prototype.Result,Is.EqualTo(NativeAbiType.Pointer));
            Assert.That(summary.Dependencies,Is.EqualTo(new ulong[]{0x148913C,0x2D968B0}));
        }
    }

    [TestCase("exact",true)] [TestCase("wrong-size",false)] [TestCase("nullable",false)]
    [TestCase("unknown-helper",false)]
    public void WriteBindingRequiresWholeFieldSizeAndPreservesTheCopyResult(string variant,bool expected)
    {
        var app=TestGameLoader.LoadSimple2019Game();RuntimeLayoutContract.Attach(app,Layout().Offsets);
        var owner=new InjectedTypeAnalysisContext(app.Assemblies.First(),"Independent","WrittenField",app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var field=owner.InjectFieldContext("value",app.SystemTypes.SystemInt32Type,FieldAttributes.Public);
        var method=owner.InjectMethodContext("Set",app.SystemTypes.SystemVoidType,MethodAttributes.Public);
        var self=new LocalVariable("this",new Register(null,"X0"),owner){IsThis=variant!="nullable"};
        var result=new LocalVariable("returned",new Register(null,"X9"));
        var input=new LocalVariable("input",new Register(null,"X2"),field.FieldType);
        var call=new Instruction(0,OpCode.Call,new Immediate(0x1234),result,self,
            new RuntimeFieldInfoAnalysisContext(field,owner.DeclaringAssembly),new AddressOf(input),
            new RuntimeTypeSize(variant=="wrong-size" ? app.SystemTypes.SystemInt64Type : field.FieldType))
            { NativeHelperSummary=variant=="unknown-helper" ? null : new(new("field_write",NativeAbiType.Pointer),[],NativeHelperKind.InstanceFieldWrite),Address=0x5000 };
        method.ParameterLocals=[self];method.Locals=[self,input,result];method.ControlFlowGraph=new([call,new(1,OpCode.Return,result)]);
        Assert.That(RuntimeFieldMetadataRecovery.Run(method),Is.EqualTo(expected));
        if(!expected)return;
        Assert.That(call.NativePrototype?.Name,Is.EqualTo("memcpy"));
        Assert.That(call.Operands[1],Is.SameAs(result));
        Assert.That(RuntimeSizedCopyRecovery.Run(method),Is.True);
        Assert.That(call.Operands[0],Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)call.Operands[0]).Field,Is.SameAs(field));
        Assert.That(call.Address,Is.EqualTo(0x5000));
        Assert.That(method.ControlFlowGraph.Instructions.Any(i=>i.OpCode==OpCode.Move && i.Operands[0]==result && i.Operands[1] is AddressOf),Is.True);
    }

    private static uint[] Words() => [0xf9400828,0xb9801829,0xb9402908,0x8b090009,0xd100412a,0x7100011f,0x9a8aa120,0xd65f03c0];
    private static RuntimeLayoutContract Layout() => new(new Dictionary<string,int>
    {
        ["FieldInfo.parent"]=16,["FieldInfo.offset"]=24,["FieldInfo.size"]=32,
        ["Il2CppClass.byval_arg"]=32,["Il2CppClass.fields"]=128,["Il2CppObject.size"]=16,["Il2CppType.size"]=16
    }, "         0 | struct Il2CppType\n    11:7-7 |   unsigned int valuetype\n           | [sizeof=16, dsize=16, align=8,\n           |  nvsize=16, nvalign=8]\n");

    [Test]
    public void NativeProofPreservesSignedFieldOffsetAndUnboxedAdjustment()
    {
        var body = Disassembler.Disassemble(Words().SelectMany(BitConverter.GetBytes).ToArray(),0x1000,new(true,true,false)).ToList();
        var summary = Arm64FieldDataProof.Describe(0x1000,Layout(),_ => body);
        Assert.That(summary?.Kind, Is.EqualTo(NativeHelperKind.InstanceFieldAddress));
        Assert.That(summary!.EvidenceAddresses, Is.EqualTo(Enumerable.Range(0,8).Select(n=>0x1000UL+(ulong)n*4)));
        Assert.That(Arm64FieldDataProof.Describe(0x1000,null,_=>body), Is.Null);
        Assert.That(Arm64FieldDataProof.Describe(0x1000,Layout(),_=>body.Take(7).ToArray()), Is.Null);
    }

    [TestCase(0,0xb9400828U)] // truncated parent pointer
    [TestCase(1,0xb9401829U)] // unsigned offset, not signed
    [TestCase(2,0xf9402908U)] // wrong flag access width
    [TestCase(3,0x8b090409U)] // scaled index changes address
    [TestCase(4,0xd100212aU)] // wrong object header size
    [TestCase(5,0xf100011fU)] // compares 64-bit rather than signed flag word
    [TestCase(6,0x9a8ab120U)] // inverted value-type selection
    [TestCase(7,0xd65f0000U)] // return through data pointer
    public void NativeNearMissesRemainUnknown(int index,uint word)
    {
        var words=Words();words[index]=word;
        var body=Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),0x1000,new(true,true,false)).ToList();
        Assert.That(Arm64FieldDataProof.Describe(0x1000,Layout(),_=>body), Is.Null);
    }

    [TestCase(false)] [TestCase(true)]
    public void TableIndicesPreserveDeclarationOrderAndGenericArguments(bool generic)
    {
        var app=TestGameLoader.LoadSimple2019Game();
        var definition=app.AllTypes.First(t=>t.Definition?.FieldCount>=2 && (t.GenericParameters.Count>0)==generic
            && (!generic || t.Fields.Any(f=>f.FieldType is GenericParameterTypeAnalysisContext)));
        var owner=generic ? definition.MakeGenericInstanceType(definition.GenericParameters.Select(_=>app.SystemTypes.SystemInt32Type)) : definition;
        for(var n=0;n<definition.Definition!.FieldCount;n++)
        {
            var field=RuntimeFieldMetadataRecovery.FieldAt(owner,n)!;
            Assert.That(field.Name,Is.EqualTo(definition.Fields[n].Name));
            Assert.That(field.DeclaringType,Is.SameAs(owner));
            if(generic && definition.Fields[n].FieldType is GenericParameterTypeAnalysisContext)
                Assert.That(field.FieldType,Is.SameAs(app.SystemTypes.SystemInt32Type));
        }
        Assert.That(RuntimeFieldMetadataRecovery.FieldAt(owner,-1),Is.Null);
        Assert.That(RuntimeFieldMetadataRecovery.FieldAt(owner,definition.Definition.FieldCount),Is.Null);
    }

    [TestCase("exact",true)] [TestCase("narrow",false)] [TestCase("ordered",false)]
    [TestCase("instance",false)] [TestCase("wrong-offset",false)] [TestCase("reordered",false)]
    public void TableLoadNeedsAnExactMetadataPointerAndPhysicalWidth(string variant,bool expected)
    {
        var app=TestGameLoader.LoadSimple2019Game();
        RuntimeLayoutContract.Attach(app,Layout().Offsets);
        var owner=app.AllTypes.First(t=>t.Definition?.FieldCount>=2 && t.GenericParameters.Count==0);
        var method=new InjectedMethodAnalysisContext(owner,"Probe",app.SystemTypes.SystemVoidType,MethodAttributes.Static,[]);
        var klass=new LocalVariable("class",new Register(null,"X0"),variant=="instance" ? owner : new RuntimeClassTypeAnalysisContext(owner,owner.DeclaringAssembly));
        var result=new LocalVariable("field",new Register(null,"X1"));
        var load=new Instruction(0,OpCode.Move,result,new MemoryOperand(klass,addend:variant=="wrong-offset" ? 136 : 128))
            { MemoryAccessSize=variant=="narrow" ? 4 : 8,NativeMemoryAccess=new(variant=="narrow" ? 4 : 8,variant=="narrow" ? 32 : 64,false,false,variant=="ordered") };
        method.Locals=[klass,result];method.ParameterLocals=[];method.ControlFlowGraph=new([load,new(1,OpCode.Return)]);
        if(variant=="reordered") (owner.Fields[0],owner.Fields[1])=(owner.Fields[1],owner.Fields[0]);
        Assert.That(RuntimeFieldMetadataRecovery.Run(method),Is.EqualTo(expected));
        if(expected)
        {
            Assert.That(((RuntimeFieldInfoAnalysisContext)load.Operands[1]).RepresentedField,Is.SameAs(owner.Fields[0]));
            Assert.That(RuntimeFieldMetadataRecovery.Run(method),Is.False);
        }
    }

    [TestCase("exact",true)] [TestCase("unknown-helper",false)] [TestCase("nullable",false)]
    [TestCase("static",false)] [TestCase("other-owner",false)] [TestCase("narrow-handle",false)]
    public void NativeFieldAddressRequiresKnownMemberAndNonNullReceiver(string variant,bool expected)
    {
        var app=TestGameLoader.LoadSimple2019Game();RuntimeLayoutContract.Attach(app,Layout().Offsets);
        var owner=new InjectedTypeAnalysisContext(app.Assemblies.First(),"Independent","FieldOwner",app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var field=owner.InjectFieldContext("value",app.SystemTypes.SystemInt32Type,FieldAttributes.Public|(variant=="static" ? FieldAttributes.Static : 0));
        var method=owner.InjectMethodContext("Get",app.SystemTypes.SystemVoidType,MethodAttributes.Public);
        var self=new LocalVariable("this",new Register(null,"X0"),variant=="other-owner" ? app.SystemTypes.SystemObjectType : owner){IsThis=variant!="nullable"};
        var handle=new RuntimeFieldInfoAnalysisContext(field,owner.DeclaringAssembly);
        var local=new LocalVariable("field",new Register(null,"X1"),handle);
        var pointer=new LocalVariable("ptr",new Register(null,"X2"));
        var load=new Instruction(0,OpCode.Move,local,handle)
            { MemoryAccessSize=variant=="narrow-handle" ? 4 : 8,NativeMemoryAccess=new(variant=="narrow-handle" ? 4 : 8,variant=="narrow-handle" ? 32 : 64,false,false,false) };
        var summary=Arm64FieldDataProof.Describe(0x1000,Layout(),_=>Disassembler.Disassemble(Words().SelectMany(BitConverter.GetBytes).ToArray(),0x1000,new(true,true,false)).ToList())!;
        var call=new Instruction(1,OpCode.Call,new Immediate(0x1000),pointer,self,local){NativeHelperSummary=variant=="unknown-helper" ? null : summary,Address=0x5000};
        method.ParameterLocals=[self];method.Locals=[self,local,pointer];method.ControlFlowGraph=new([load,call,new(2,OpCode.Return)]);
        Assert.That(RuntimeFieldMetadataRecovery.Run(method),Is.EqualTo(expected));
        if(expected)
        {
            Assert.That(call.Operands[1],Is.TypeOf<AddressOf>());
            var recovered=(FieldReference)((AddressOf)call.Operands[1]).Target;
            Assert.That(recovered.Field,Is.SameAs(field));Assert.That(recovered.Local,Is.SameAs(self));
            Assert.That(recovered.Offset,Is.EqualTo(-1),"Field identity must not invent a native generic offset.");
            Assert.That(call.Address,Is.EqualTo(0x5000));
            Assert.That(RuntimeFieldMetadataRecovery.Run(method),Is.False);
        }
    }
}
