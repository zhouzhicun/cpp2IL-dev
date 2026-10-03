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
