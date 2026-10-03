using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis.Unity;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class UnityMemberMapTests
{
    private ApplicationAnalysisContext _app=null!;
    [OneTimeSetUp] public void Load()=>_app=TestGameLoader.LoadSimple2019Game();
    private (MethodAnalysisContext Method,TypeMemoryLayout Layout) Accessor(bool write,bool floating=true)
    {
        var t=_app.SystemTypes;
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"UnityEngine","TestLayout"+Guid.NewGuid().ToString("N"),t.SystemValueTypeType,TypeAttributes.SequentialLayout|TypeAttributes.Public);
        var ft=floating?t.SystemSingleType:t.SystemInt32Type;
        owner.InjectFieldContext("m_First",ft,FieldAttributes.Private);
        owner.InjectFieldContext("m_Second",ft,FieldAttributes.Private);
        var closed=new GenericInstanceTypeAnalysisContext(owner,[]);
        var method=new InjectedMethodAnalysisContext(closed,write?"set_Second":"get_Second",write?t.SystemVoidType:ft,MethodAttributes.Public,
            write?[ft]:[]);
        return (method,TypeMemoryLayoutIndex.GetOrCreate(_app).GetLayout(closed,8));
    }
    private static Arm64Instruction[] Decode(params uint[] words)=>Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),0x1000).ToArray();

    [TestCase("pair", true)] [TestCase("large", false)] [TestCase("hfa", false)] [TestCase("narrow", false)] [TestCase("wrong-register", false)]
    public void EightByteAggregateGetterRequiresCompleteGpReturn(string shape, bool expected)
    {
        var t = _app.SystemTypes;
        var aggregate = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Pair" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        var scalar = shape == "hfa" ? t.SystemSingleType : t.SystemInt32Type;
        aggregate.InjectFieldContext("First", scalar, FieldAttributes.Public);
        aggregate.InjectFieldContext("Second", scalar, FieldAttributes.Public);
        if (shape == "large") aggregate.InjectFieldContext("Third", scalar, FieldAttributes.Public);
        var value = new GenericInstanceTypeAnalysisContext(aggregate, []);
        var holder = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Holder" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        holder.InjectFieldContext("Value", value, FieldAttributes.Private);
        var closed = new GenericInstanceTypeAnalysisContext(holder, []);
        var method = new InjectedMethodAnalysisContext(closed, "get_Value", value, MethodAttributes.Public, []);
        var layout = TypeMemoryLayoutIndex.GetOrCreate(_app).GetLayout(closed, 8);
        var word = shape == "narrow" ? 0xB9400000U : shape == "wrong-register" ? 0xF9400001U : 0xF9400000U;
        Assert.That(Arm64AccessorProof.Describe(method, false, layout, Decode(word, 0xD65F03C0)) != null, Is.EqualTo(expected));
    }

    [TestCase(false,true,0xBD400400U)] [TestCase(true,true,0xBD000400U)]
    [TestCase(false,false,0xB9400400U)] [TestCase(true,false,0xB9000401U)]
    public void ScalarAccessorUsesExactFieldIdentityWidthAndDirection(bool write,bool fp,uint word)
    {
        var (method,layout)=Accessor(write,fp);
        var proof=Arm64AccessorProof.Describe(method,write,layout,Decode(word,0xD65F03C0));
        Assert.That(proof,Is.Not.Null);
        Assert.That(proof!.Field.Name,Is.EqualTo("m_Second"));
        Assert.That(proof.Field,Is.SameAs(layout.InstanceFields[1].Field));
        Assert.That(proof.Offset,Is.EqualTo(4));Assert.That(proof.Width,Is.EqualTo(4));
        Assert.That(proof.IsWrite,Is.EqualTo(write));Assert.That(proof.EvidenceAddresses,Is.EqualTo(new ulong[]{0x1000,0x1004}));
    }

    [TestCase(0xBD400401U)] // result S1, not S0
    [TestCase(0xBD400420U)] // receiver X1
    [TestCase(0xFD400400U)] // double load, 8-byte field/width conflict
    [TestCase(0xBD400800U)] // beyond second field
    [TestCase(0xBD000400U)] // setter instruction in getter
    public void WrongRegisterWidthOffsetOrDirectionCannotProveGetter(uint word)
    {
        var f=Accessor(false);
        Assert.That(Arm64AccessorProof.Describe(f.Method,false,f.Layout,Decode(word,0xD65F03C0)),Is.Null);
    }

    [TestCase("extra")] [TestCase("virtual")] [TestCase("overlap")] [TestCase("return_register")]
    public void PartialOrAmbiguousAccessorBodiesStayUnproven(string variant)
    {
        var f=Accessor(false);var body=Decode(0xBD400400,0xD65F03C0);
        if(variant=="extra")body=Decode(0xBD400400,0x1E202800,0xD65F03C0); // fadd s0,s0,s0
        if(variant=="virtual")f.Method.Attributes|=MethodAttributes.Virtual;
        if(variant=="return_register")body=Decode(0xBD400400,0xD65F0000); // ret x0
        var layout=f.Layout;
        if(variant=="overlap")layout=new TypeMemoryLayout(layout.Type,8,[..layout.InstanceFields,layout.InstanceFields[1]],[],8,4,false,null,null,[],[]);
        Assert.That(Arm64AccessorProof.Describe(f.Method,false,layout,body),Is.Null);
    }

    [Test]
    public void UnityPrivateFieldsAndPropertyIdentitiesComeFromMetadata()
    {
        var rect=_app.AllTypes.Single(t=>t.FullName=="UnityEngine.Rect");
        var map=UnityMemberMap.GetOrCreate(_app);
        var field=map.Fields(rect).Single(f=>f.Layout.Field.Name=="m_XMin");
        Assert.That(field.Layout.Field,Is.SameAs(rect.Fields.Single(f=>f.Name=="m_XMin")));
        Assert.That(field.Layout.Offset,Is.EqualTo(0));
        Assert.That(field.Layout.Size,Is.EqualTo(4));
        var property=rect.Properties.Single(p=>p.Name=="x");
        Assert.That(map.Accessor(property.Getter!)!.Property,Is.SameAs(property));
        Assert.That(map.Accessor(property.Setter!)!.IsWrite,Is.True);
        var unrelated=new InjectedMethodAnalysisContext(rect,"get_x",_app.SystemTypes.SystemSingleType,MethodAttributes.Public,[]);
        Assert.That(map.Accessor(unrelated),Is.Null); // a matching name is not metadata identity
    }

    [Test]
    public void NativeHandleIsMappedAsManagedStorageWithoutInventingNativeFields()
    {
        var obj=_app.AllTypes.Single(t=>t.FullName=="UnityEngine.Object");
        var fields=UnityMemberMap.GetOrCreate(_app).Fields(obj);
        Assert.That(fields.Single(f=>f.Layout.Field.Name=="m_CachedPtr").StorageKind,Is.EqualTo("managed_native_handle"));
        Assert.That(fields.Count,Is.EqualTo(obj.Fields.Count(f=>(f.Attributes&FieldAttributes.Literal)==0)));
    }
}
