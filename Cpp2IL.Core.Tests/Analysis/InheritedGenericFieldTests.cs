using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class InheritedGenericFieldTests
{
    private ApplicationAnalysisContext _app=null!;
    [OneTimeSetUp] public void Load()=>_app=TestGameLoader.LoadSimple2019Game();
    private InjectedTypeAnalysisContext Type(string name,TypeAnalysisContext parent)
        =>new(_app.Assemblies.First(),"Independent",name+Guid.NewGuid().ToString("N"),parent,TypeAttributes.Public);
    private GenericParameterTypeAnalysisContext Parameter(InjectedTypeAnalysisContext owner)
    {
        var p=new GenericParameterTypeAnalysisContext("T",0,Il2CppTypeEnum.IL2CPP_TYPE_VAR,GenericParameterAttributes.None,owner);
        owner.GenericParameters.Add(p);return p;
    }

    [TestCase(false),TestCase(true)]
    public void DerivedReceiverResolvesInheritedFieldWithTheDeclaringBaseArguments(bool intermediate)
    {
        var generic=Type("Base",_app.SystemTypes.SystemObjectType);var p=Parameter(generic);
        generic.InjectFieldContext("Tag",_app.SystemTypes.SystemInt32Type,FieldAttributes.Public);
        var payload=generic.InjectFieldContext("Payload",p,FieldAttributes.Public);
        TypeAnalysisContext parent=new GenericInstanceTypeAnalysisContext(generic,[_app.SystemTypes.SystemStringType]);
        if(intermediate)
        {
            var middle=Type("Middle",_app.SystemTypes.SystemObjectType);var q=Parameter(middle);
            middle.BaseType=new GenericInstanceTypeAnalysisContext(generic,[q]);
            parent=new GenericInstanceTypeAnalysisContext(middle,[_app.SystemTypes.SystemStringType]);
        }
        var derived=Type("Derived",parent);
        var query=MetadataQueryIndex.GetOrCreate(_app);
        var resolved=query.FindFieldAtOffset(derived,24,false);
        Assert.That(resolved,Is.TypeOf<ConcreteGenericFieldAnalysisContext>());
        var concrete=(ConcreteGenericFieldAnalysisContext)resolved!;
        Assert.That(concrete.BaseFieldContext,Is.SameAs(payload));
        Assert.That(concrete.FieldType,Is.SameAs(_app.SystemTypes.SystemStringType));
        Assert.That(((GenericInstanceTypeAnalysisContext)concrete.DeclaringType).GenericType,Is.SameAs(generic));
        Assert.That(query.FindFieldAtOffset(derived,24,false),Is.SameAs(resolved));
        Assert.That(query.FindFieldAtOffset(derived,25,false),Is.Null);
        Assert.That(query.FindFieldAtOffset(derived,24,true),Is.Null);

        var method=derived.InjectMethodContext("Read",_app.SystemTypes.SystemStringType,MethodAttributes.Public|MethodAttributes.Static,derived);
        var receiver=new LocalVariable("receiver",new Register(null,"X0"),derived){ParameterIndex=0};
        var value=new LocalVariable("value",new Register(null,"X1"));
        var read=new Instruction(0,OpCode.Move,value,new MemoryOperand(receiver,addend:24)){MemoryAccessSize=8};
        method.ControlFlowGraph=new([read,new(1,OpCode.Return,value)]);method.Locals=[receiver,value];method.ParameterLocals=[receiver];method.AnalysisWarnings=[];
        Assert.That(MetadataResolver.ResolveFieldOffsets(method),Is.True);
        Assert.That(read.Operands[1],Is.TypeOf<FieldReference>());
        TypeInference.Run(method);
        Assert.That(value.Type,Is.SameAs(_app.SystemTypes.SystemStringType));
    }

    [Test]
    public void GenericLayerDoesNotHideFieldsOfAnEarlierNonGenericBase()
    {
        var ancestor=_app.SystemTypes.SystemExceptionType;
        var field=ancestor.Fields.First(f=>!f.IsStatic && f.BackingData?.FieldOffset>=16);
        var layer=Type("Layer",ancestor);Parameter(layer);
        var instance=new GenericInstanceTypeAnalysisContext(layer,[_app.SystemTypes.SystemStringType]);
        // The native-metadata constructor currently leaves the generic instance's BaseType unset.
        // Reproduce that wrapper state without changing the definition's actual inheritance.
        typeof(GenericInstanceTypeAnalysisContext).GetField("<DefaultBaseType>k__BackingField",BindingFlags.Instance|BindingFlags.NonPublic)!.SetValue(instance,null);
        Assert.That(instance.BaseType,Is.Null);
        var derived=Type("Leaf",instance);
        Assert.That(MetadataQueryIndex.GetOrCreate(_app).FindFieldAtOffset(derived,field.BackingData!.FieldOffset,false),Is.SameAs(field));
    }
}
