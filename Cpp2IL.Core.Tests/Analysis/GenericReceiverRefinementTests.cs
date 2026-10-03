using System.Reflection;
using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class GenericReceiverRefinementTests
{
    private ApplicationAnalysisContext _app=null!;
    [OneTimeSetUp] public void Load()=>_app=TestGameLoader.LoadSimple2019Game();
    [TestCase(true, true)] [TestCase(false, false)]
    public void OpenGenericReceiverOverridesNativeConcreteInstantiation(bool ownParameter, bool expected)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "OpenOwner",
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var foreign = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "ForeignOwner",
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var parameterOwner = ownParameter ? owner : foreign;
        var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR,
            GenericParameterAttributes.None, parameterOwner);
        parameterOwner.GenericParameters.Add(parameter);
        if (!ownParameter)
            owner.GenericParameters.Add(new GenericParameterTypeAnalysisContext("U", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR,
                GenericParameterAttributes.None, owner));

        var listDefinition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "List`1",
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        listDefinition.GenericParameters.Add(new GenericParameterTypeAnalysisContext("E", 0,
            Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, listDefinition));
        var getRange = listDefinition.InjectMethodContext("GetRange",
            new GenericInstanceTypeAnalysisContext(listDefinition, [listDefinition.GenericParameters[0]]), MethodAttributes.Public);
        var native = new ConcreteGenericMethodAnalysisContext(getRange, [_app.SystemTypes.SystemInt32Type], []);
        var receiverType = new GenericInstanceTypeAnalysisContext(listDefinition, [parameter]);
        var receiver = new LocalVariable("receiver", new Register(null, "X0"), receiverType);
        var result = new LocalVariable("result", new Register(null, "X1"), native.ReturnType);
        var call = new Instruction(0, OpCode.Call, native, result, receiver,
            new Immediate(0), new Immediate(1));
        var caller = owner.InjectMethodContext("Read", _app.SystemTypes.SystemVoidType, MethodAttributes.Public);
        caller.ControlFlowGraph = new ISILControlFlowGraph([call, new(1, OpCode.Return)]);

        Assert.That(GenericTypePreservation.RefineCalls(caller), Is.EqualTo(expected));
        var resolved = (ConcreteGenericMethodAnalysisContext)call.Operands[0];
        Assert.That(resolved.TypeGenericParameters[0], Is.SameAs(expected ? parameter : _app.SystemTypes.SystemInt32Type));
        Assert.That(result.Type?.FullName, Is.EqualTo(expected ? receiverType.FullName : native.ReturnType.FullName));
        Assert.That(GenericTypePreservation.RefineCalls(caller), Is.False);
    }
    [TestCase(8, true, false, true)] [TestCase(4, true, false, false)]
    [TestCase(8, false, false, false)] [TestCase(8, true, true, false)]
    [TestCase(8, true, false, false, "target")] [TestCase(8, true, false, false, "info")]
    public void UnconstrainedGenericObjectDispatchRequiresTheNativeHeaderAndPairedSlot(int width, bool methodInfo, bool valueConstraint, bool expected, string? overwritten = null)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Dispatch", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR,
            valueConstraint ? GenericParameterAttributes.NotNullableValueTypeConstraint : GenericParameterAttributes.None, owner);
        var value = new LocalVariable("value", new Register(null, "X0"), parameter);
        var klass = new LocalVariable("klass", new Register(null, "X8"), null);
        var result = new LocalVariable("result", new Register(null, "X0_result"), null);
        var declaration = _app.SystemTypes.SystemObjectType.Methods.Single(m => m.Name == "ToString");
        var slotOffset = 0x138 + declaration.Definition!.slot * 16;
        var call = new Instruction(1, OpCode.IndirectCall, new MemoryOperand(klass, addend: slotOffset), result, value,
            methodInfo ? new MemoryOperand(klass, addend: slotOffset + 8) : new Immediate(0));
        var method = owner.InjectMethodContext("Run", _app.SystemTypes.SystemStringType, MethodAttributes.Static);
        var instructions = new System.Collections.Generic.List<Instruction> { new(0, OpCode.Move, klass, new MemoryOperand(value)) { MemoryAccessSize = width } };
        if (overwritten != null)
        {
            var pointer = new LocalVariable("pointer", new Register(null, "X9"), null);
            instructions.Add(new(1, OpCode.Move, pointer, new MemoryOperand(klass, addend: slotOffset + (overwritten == "info" ? 8 : 0))));
            instructions.Add(new(2, OpCode.Move, pointer, new Immediate(0x98760)));
            call.SetOperand(overwritten == "target" ? 0 : 3, pointer);
        }
        instructions.Add(call); instructions.Add(new(3, OpCode.Return, result));
        method.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        MetadataResolver.ResolveVirtualCalls(method);
        Assert.That(call.OpCode, Is.EqualTo(expected ? OpCode.Call : OpCode.IndirectCall));
        if (expected) Assert.That(((MethodAnalysisContext)call.Operands[0]).Name, Is.EqualTo("ToString"));
        Assert.That(value.Type, Is.SameAs(parameter));
        Assert.That(klass.Type, Is.Null, "native dispatch proof must not reclassify all values of T");
    }
    [TestCase("class", true)] [TestCase("reference", true)] [TestCase("interface", false)]
    [TestCase("unconstrained", false)] [TestCase("struct", false)] [TestCase("object", false)]
    public void GenericClassPointerUsesReferenceConstraintsWithoutErasingTheParameter(string constraint, bool expected)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "GenericOwner", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR,
            constraint == "reference" ? GenericParameterAttributes.ReferenceTypeConstraint :
            constraint == "struct" ? GenericParameterAttributes.NotNullableValueTypeConstraint : GenericParameterAttributes.None, owner);
        if (constraint is "class" or "interface")
            parameter.ConstraintTypes.Add(new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Bound", _app.SystemTypes.SystemObjectType,
                TypeAttributes.Public | (constraint == "interface" ? TypeAttributes.Interface | TypeAttributes.Abstract : 0)));
        if (constraint == "object") parameter.ConstraintTypes.Add(_app.SystemTypes.SystemObjectType);
        var source = new LocalVariable("value", new Register(null, "X0"), parameter);
        var klass = new LocalVariable("klass", new Register(null, "X8"), null);
        var read = new Instruction(0x1C14404, OpCode.Move, klass, new MemoryOperand(source));
        Assert.That(LocalVariables.PropagateMove(read, 8), Is.EqualTo(expected));
        Assert.That(source.Type, Is.SameAs(parameter));
        if (expected) Assert.That(((RuntimeClassTypeAnalysisContext)klass.Type!).RepresentedType, Is.SameAs(parameter));
        else Assert.That(klass.Type, Is.Null);
    }
    [Test]
    public void ClassPointerFollowsAProducerThatReplacesAnEarlierInterfaceGuess()
    {
        var contract=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","Guess",_app.SystemTypes.SystemObjectType,TypeAttributes.Public|TypeAttributes.Interface|TypeAttributes.Abstract);
        var actual=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","Actual",_app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var source=new LocalVariable("source",new Register(null,"X0"),actual);
        var result=new LocalVariable("klass",new Register(null,"X8"),new RuntimeClassTypeAnalysisContext(contract,_app.Assemblies.First()));
        var read=new Instruction(0,OpCode.Move,result,new MemoryOperand(source));
        Assert.That(LocalVariables.PropagateMove(read,8),Is.True);
        Assert.That(((RuntimeClassTypeAnalysisContext)result.Type!).RepresentedType,Is.SameAs(actual));
        Assert.That(LocalVariables.PropagateMove(read,8),Is.False);
    }
    [TestCase("value")] [TestCase("byref")] [TestCase("pointer")]
    public void StructReceiverAddressRetainsItsGenericArguments(string shape)
    {
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","Container",_app.SystemTypes.SystemValueTypeType,TypeAttributes.Public);
        var parameter=new GenericParameterTypeAnalysisContext("U",0,Il2CppTypeEnum.IL2CPP_TYPE_VAR,GenericParameterAttributes.None,owner);owner.GenericParameters.Add(parameter);
        var baseMethod=owner.InjectMethodContext("Read",parameter,MethodAttributes.Public);
        var shared=new ConcreteGenericMethodAnalysisContext(baseMethod,[_app.SystemTypes.SystemObjectType],[]);
        var precise=new GenericInstanceTypeAnalysisContext(owner,[_app.SystemTypes.SystemStringType]);
        TypeAnalysisContext type=shape=="byref"?new ByRefTypeAnalysisContext(precise):shape=="pointer"?new PointerTypeAnalysisContext(precise):precise;
        var receiver=new LocalVariable("receiver",new Register(null,"X0"),type);
        var result=new LocalVariable("result",new Register(null,"X1"),_app.SystemTypes.SystemObjectType);
        var call=new Instruction(0,OpCode.Call,shared,result,receiver);
        var method=owner.InjectMethodContext("Flow",_app.SystemTypes.SystemVoidType,MethodAttributes.Static);
        method.ControlFlowGraph=new ISILControlFlowGraph([call,new(1,OpCode.Return)]);
        Assert.That(GenericTypePreservation.RefineCalls(method),Is.True);
        Assert.That(((MethodAnalysisContext)call.Operands[0]).ReturnType,Is.SameAs(_app.SystemTypes.SystemStringType));
        Assert.That(result.Type,Is.SameAs(_app.SystemTypes.SystemStringType));
        Assert.That(GenericTypePreservation.RefineCalls(method),Is.False);
    }
    [TestCase("System.String",0,true)] [TestCase("System.Object",0,false)] [TestCase("System.Int32",0,false)]
    [TestCase("System.String",8,false)]
    public void ClassPointerFollowsAnErasedReferenceRefinement(string sourceName,int offset,bool expected)
    {
        var sourceType=_app.AllTypes.First(t=>t.FullName==sourceName);
        var source=new LocalVariable("source",new Register(null,"X0"),sourceType);
        var result=new LocalVariable("klass",new Register(null,"X8"),new RuntimeClassTypeAnalysisContext(_app.SystemTypes.SystemObjectType,_app.Assemblies.First()));
        var read=new Instruction(0,OpCode.Move,result,new MemoryOperand(source,null,offset));
        Assert.That(LocalVariables.PropagateMove(read,8),Is.EqualTo(expected));
        if(expected)Assert.That(((RuntimeClassTypeAnalysisContext)result.Type!).RepresentedType,Is.SameAs(sourceType));
        Assert.That(LocalVariables.PropagateMove(read,8),Is.False);
    }
}
