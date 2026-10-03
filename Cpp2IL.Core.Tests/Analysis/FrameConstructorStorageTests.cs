using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameConstructorStorageTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static Register Slot(long offset) => new(null, offset < 0 ? $"stack_-{-offset:X}" : $"stack_{offset:X}");
    private MethodAnalysisContext Constructor(int size, bool referenceType = false, bool isStatic = false, string name = ".ctor")
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Record" + size,
            referenceType ? _app.SystemTypes.SystemObjectType : _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        if (size < 4) owner.InjectFieldContext("Part0", size == 1 ? _app.SystemTypes.SystemByteType : _app.SystemTypes.SystemInt16Type, FieldAttributes.Public);
        for (var i = 0; i < size / 4; i++) owner.InjectFieldContext("Part" + i, _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        return new InjectedMethodAnalysisContext(new GenericInstanceTypeAnalysisContext(owner, []), name, _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | (isStatic ? MethodAttributes.Static : 0), []);
    }
    private MethodAnalysisContext Method(List<Instruction> instructions)
    {
        var method = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Flow", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, []);
        method.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        return method;
    }
    private static Instruction Lane(int id, IOperand destination, IOperand source, int width = 8) => new(id, OpCode.Move, destination, source)
        { MemoryAccessSize = width }; // split Q lanes are not scalar load-extension descriptors

    [TestCase(1)] [TestCase(2)] [TestCase(4)] [TestCase(8)] [TestCase(12)] [TestCase(16)] [TestCase(24)] [TestCase(32)] [TestCase(40)]
    public void KnownValueConstructorDefinesAnIndependentRegionAcrossANormalReturnGuard(int size)
    {
        var call = new Instruction(1, OpCode.CallVoid, Constructor(size), new Register(null, "X0"));
        var exit = new Instruction(50, OpCode.Return);
        List<Instruction> body = [new(0, OpCode.Move, new Register(null, "X0"), new AddressOf(Slot(-128))), call,
            new(2, OpCode.ConditionalJump, exit, new Register(null, "SKIP"))];
        for (var i = 0; i < size; i += 8) body.Add(Lane(10 + i, new Register(null, "LANE" + i), Slot(-128 + i), System.Math.Min(8, size-i)));
        for (var i = 0; i < size; i += 8) body.Add(Lane(20 + i, Slot(-64 + i), new Register(null, "LANE" + i), System.Math.Min(8, size-i)));
        var copy = body[^1]; body.Add(exit);
        var method = Method(body);
        FramePointerDereference.Run(method);
        Assert.That(FrameConstructorStorage.Run(method), Is.True);
        Assert.That(call.Operands[1], Is.TypeOf<AddressOf>());
        Assert.That(call.AggregateStoreSize, Is.EqualTo(size));
        Assert.That(FrameAggregateCopyRecovery.Run(method), Is.True);
        Assert.That(copy.Operands[0], Is.EqualTo(Slot(-64)));
        Assert.That(copy.Operands[1], Is.EqualTo(Slot(-128)));
        Assert.That(copy.AggregateStoreSize, Is.EqualTo(size));
        SsaForm.Build(method.ControlFlowGraph!, new DominatorInfo(method.ControlFlowGraph!));
        Assert.That(copy.Operands[1], Is.EqualTo(((AddressOf)call.Operands[1]).Target));
    }

    [TestCase("class")] [TestCase("static")] [TestCase("other_name")] [TestCase("oversize")] [TestCase("unknown_address")]
    [TestCase("open_generic")] [TestCase("explicit_generic")] [TestCase("auto_generic")]
    public void ConstructorStorageRequiresResolvedValueTypeAndFrameReceiver(string kind)
    {
        var call = new Instruction(1, OpCode.CallVoid, Constructor(kind == "oversize" ? 4104 : 32, kind == "class", kind == "static", kind == "other_name" ? "Arbitrary" : ".ctor"), new Register(null, "X0"));
        var type=(GenericInstanceTypeAnalysisContext)((MethodAnalysisContext)call.Operands[0]).DeclaringType!;
        if(kind=="open_generic")
        {
            var parameter=new GenericParameterTypeAnalysisContext("T",0,LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_VAR,GenericParameterAttributes.None,type.GenericType);
            type.GenericType.GenericParameters.Add(parameter);
            call.SetOperand(0,new InjectedMethodAnalysisContext(new GenericInstanceTypeAnalysisContext(type.GenericType,[parameter]),".ctor",_app.SystemTypes.SystemVoidType,MethodAttributes.Public,[]));
        }
        if(kind is "explicit_generic" or "auto_generic")type.GenericType.Attributes=(type.GenericType.Attributes&~TypeAttributes.LayoutMask)|(kind=="explicit_generic"?TypeAttributes.ExplicitLayout:TypeAttributes.AutoLayout);
        if(kind=="auto_generic") ((InjectedTypeAnalysisContext)type.GenericType).InjectFieldContext("DifferentExtent",_app.SystemTypes.SystemByteType,FieldAttributes.Public);
        List<Instruction> body = [new(0, OpCode.Move, new Register(null, "X0"), kind == "unknown_address" ? new Register(null, "INPUT") : new AddressOf(Slot(-128))), call, new(2, OpCode.Return)];
        var method = Method(body); FramePointerDereference.Run(method);
        Assert.That(FrameConstructorStorage.Run(method), Is.False);
        Assert.That(call.AggregateStoreSize, Is.Zero);
    }

    [TestCase("auto_equal", 8)] [TestCase("auto_mixed", 0)] [TestCase("nested_alignment", 16)]
    [TestCase("missing_argument", 0)] [TestCase("unresolved_argument", 0)] [TestCase("explicit_nested", 0)]
    public void GenericStorageExtentUsesClosedFieldsAndProvenAlignment(string kind, int expectedSize)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Layout" + kind,
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | (kind.StartsWith("auto_") ? TypeAttributes.AutoLayout : TypeAttributes.SequentialLayout));
        var parameter = new GenericParameterTypeAnalysisContext("T", 0, LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, owner);
        owner.GenericParameters.Add(parameter);
        owner.InjectFieldContext("First", parameter, FieldAttributes.Public);
        owner.InjectFieldContext("Second", kind is "auto_equal" ? _app.SystemTypes.SystemInt32Type : _app.SystemTypes.SystemByteType, FieldAttributes.Public);
        TypeAnalysisContext argument = _app.SystemTypes.SystemInt32Type;
        if (kind is "nested_alignment" or "explicit_nested")
        {
            argument = Constructor(12).DeclaringType!;
            if (kind == "explicit_nested") ((GenericInstanceTypeAnalysisContext)argument).GenericType.Attributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout;
        }
        if (kind == "unresolved_argument") argument = parameter;
        var type = new GenericInstanceTypeAnalysisContext(owner, kind == "missing_argument" ? [] : [argument]);
        var constructor = new InjectedMethodAnalysisContext(type, ".ctor", _app.SystemTypes.SystemVoidType, MethodAttributes.Public, []);
        var call = new Instruction(1, OpCode.CallVoid, constructor, new Register(null, "X0"));
        var method = Method([new(0, OpCode.Move, new Register(null, "X0"), new AddressOf(Slot(-128))), call, new(2, OpCode.Return)]);
        FramePointerDereference.Run(method);
        Assert.That(FrameConstructorStorage.Run(method), Is.EqualTo(expectedSize != 0));
        Assert.That(call.AggregateStoreSize, Is.EqualTo(expectedSize));
    }

    [TestCase(4)] [TestCase(8)] [TestCase(12)] [TestCase(16)]
    public void SmallConstructorInvalidatesEarlierZerosIncludingAllInteriorSlots(int size)
    {
        var call=new Instruction(20,OpCode.CallVoid,Constructor(size),new Register(null,"X0"));
        var zeros=Enumerable.Range(0,size/4+1).Select(i=>Lane(i+1,Slot(-128+i*4),new Immediate(0),4)).ToList();
        var reads=Enumerable.Range(0,size/4+1).Select(i=>Lane(i+30,new Register(null,"VALUE"+i),Slot(-128+i*4),4)).ToList();
        var method=Method([new(0,OpCode.Move,new Register(null,"X0"),new AddressOf(Slot(-128))),..zeros,call,..reads,new(90,OpCode.Return)]);
        FramePointerDereference.Run(method);Assert.That(FrameConstructorStorage.Run(method),Is.True);
        SsaForm.Build(method.ControlFlowGraph!,new DominatorInfo(method.ControlFlowGraph!));
        for(var i=0;i<reads.Count;i++)Assert.That(reads[i].Operands[1],i*4<size?Is.Not.EqualTo(zeros[i].Operands[0]):Is.EqualTo(zeros[i].Operands[0]));
        Assert.That(reads[0].Operands[1],Is.EqualTo(((AddressOf)call.Operands[1]).Target));
    }

    [TestCase("bypass")] [TestCase("write")] [TestCase("call")] [TestCase("alias_write")]
    public void AConstructorOnOnePathDoesNotProveAnUnchangedRegionOnEveryPath(string kind)
    {
        var call = new Instruction(1, OpCode.CallVoid, Constructor(24), new AddressOf(Slot(-128))) { AggregateStoreSize = 24 };
        List<Instruction> copy = [];
        for (var i = 0; i < 24; i += 8) copy.Add(Lane(10 + i, new Register(null, "LANE" + i), Slot(-128 + i)));
        for (var i = 0; i < 24; i += 8) copy.Add(Lane(20 + i, Slot(-64 + i), new Register(null, "LANE" + i)));
        List<Instruction> body = [call];
        if (kind == "bypass") body.Insert(0, new(0, OpCode.ConditionalJump, copy[0], new Register(null, "CHOOSE")));
        if (kind == "write") body.Add(Lane(3, Slot(-120), new Immediate(9)));
        if (kind == "call") body.Add(new(3, OpCode.CallVoid, new Immediate(0x1000)));
        if (kind == "alias_write") body.Add(Lane(3, new MemoryOperand(new Register(null, "UNKNOWN")), new Immediate(7)));
        body.AddRange(copy); body.Add(new(99, OpCode.Return));
        Assert.That(FrameAggregateCopyRecovery.Run(Method(body)), Is.False);
        Assert.That(copy.Skip(3).All(i => i.OpCode == OpCode.Move && i.AggregateStoreSize == 0), Is.True);
    }
}
