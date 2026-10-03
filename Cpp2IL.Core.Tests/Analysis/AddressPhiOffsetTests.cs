using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class AddressPhiOffsetTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private InjectedTypeAnalysisContext Owner(string name) => new(_app.Assemblies.First(), "AddressPhi", name, _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
    private MethodAnalysisContext Flow(List<Instruction> instructions)
    {
        var method = Owner("Flow").InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        method.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        method.AnalysisWarnings = [];
        return method;
    }

    [TestCase("equal", true)] [TestCase("copies", true)] [TestCase("self", true)]
    [TestCase("different_base", false)] [TestCase("different_offset", false)] [TestCase("unknown", false)]
    [TestCase("source_overwritten", false)] [TestCase("copy_overwritten", false)] [TestCase("phi_overwritten", false)]
    [TestCase("base_overwritten", false)] [TestCase("narrow_add", false)] [TestCase("narrow_copy", false)]
    [TestCase("partial_copy", false)] [TestCase("float_bit_copy", false)] [TestCase("array", false)] [TestCase("stack", false)]
    [TestCase("synthetic_copy", true)] [TestCase("unknown_native_copy", false)]
    [TestCase("float_add", false)] [TestCase("typed_float_add", false)]
    public void OnlyIdenticalCompleteAddressPathsCanFoldThroughAPhi(string shape, bool expected)
    {
        var source = L(shape == "stack" ? "stack_0" : "owner", shape == "array" ? new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemObjectType) : _app.SystemTypes.SystemObjectType);
        var left = L("left"); var right = L("right"); var copy = L("copy"); var joined = L("joined"); var result = L("result");
        if (shape == "typed_float_add") source.Type = _app.SystemTypes.SystemDoubleType;
        var add = new Instruction(0, OpCode.Add, left, source, new Immediate(96))
        {
            IntegerArithmeticWidth = shape == "narrow_add" ? 32 : shape is "float_add" or "typed_float_add" ? 0 : 64,
            FloatingArithmeticWidth = shape == "float_add" ? 64 : 0
        };
        var instructions = new List<Instruction> { add };
        if (shape != "unknown") instructions.Add(new(1, OpCode.Add, right, shape == "different_base" ? L("other", source.Type) : source, new Immediate(shape == "different_offset" ? 104 : 96)));
        IOperand first = left;
        if (shape is "copies" or "narrow_copy" or "partial_copy" or "copy_overwritten" or "float_bit_copy" or "synthetic_copy" or "unknown_native_copy")
        {
            instructions.Add(new(2, OpCode.Move, copy, left) { IntegerMoveWidth = shape is "float_bit_copy" or "synthetic_copy" or "unknown_native_copy" ? 0 : shape == "narrow_copy" ? 32 : 64,
                Address = shape == "unknown_native_copy" ? 0x100UL : 0,
                IntegerToFloatBitMoveWidth = shape == "float_bit_copy" ? 32 : 0, MemoryAccessSize = shape == "partial_copy" ? 4 : 0 });
            first = copy;
        }
        if (shape == "source_overwritten") instructions.Add(new(3, OpCode.Move, left, new Immediate(0)));
        if (shape == "copy_overwritten") instructions.Add(new(3, OpCode.Move, copy, new Immediate(0)));
        if (shape == "base_overwritten") { instructions.Add(new(3, OpCode.Move, source, L("base1"))); instructions.Add(new(4, OpCode.Move, source, L("base2"))); }
        instructions.Add(new(5, OpCode.Phi, joined, first, shape == "self" ? joined : right));
        if (shape == "phi_overwritten") instructions.Add(new(6, OpCode.Move, joined, new Immediate(0)));
        var read = new Instruction(7, OpCode.Move, result, new MemoryOperand(joined, addend: 8));
        instructions.Add(read); instructions.Add(new(8, OpCode.Return));
        var flow = Flow(instructions);
        Assert.That(AddressOffsetFolding.Run(flow, _ => false), Is.EqualTo(expected));
        var memory = (MemoryOperand)read.Operands[1];
        Assert.That(memory.Base, Is.SameAs(expected ? source : joined));
        Assert.That(memory.Addend, Is.EqualTo(expected ? 104 : 8));
        Assert.That(AddressOffsetFolding.Run(flow, _ => false), Is.False);
    }

    [Test]
    public void JoinedGenericOwnerFieldAddressRestoresTheNextPaddingRead()
    {
        var owner = Owner("View");
        var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, owner);
        owner.GenericParameters.Add(parameter);
        for (var i = 0; i < 10; i++) owner.InjectFieldContext("prefix" + i, _app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
        var layoutDefinition = Owner("LayoutGroup");
        var paddingParameter = new GenericParameterTypeAnalysisContext("P", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, layoutDefinition);
        layoutDefinition.GenericParameters.Add(paddingParameter);
        var paddingType = Owner("RectOffset");
        // Injected types have no native field-offset table, so use a computed generic layout.
        layoutDefinition.InjectFieldContext("prefix", _app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
        layoutDefinition.InjectFieldContext("Padding", paddingParameter, FieldAttributes.Public);
        var layoutGroup = new GenericInstanceTypeAnalysisContext(layoutDefinition, [paddingType]);
        owner.InjectFieldContext("Layout", layoutGroup, FieldAttributes.Public);
        var source = L("this", new GenericInstanceTypeAnalysisContext(owner, [_app.SystemTypes.SystemStringType]));
        var a = L("a"); var b = L("b"); var joined = L("joined"); var group = L("group"); var padding = L("padding");
        var readGroup = new Instruction(4, OpCode.Move, group, new MemoryOperand(joined)) { MemoryAccessSize = 8 };
        var readPadding = new Instruction(5, OpCode.Move, padding, new MemoryOperand(group, addend: 24)) { MemoryAccessSize = 8 };
        var flow = Flow([new(0, OpCode.Add, a, source, new Immediate(96)), new(1, OpCode.Add, b, source, new Immediate(96)),
            new(2, OpCode.Phi, joined, a, b, b), readGroup, readPadding, new(6, OpCode.Return)]);
        AddressOffsetFolding.Run(flow, _ => false);
        LocalVariables.ResolveTypesAndFields(flow);
        Assert.That(readGroup.Operands[1], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)readGroup.Operands[1]).Field.Name, Is.EqualTo("Layout"));
        Assert.That(group.Type, Is.SameAs(layoutGroup));
        Assert.That(readPadding.Operands[1], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)readPadding.Operands[1]).Field.Name, Is.EqualTo("Padding"));
        Assert.That(padding.Type, Is.SameAs(paddingType));
    }
}
