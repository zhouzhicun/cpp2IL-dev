using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class AddressPhiConstantTests
{
    [TestCase("immediates", true)]
    [TestCase("mixed", true)]
    [TestCase("self", true)]
    [TestCase("disagree", false)]
    [TestCase("unmapped", false)]
    [TestCase("multiple_definitions", false)]
    public void ImageAddressRecognitionSurvivesConstantPhiSpecialization(string shape, bool expected)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "ImagePage", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Read", app.SystemTypes.SystemInt32Type, MethodAttributes.Static);
        LocalVariable L(string name) => new(name, new Register(null, name));
        const long page = 0x2ABC000;
        var input = L("input"); var pointer = L("pointer"); var result = L("result");
        var phi = new Instruction(1, OpCode.Phi, pointer, new Immediate(page), shape switch
        {
            "mixed" => input,
            "self" => pointer,
            "disagree" => new Immediate(page + 4096),
            _ => new Immediate(page),
        });
        var read = new Instruction(2, OpCode.Move, result, new MemoryOperand(pointer, addend: 0x5E0));
        var cfg = method.ControlFlowGraph = new ISILControlFlowGraph([new(0, OpCode.Move, input, new Immediate(page)), phi, read, new(3, OpCode.Return, result)]);
        if (shape == "multiple_definitions") cfg.Blocks.First(b => b.Instructions.Contains(phi)).Instructions.Insert(0, new(-1, OpCode.Move, pointer, new Immediate(page)));
        Assert.That(AddressOffsetFolding.Run(method, _ => shape != "unmapped"), Is.EqualTo(expected));
        var memory = (MemoryOperand)read.Operands[1];
        Assert.That(memory.Base, expected ? Is.Null : Is.SameAs(pointer));
        Assert.That(memory.Addend, Is.EqualTo(expected ? page + 0x5E0 : 0x5E0));
        Assert.That(AddressOffsetFolding.Run(method, _ => shape != "unmapped"), Is.False);
    }
}
