using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis.Idioms;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ElementPointerWebTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private GenericInstanceTypeAnalysisContext Record(params TypeAnalysisContext[] members)
    {
        var type = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Record" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < members.Length; i++) type.InjectFieldContext("Part" + i, members[i], FieldAttributes.Public);
        return new(type, []);
    }

    [TestCase("valid")] [TestCase("previous")] [TestCase("unknown_width")]
    [TestCase("partial")] [TestCase("cross_boundary")] [TestCase("escape")]
    [TestCase("mixed_use")] [TestCase("wrong_step")] [TestCase("unknown_layout")]
    public void EveryNestedAccessMustBeProvedBeforePointerUnitsChange(string shape)
    {
        var scalar = _app.SystemTypes.SystemSingleType;
        var pair = Record(scalar, scalar); var type = Record(pair, pair);
        if (shape == "unknown_layout") type.OverrideAttributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout;
        var method = ((InjectedTypeAnalysisContext)type.GenericType).InjectMethodContext("Walk", scalar, MethodAttributes.Static);
        LocalVariable L(string name, TypeAnalysisContext? t = null) => new(name, new Register(null, name), t);
        var array = L("array", new SzArrayTypeAnalysisContext(type));
        var start = L("start"); var pointer = L("pointer"); var next = L("next");
        var root = new Instruction(0, OpCode.Add, start, array, new Immediate(4 * _app.Binary.PointerSizeBytes + 12));
        var phi = new Instruction(1, OpCode.Phi, pointer, start, next);
        var step = new Instruction(6, OpCode.Add, next, pointer, new Immediate(shape == "wrong_step" ? 15 : 16));
        var loads = Enumerable.Range(0, 4).Select(i => new Instruction(i + 2, OpCode.Move, L("value" + i, scalar),
            new MemoryOperand(pointer, addend: 4 * i - 12 - (shape == "previous" ? 16 : 0))) { MemoryAccessSize = 4 }).ToArray();
        if (shape == "unknown_width") loads[3].MemoryAccessSize = 0;
        if (shape == "partial") loads[3].MemoryAccessSize = 2;
        if (shape == "cross_boundary") loads[3].MemoryAccessSize = 8;
        if (shape == "mixed_use") loads[3].SetOperand(0, pointer);
        List<Instruction> list = [root, phi, .. loads, step,
            new(7, OpCode.Return, shape == "escape" ? pointer : loads[0].Operands[0])];
        method.ControlFlowGraph = new ISILControlFlowGraph(list); method.Locals = []; method.ParameterLocals = [];
        var before = string.Join("\n", method.ControlFlowGraph.Instructions);
        var context = new MatchContext(method); var idiom = new ElementPointerWeb();
        var changed = idiom.Rewrite(loads[0], context);
        var valid = shape is "valid" or "previous";
        Assert.That(changed, Is.EqualTo(valid));
        if (!valid)
        {
            Assert.That(string.Join("\n", method.ControlFlowGraph.Instructions), Is.EqualTo(before));
            Assert.That(pointer.Type, Is.Null); return;
        }
        foreach (var load in loads.Skip(1)) Assert.That(idiom.Rewrite(load, context), Is.True);
        Assert.That(root.OpCode, Is.EqualTo(OpCode.Move)); Assert.That(((Immediate)step.Operands[2]).Value, Is.EqualTo(1));
        Assert.That(method.ControlFlowGraph.Instructions.SelectMany(i => i.Operands).OfType<MemoryOperand>(), Is.Empty);
        Assert.That(loads.All(l => l.Operands[1] is FieldReference { Field.FieldType.FullName: "System.Single" }), Is.True);
        Assert.That(method.ControlFlowGraph.Instructions.Count(i => i.Operands.Any(o => o is AddressOf { Target: FieldReference })), Is.EqualTo(4));
        if (shape == "previous") Assert.That(method.ControlFlowGraph.Instructions.Count(i => i.OpCode == OpCode.Subtract), Is.EqualTo(4));
        Assert.That(idiom.Rewrite(loads[0], new MatchContext(method)), Is.False);
    }
}
