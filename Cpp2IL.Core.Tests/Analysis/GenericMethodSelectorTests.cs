using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class GenericMethodSelectorTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name) => new(name, new Register(null, name));
    private InjectedTypeAnalysisContext Owner(string name) => new(_app.Assemblies.First(), "GenericSelector", name,
        _app.SystemTypes.SystemObjectType, TypeAttributes.Public);

    private MethodAnalysisContext Definition(bool parameterUsesGeneric = false, bool returnUsesGeneric = false)
    {
        var owner = Owner("Owner");
        owner.GenericParameters.Add(new GenericParameterTypeAnalysisContext("TOwner", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR,
            GenericParameterAttributes.None, owner));
        var method = owner.InjectMethodContext("Start", _app.SystemTypes.SystemVoidType, MethodAttributes.Public);
        var generic = new GenericParameterTypeAnalysisContext("TState", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR,
            GenericParameterAttributes.None, method);
        method.GenericParameters.Add(generic);
        if (returnUsesGeneric) method.OverrideReturnType = generic;
        method.Parameters.Add(new InjectedParameterAnalysisContext("args", parameterUsesGeneric ? generic : new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemObjectType),
            ParameterAttributes.None, 0, method));
        return method;
    }

    private ConcreteGenericMethodAnalysisContext Close(MethodAnalysisContext definition, TypeAnalysisContext argument, TypeAnalysisContext? ownerArgument = null)
        => new(definition, [ownerArgument ?? _app.SystemTypes.SystemObjectType], [argument]);
    private RuntimeMethodInfoAnalysisContext Info(MethodAnalysisContext method) => new(method, _app.Assemblies.First());

    private (MethodAnalysisContext Method, Instruction Phi, List<Block> Arms, Dictionary<LocalVariable, Instruction> Definitions,
        Dictionary<Instruction, Block> Homes) Merge(params IOperand[] inputs)
    {
        var method = Owner("Flow").InjectMethodContext("Run", _app.SystemTypes.SystemInt32Type, MethodAttributes.Static);
        var cfg = method.ControlFlowGraph = new ISILControlFlowGraph([]);
        cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        var join = new Block { ID = 2 };
        var phi = new Instruction(-1, OpCode.Phi, new IOperand[] { L("method") }.Concat(inputs).ToList());
        join.Instructions.Add(phi); join.Instructions.Add(new Instruction(-1, OpCode.Return));
        join.Successors.Add(cfg.ExitBlock); cfg.ExitBlock.Predecessors.Add(join);
        var arms = new List<Block>();
        for (var i = 0; i < inputs.Length; i++)
        {
            var arm = new Block { ID = 3 + i };
            arm.Predecessors.Add(cfg.EntryBlock); cfg.EntryBlock.Successors.Add(arm);
            arm.Successors.Add(join); join.Predecessors.Add(arm);
            arm.Instructions.Add(new Instruction(-1, OpCode.Jump, join));
            arms.Add(arm);
        }
        cfg.Blocks = new[] { cfg.EntryBlock }.Concat(arms).Concat([join, cfg.ExitBlock]).ToList();
        var definitions = new Dictionary<LocalVariable, Instruction> { [(LocalVariable)phi.Operands[0]] = phi };
        var homes = cfg.Blocks.SelectMany(b => b.Instructions.Select(i => (i, b))).ToDictionary(x => x.i, x => x.b);
        method.AnalysisWarnings = [];
        return (method, phi, arms, definitions, homes);
    }

    [Test]
    public void FourInstantiationsAndRepeatedLeavesKeepTheirIncomingEdgeAfterSsaRemoval()
    {
        var definition = Definition();
        TypeAnalysisContext[] arguments = [_app.SystemTypes.SystemStringType, _app.SystemTypes.SystemInt32Type,
            _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemObjectType, _app.SystemTypes.SystemStringType];
        var methods = arguments.Select(t => Close(definition, t)).ToArray();
        var copied = L("copied");
        var fixture = Merge(Info(methods[0]), copied, Info(methods[2]), Info(methods[3]), Info(methods[4]));
        var move = new Instruction(-1, OpCode.Move, copied, Info(methods[1]));
        fixture.Arms[1].Instructions.Insert(0, move);
        fixture.Definitions[copied] = move; fixture.Homes[move] = fixture.Arms[1];

        Assert.That(GenericMethodSelector.TryCreate(fixture.Method, fixture.Phi.Operands[0], fixture.Definitions, fixture.Homes,
            out var selector, out var targets), Is.True);
        Assert.That(targets.Count, Is.EqualTo(4));
        fixture.Homes[fixture.Phi].Instructions[^1].SetOperands(selector);
        SsaForm.Remove(fixture.Method);

        for (var i = 0; i < fixture.Arms.Count; i++)
        {
            var values = new Dictionary<LocalVariable, IOperand>();
            foreach (var instruction in fixture.Arms[i].Instructions)
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable destination, var source] })
                    values[destination] = source is LocalVariable local ? values[local] : source;
            var key = selector is LocalVariable selected ? values[selected] : selector;
            Assert.That(key, Is.TypeOf<Immediate>());
            Assert.That(((ConcreteGenericMethodAnalysisContext)targets[(int)((Immediate)key).Value]).MethodGenericParameters[0],
                Is.SameAs(arguments[i]), $"incoming edge {i}");
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void EquivalentSingleTargetNeedsNoMirrorPhi(bool floatingReturn)
    {
        var definition = Definition();
        if (floatingReturn) definition.OverrideReturnType = _app.SystemTypes.SystemSingleType;
        var fixture = Merge(Info(Close(definition, _app.SystemTypes.SystemStringType)), Info(Close(definition, _app.SystemTypes.SystemStringType)));
        var before = fixture.Method.ControlFlowGraph!.Instructions.ToArray();
        Assert.That(GenericMethodSelector.TryCreate(fixture.Method, fixture.Phi.Operands[0], fixture.Definitions, fixture.Homes,
            out var selector, out var targets), Is.True);
        Assert.That(selector, Is.TypeOf<Immediate>());
        Assert.That(((Immediate)selector).Value, Is.Zero);
        Assert.That(targets.Count, Is.EqualTo(1));
        Assert.That(fixture.Method.ControlFlowGraph.Instructions, Is.EqualTo(before));
    }

    [TestCase("unknown")] [TestCase("typed_unknown")] [TestCase("cycle")] [TestCase("wrong_arity")]
    [TestCase("different_definition")] [TestCase("different_owner")] [TestCase("different_parameter")]
    [TestCase("different_return")] [TestCase("duplicate_definition")] [TestCase("floating_return")]
    public void IncompleteOrIncompatibleTreesAreRejectedWithoutMutation(string shape)
    {
        var definition = Definition(shape == "different_parameter", shape == "different_return");
        if (shape == "floating_return") definition.OverrideReturnType = _app.SystemTypes.SystemSingleType;
        var first = Close(definition, _app.SystemTypes.SystemStringType);
        var second = Close(shape == "different_definition" ? Definition() : definition, _app.SystemTypes.SystemInt32Type,
            shape == "different_owner" ? _app.SystemTypes.SystemStringType : null);
        var unknown = L("unknown");
        if (shape == "typed_unknown") unknown.Type = Info(second);
        var fixture = Merge(Info(first), shape is "unknown" or "typed_unknown" ? unknown : Info(second));
        if (shape == "cycle") fixture.Phi.SetOperand(2, fixture.Phi.Operands[0]);
        if (shape == "wrong_arity") fixture.Phi.SetOperands(fixture.Phi.Operands.Take(2).ToList());
        if (shape == "duplicate_definition")
        {
            var overwrite = new Instruction(-1, OpCode.Move, fixture.Phi.Operands[0], Info(second));
            fixture.Homes[fixture.Phi].Instructions.Insert(1, overwrite);
            fixture.Homes[overwrite] = fixture.Homes[fixture.Phi];
            fixture.Definitions[(LocalVariable)fixture.Phi.Operands[0]] = overwrite;
        }
        var instructions = fixture.Method.ControlFlowGraph!.Instructions.ToArray();
        var operands = instructions.Select(i => i.Operands.ToArray()).ToArray();
        var definitions = fixture.Definitions.ToArray(); var homes = fixture.Homes.ToArray();
        Assert.That(GenericMethodSelector.TryCreate(fixture.Method, fixture.Phi.Operands[0], fixture.Definitions, fixture.Homes,
            out _, out var targets), Is.False);
        Assert.That(targets, Is.Empty);
        Assert.That(fixture.Method.ControlFlowGraph.Instructions, Is.EqualTo(instructions));
        for (var i = 0; i < instructions.Length; i++) Assert.That(instructions[i].Operands, Is.EqualTo(operands[i]));
        Assert.That(fixture.Definitions, Is.EquivalentTo(definitions));
        Assert.That(fixture.Homes, Is.EquivalentTo(homes));
    }
}
