using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class NestedOperandDependencyTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [Test, Combinatorial]
    public void NestedIndexKeepsItsOwnerDefinitionAndSurvivesCoalescing(
        [Values("enum", "value", "reference")] string shape, [Values] bool nestedArray, [Values] bool addressed)
    {
        var t = _app.SystemTypes;
        TypeAnalysisContext type;
        if (shape == "enum") type = _app.AllTypes.First(t => t.FullName == "UnityEngine.KeyCode");
        else
        {
            var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "IndexOwner" + Guid.NewGuid().ToString("N"),
                shape == "value" ? t.SystemValueTypeType : t.SystemObjectType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            definition.InjectFieldContext("Position", t.SystemInt32Type, FieldAttributes.Public);
            type = shape == "value" ? new GenericInstanceTypeAnalysisContext(definition, []) : definition;
        }
        var field = (type is GenericInstanceTypeAnalysisContext instance ? instance.GenericType.Fields : type.Fields).First(f => !f.IsStatic);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Use" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static,
            new SzArrayTypeAnalysisContext(t.SystemInt32Type), new SzArrayTypeAnalysisContext(t.SystemInt32Type), type);
        var args = method.Parameters.Select((p, i) => new LocalVariable(p.ParameterName, new(null, "P" + i), p.ParameterType) { ParameterIndex = i }).ToArray();
        var alias = new LocalVariable("indexOwner", new(null, "COPY"), type);
        var result = new LocalVariable("result", new(null, "RESULT"), t.SystemInt32Type);
        var address = new LocalVariable("elementAddress", new(null, "ADDRESS"), new ByRefTypeAnalysisContext(t.SystemInt32Type));
        IOperand index = new FieldReference(field, alias, field.Offset);
        if (nestedArray) index = new ArrayAccess(args[1], index);
        var element = new ArrayAccess(args[0], index);
        var copy = new Instruction(0, OpCode.Move, alias, args[2]);
        var access = new Instruction(1, OpCode.Move, addressed ? address : result, addressed ? new AddressOf(element) : element);
        var body = new System.Collections.Generic.List<Instruction> { copy, access };
        if (addressed) body.Add(new(2, OpCode.Move, result, new MemoryOperand(address)));
        body.Add(new(3, OpCode.Return, result));
        method.ControlFlowGraph = new(body); method.ParameterLocals = [.. args]; method.Locals = [.. args, alias, result, address]; method.AnalysisWarnings = [];
        Assert.That(MatchContext.ReadLocals(access), Does.Contain(alias));
        DeadCodeEliminator.RunWithLocalStores(method);
        Assert.That(copy.OpCode, Is.EqualTo(OpCode.Move));
        CopyCoalescer.Run(method); DeadCodeEliminator.RunWithLocalStores(method); LocalVariables.RemoveUnused(method);
        foreach (var local in method.ControlFlowGraph.Instructions.SelectMany(i => i.Operands).SelectMany(OperandLocals.Read))
            Assert.That(method.Locals, Does.Contain(local));
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var runtimeType = run.GetParameters()[2].ParameterType;
        for (var i = 0; i < 4; i++)
        {
            object input;
            if (shape == "enum") input = Enum.ToObject(runtimeType, i);
            else { input = Activator.CreateInstance(runtimeType)!; runtimeType.GetField("Position")!.SetValue(input, i); }
            var observed = run.Invoke(null, [new[] { 117, -313, int.MinValue, 911 }, new[] { 3, 2, 1, 0 }, input]);
            Assert.That(observed, Is.EqualTo(new[] { 117, -313, int.MinValue, 911 }[nestedArray ? 3 - i : i]));
        }
    }

    [Test]
    public void NestedIndexIsNotReboundToAnOverwrittenParameter()
    {
        var t = _app.SystemTypes; var type = _app.AllTypes.First(t => t.FullName == "UnityEngine.KeyCode");
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Snapshots" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static,
            new SzArrayTypeAnalysisContext(t.SystemInt32Type), type, type);
        var p = method.Parameters.Select((a, i) => new LocalVariable(a.ParameterName, new(null, "P" + i), a.ParameterType) { ParameterIndex = i }).ToArray();
        var saved = new LocalVariable("saved", new(null, "SAVED"), type);
        var loaded = new LocalVariable("loaded", new(null, "LOADED"), t.SystemInt32Type);
        var result = new LocalVariable("result", new(null, "RESULT"), t.SystemInt32Type);
        var field = type.Fields.First(f => !f.IsStatic);
        method.ControlFlowGraph = new([
            new(0, OpCode.Move, saved, p[1]), new(1, OpCode.Move, p[1], p[2]),
            new(2, OpCode.Move, loaded, new ArrayAccess(p[0], new FieldReference(field, saved, 0))),
            new(3, OpCode.Add, result, loaded, new FieldReference(field, p[1], 0)), new(4, OpCode.Return, result)]);
        method.ParameterLocals = [.. p]; method.Locals = [.. p, saved, loaded, result]; method.AnalysisWarnings = [];
        CopyCoalescer.Run(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var enumType = run.GetParameters()[1].ParameterType;
        Assert.That(run.Invoke(null, [new[] { 117, 313, 511 }, Enum.ToObject(enumType, 1), Enum.ToObject(enumType, 2)]), Is.EqualTo(315));
    }
}
