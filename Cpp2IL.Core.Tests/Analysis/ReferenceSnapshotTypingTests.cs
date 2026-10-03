using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ReferenceSnapshotTypingTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    [TestCase("receiver", true)] [TestCase("copy", true)] [TestCase("null", true)] [TestCase("return", true)]
    [TestCase("store", true)] [TestCase("parameter", true)] [TestCase("scalar_consumer", false)]
    [TestCase("partial", false)] [TestCase("multiple_definitions", false)] [TestCase("unknown_call", false)]
    [TestCase("arithmetic", false)] [TestCase("address", false)] [TestCase("phi", false)]
    public void ResolvedReferenceSnapshotNeedsConsistentUses(string shape, bool expected)
    {
        var objectType = _app.SystemTypes.SystemObjectType; var integer = _app.SystemTypes.SystemInt32Type;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Owner", objectType, TypeAttributes.Public);
        var child = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Child", objectType, TypeAttributes.Public);
        var field = owner.InjectFieldContext("Child", child, FieldAttributes.Public);
        var instance = new LocalVariable("owner", new Register(null, "OWNER"), owner);
        var snapshot = new LocalVariable("saved", new Register(null, "SAVED"), integer);
        var alias = new LocalVariable("alias", new Register(null, "ALIAS"), integer);
        var result = new LocalVariable("result", new Register(null, "RESULT"));
        var method = owner.InjectMethodContext("Flow", shape == "return" ? child : _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var consumer = child.InjectMethodContext("Observe", _app.SystemTypes.SystemVoidType, MethodAttributes.Public);
        var width = _app.Binary.PointerSizeBytes;
        var load = new Instruction(0, OpCode.Move, snapshot, new FieldReference(field, instance, 0))
            { MemoryAccessSize = shape == "partial" ? width / 2 : width };
        var call = new Instruction(2, OpCode.CallVoid, consumer, shape == "copy" ? alias : snapshot);
        var code = new System.Collections.Generic.List<Instruction> { load };
        if (shape == "copy") code.Add(new(1, OpCode.Move, alias, snapshot));
        if (shape == "null") code.Add(new(1, OpCode.CheckEqual, result, snapshot, Imm(0)));
        if (shape == "multiple_definitions") code.Add(new(1, OpCode.Move, snapshot, Imm(42)));
        if (shape == "arithmetic") code.Add(new(1, OpCode.Add, result, snapshot, Imm(1)));
        if (shape == "address") code.Add(new(1, OpCode.Move, result, new AddressOf(snapshot)));
        if (shape == "phi") code.Add(new(1, OpCode.Phi, result, snapshot, Imm(0)));
        if (shape == "store") code.Add(new(1, OpCode.Move, new FieldReference(field, instance, 0), snapshot));
        if (shape is "parameter" or "scalar_consumer")
        {
            var target = owner.InjectMethodContext("Consume", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, shape == "parameter" ? child : integer);
            code.Add(new(1, OpCode.CallVoid, target, snapshot));
        }
        if (shape == "unknown_call") call.SetOperand(0, Imm(0x1000));
        code.Add(call); code.Add(shape == "return" ? new(3, OpCode.Return, snapshot) : new(3, OpCode.Return));
        method.ControlFlowGraph = new ISILControlFlowGraph(code); method.ParameterLocals = [instance]; method.Locals = [instance, snapshot, alias, result];
        var before = string.Join("\n", method.ControlFlowGraph.Instructions);
        Assert.That(ReferenceSnapshotTyping.Run(method), Is.EqualTo(expected));
        Assert.That(snapshot.Type, Is.SameAs(expected ? child : integer));
        if (shape == "copy") Assert.That(alias.Type, Is.SameAs(child));
        Assert.That(ReferenceSnapshotTyping.Run(method), Is.False);
        // No expression, access or consumer gets replaced to make the types agree.
        Assert.That(method.ControlFlowGraph.Instructions.Select(i => i.OpCode), Is.EqualTo(code.Select(i => i.OpCode)));
    }
}
