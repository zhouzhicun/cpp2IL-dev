using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis.Idioms;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ScalarStructFieldStoreTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp]
    public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase("UnityEngine.Vector3", "System.Single", true)]
    [TestCase("UnityEngine.Color", "System.Single", true)]
    [TestCase("UnityEngine.Vector3", "System.Double", false)]
    [TestCase("UnityEngine.Vector3", "UnityEngine.Vector3", false)]
    [TestCase("System.Single", "System.Single", false)]
    public void OnlyRewritesMatchingFirstComponent(string targetName, string sourceName, bool expected)
    {
        var targetType = _app.AllTypes.First(t => t.FullName == targetName);
        var sourceType = _app.AllTypes.First(t => t.FullName == sourceName);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Owner", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var field = new InjectedFieldAnalysisContext("value", targetType, FieldAttributes.Public, owner, 16);
        var obj = new LocalVariable("obj", new Register(null, "X0"), owner);
        var source = new LocalVariable("source", new Register(null, "V0"), sourceType);
        var target = new FieldReference(field, obj, 16);
        var store = new Instruction(0, OpCode.Move, target, source);
        method.ControlFlowGraph = new ISILControlFlowGraph([store, new(1, OpCode.Return)]);
        var context = new MatchContext(method) { Current = store };
        var idiom = VectorIdioms.All.Single(i => i.Name == "scalar-struct-field-store");
        Assert.That(idiom.Rewrite(store, context), Is.EqualTo(expected));
        if (!expected) { Assert.That(store.Operands[0], Is.SameAs(target)); return; }
        var component = (FieldReference)store.Operands[0];
        Assert.That(component.Field.Name, Is.EqualTo(targetName == "UnityEngine.Color" ? "r" : "x"));
        var address = method.ControlFlowGraph.Instructions.Single(i => i.Operands.Count == 2 && i.Operands[1] is AddressOf);
        Assert.That(((AddressOf)address.Operands[1]).Target, Is.SameAs(target));
        Assert.That(store.Operands[1], Is.SameAs(source));
        Assert.That(idiom.Rewrite(store, new MatchContext(method) { Current = store }), Is.False, "the scalar field must not expand recursively");
    }
}
