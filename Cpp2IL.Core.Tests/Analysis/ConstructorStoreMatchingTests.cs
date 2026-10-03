using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public partial class InlinedConstructorRecoveryTests
{
    [TestCase("012")] [TestCase("021")] [TestCase("102")]
    [TestCase("120")] [TestCase("201")] [TestCase("210")]
    public void IndependentStoresBindArgumentsByMetadataField(string permutation)
    {
        var f = Build(); var summary = Summary(f)!;
        var at = f.Body.IndexOf(f.Call) + 1;
        var stores = f.Body.Skip(at).Take(3).ToArray();
        for (var i = 0; i < 3; i++) f.Body[at + i] = stores[permutation[i] - '0'];
        Refresh(f);
        var match = InlinedConstructorRecovery.Find(f.Caller, f.Owner, f.Call, _ => summary);
        Assert.That(match, Is.Not.Null);
        Assert.That(match!.Arguments, Is.EqualTo(f.Parameters));
        Assert.That(match.Stores, Is.EqualTo(f.Body.Skip(at).Take(3)));
    }

    [TestCase("overlap")] [TestCase("ordered")] [TestCase("duplicate")]
    public void ReorderedStoresRequireIndependentUnorderedMetadataRanges(string invalid)
    {
        var f = Build("reordered"); var summary = Summary(f)!;
        var stores = summary.Stores.ToArray();
        if (invalid == "overlap") stores[0] = stores[0] with { Offset = stores[1].Offset + 1 };
        if (invalid == "ordered") stores[0] = stores[0] with { Access = stores[0].Access with { Ordered = true } };
        if (invalid == "duplicate") stores[0] = stores[2];
        Assert.That(InlinedConstructorRecovery.Find(f.Caller, f.Owner, f.Call,
            _ => summary with { Stores = stores }), Is.Null);
    }

    [TestCase("interface", true)] [TestCase("inherited-interface", true)]
    [TestCase("base", true)] [TestCase("unrelated", false)] [TestCase("downcast", false)]
    [TestCase("value", false)] [TestCase("pointer", false)] [TestCase("byref", false)]
    public void ReferenceArgumentsRequireProvenManagedAssignment(string relationship, bool accepted)
    {
        var t = _app.SystemTypes;
        var contract = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Unrelated",
            "Contract" + Guid.NewGuid().ToString("N"), null, TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        var parent = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Unrelated",
            "Parent" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var child = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Unrelated",
            "Child" + Guid.NewGuid().ToString("N"), parent, TypeAttributes.Public);
        TypeAnalysisContext actual = child, expected = contract;
        switch (relationship)
        {
            case "interface": child.InterfaceContexts.Add(contract); break;
            case "inherited-interface": parent.InterfaceContexts.Add(contract); break;
            case "base": expected = parent; break;
            case "downcast": actual = parent; expected = child; break;
            case "value": actual = t.SystemInt64Type; expected = t.SystemObjectType; break;
            case "pointer": actual = new PointerTypeAnalysisContext(child); expected = t.SystemObjectType; break;
            case "byref": actual = new ByRefTypeAnalysisContext(child); expected = t.SystemObjectType; break;
        }
        var f = Build(fieldTypes: [t.SystemInt32Type, t.SystemInt64Type, expected]);
        var summary = Summary(f)!; Assert.That(summary, Is.Not.Null);
        f.Parameters[2].Type = actual;
        var match = InlinedConstructorRecovery.Find(f.Caller, f.Owner, f.Call, _ => summary);
        Assert.That(match != null, Is.EqualTo(accepted));
        if (accepted) Assert.That(match!.Arguments[2], Is.SameAs(f.Parameters[2]));
    }
}
