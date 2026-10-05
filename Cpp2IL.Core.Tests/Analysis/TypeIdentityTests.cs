using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Pipeline;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class TypeIdentityTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private InjectedTypeAnalysisContext Owner(string name = "SameName", AssemblyAnalysisContext? assembly = null)
        => new(assembly ?? _app.Assemblies.First(), "Identity", name, _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private static GenericParameterTypeAnalysisContext Parameter(HasGenericParameters owner, string name = "T")
        => new(name, 0, owner is MethodAnalysisContext ? Il2CppTypeEnum.IL2CPP_TYPE_MVAR : Il2CppTypeEnum.IL2CPP_TYPE_VAR, 0, owner);
    private static void Equal(TypeAnalysisContext a, TypeAnalysisContext b)
    {
        Assert.That(TypeIdentity.Same(a, b), Is.True);
        Assert.That(TypeIdentity.Same(b, a), Is.True);
        Assert.That(TypeIdentity.Comparer.GetHashCode(a), Is.EqualTo(TypeIdentity.Comparer.GetHashCode(b)));
        Assert.That(new HashSet<TypeAnalysisContext>(TypeIdentity.Comparer) { a, b }, Has.Count.EqualTo(1));
    }

    [Test]
    public void NamesDoNotIdentifyDefinitionsOrSuppressMutation()
    {
        var a = Owner(); var b = Owner(); var local = L("value", a);
        Assert.That(a.FullName, Is.EqualTo(b.FullName));
        Assert.That(TypeIdentity.Same(a, b), Is.False);
        var count = AnalysisMutation.Count; local.Type = b;
        Assert.That(AnalysisMutation.Count, Is.EqualTo(count + 1));
        a.Name = "Renamed";
        Assert.That(TypeIdentity.Same(a, b), Is.False);
    }

    [Test]
    public void GenericParameterIdentityIncludesOwnerAndIgnoresParameterDisplayName()
    {
        var owner = Owner(); var a = Parameter(owner); var b = Parameter(Owner()); var equivalent = Parameter(owner, "Renamed");
        Assert.That(TypeIdentity.Same(a, b), Is.False);
        Equal(a, equivalent);
        var local = L("value", new SzArrayTypeAnalysisContext(a)); var count = AnalysisMutation.Count;
        local.Type = new SzArrayTypeAnalysisContext(equivalent);
        Assert.That(AnalysisMutation.Count, Is.EqualTo(count));
        local.Type = new SzArrayTypeAnalysisContext(b);
        Assert.That(AnalysisMutation.Count, Is.EqualTo(count + 1));
    }

    [Test]
    public void RepeatedOrdinaryWrapperAndClassHandleComparisonsAllocateNoTraversalState()
    {
        var original = _app.SystemTypes.SystemInt32Type;
        var duplicate = new TypeAnalysisContext(original.Definition, original.DeclaringAssembly);
        var a = new RuntimeClassTypeAnalysisContext(new SzArrayTypeAnalysisContext(original), original.DeclaringAssembly);
        var b = new RuntimeClassTypeAnalysisContext(new SzArrayTypeAnalysisContext(duplicate), original.DeclaringAssembly);
        for (var i = 0; i < 128; i++) TypeIdentity.Same(a, b);
        var before = GC.GetAllocatedBytesForCurrentThread();
        var equal = true;
        for (var i = 0; i < 4096; i++) equal &= TypeIdentity.Same(a, b);
        var bytes = GC.GetAllocatedBytesForCurrentThread() - before;
        Assert.That(equal, Is.True);
        Assert.That(bytes, Is.Zero);
    }

    [Test]
    public void MetadataDefinitionHasIdentityAcrossContextWrappers()
    {
        var original = _app.SystemTypes.SystemObjectType;
        var duplicate = new TypeAnalysisContext(original.Definition, original.DeclaringAssembly);
        Equal(original, duplicate);
        var generic = Owner("G");
        Equal(new GenericInstanceTypeAnalysisContext(generic, [original]), new GenericInstanceTypeAnalysisContext(generic, [duplicate]));
    }

    [Test]
    public void ArrayRankWrapperKindAndCustomModifiersRemainDistinct()
    {
        var t = _app.SystemTypes.SystemInt32Type; var modifier = Owner("Modifier");
        Equal(new ArrayTypeAnalysisContext(t, 2), new ArrayTypeAnalysisContext(t, 2));
        Assert.That(TypeIdentity.Same(new ArrayTypeAnalysisContext(t, 1), new SzArrayTypeAnalysisContext(t)), Is.False);
        Assert.That(TypeIdentity.Same(new ArrayTypeAnalysisContext(t, 2), new ArrayTypeAnalysisContext(t, 3)), Is.False);
        Assert.That(TypeIdentity.Same(new BoxedTypeAnalysisContext(t), t), Is.False);
        Equal(new CustomModifierTypeAnalysisContext(t, modifier, true), new CustomModifierTypeAnalysisContext(t, modifier, true));
        Assert.That(TypeIdentity.Same(new CustomModifierTypeAnalysisContext(t, modifier, true), new CustomModifierTypeAnalysisContext(t, modifier, false)), Is.False);
        Assert.That(MethodIdentity.SameType(new CustomModifierTypeAnalysisContext(t, modifier, true), new CustomModifierTypeAnalysisContext(t, Owner("Modifier"), true)), Is.False);
    }

    [Test]
    public void RuntimeMethodTargetChangeIsARealMutationButEquivalentWrappersAreNot()
    {
        var owner = Owner(); var a = owner.InjectMethodContext("A", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var b = owner.InjectMethodContext("B", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var first = new RuntimeMethodInfoAnalysisContext(a, owner.DeclaringAssembly);
        var second = new RuntimeMethodInfoAnalysisContext(b, owner.DeclaringAssembly);
        Assert.That(first.FullName, Is.EqualTo(second.FullName));
        var local = L("info", first); var count = AnalysisMutation.Count;
        local.Type = second;
        Assert.That(AnalysisMutation.Count, Is.EqualTo(count + 1));
        local.Type = new RuntimeMethodInfoAnalysisContext(b, owner.DeclaringAssembly);
        Assert.That(AnalysisMutation.Count, Is.EqualTo(count + 1));
        var receiver = L("receiver");
        Assert.That(TypeIdentity.Same(second, new RuntimeMethodInfoAnalysisContext(b, owner.DeclaringAssembly)
            { RequiresVirtualDispatch = true, VirtualDispatchReceiver = receiver }), Is.False);
    }

    [Test]
    public void RuntimeClassIdentityUsesRepresentedDefinitionNotReferringAssembly()
    {
        var a = Owner(); var referring = new InjectedAssemblyAnalysisContext("Referrer", _app);
        Equal(new RuntimeClassTypeAnalysisContext(a, a.DeclaringAssembly), new RuntimeClassTypeAnalysisContext(a, referring));
        var joined = L("joined");
        LocalVariables.PropagatePhi(new(0, OpCode.Phi, joined,
            L("a", new RuntimeClassTypeAnalysisContext(a, a.DeclaringAssembly)),
            L("b", new RuntimeClassTypeAnalysisContext(Owner(), a.DeclaringAssembly))));
        Assert.That(joined.Type, Is.Null, "Same-named, different class handles must not merge.");
        Assert.That(TypeIdentity.Same(new StaticFieldStorageTypeAnalysisContext(a, a.DeclaringAssembly), new ThreadStaticFieldStorageTypeAnalysisContext(a)), Is.False);
    }

    [Test]
    public void FieldHandlesIncludeClosedDeclaringType()
    {
        var owner = Owner(); var p = Parameter(owner); owner.GenericParameters.Add(p);
        var field = owner.InjectFieldContext("Value", p, FieldAttributes.Public);
        var a = new ConcreteGenericFieldAnalysisContext(field, [_app.SystemTypes.SystemStringType]);
        var b = new ConcreteGenericFieldAnalysisContext(field, [_app.SystemTypes.SystemInt32Type]);
        Equal(new RuntimeFieldInfoAnalysisContext(a, owner.DeclaringAssembly), new RuntimeFieldInfoAnalysisContext(
            new ConcreteGenericFieldAnalysisContext(field, [_app.SystemTypes.SystemStringType]), owner.DeclaringAssembly));
        Assert.That(TypeIdentity.Same(new RuntimeFieldInfoAnalysisContext(a, owner.DeclaringAssembly), new RuntimeFieldInfoAnalysisContext(b, owner.DeclaringAssembly)), Is.False);
    }

    [Test]
    public void SameNamedInterfacesDoNotHideAnotherDefinitionsAncestors()
    {
        var target = Owner("Target"); var correct = Owner("Duplicate"); var wrong = Owner("Duplicate"); var implementation = Owner("Implementation");
        foreach (var t in new[] { target, correct, wrong }) t.Attributes |= TypeAttributes.Interface | TypeAttributes.Abstract;
        correct.InterfaceContexts.Add(target);
        implementation.InterfaceContexts.Add(correct); implementation.InterfaceContexts.Add(wrong);
        Assert.That(ReferenceTypeConstraints.Assignable(implementation, target), Is.True);
        Assert.That(ReferenceTypeConstraints.Assignable(wrong, target), Is.False);
    }

    [Test]
    public void RecursiveGenericShapesTerminateAndCheckNonCyclicArguments()
    {
        var owner = Owner("Recursive");
        var a = new GenericInstanceTypeAnalysisContext(owner, []); var b = new GenericInstanceTypeAnalysisContext(owner, []);
        a.GenericArguments.Add(a); b.GenericArguments.Add(b);
        a.GenericArguments.Add(_app.SystemTypes.SystemStringType); b.GenericArguments.Add(_app.SystemTypes.SystemStringType);
        Equal(a, b);
        b.GenericArguments[1] = _app.SystemTypes.SystemInt32Type;
        Assert.That(TypeIdentity.Same(a, b), Is.False);
    }
}
