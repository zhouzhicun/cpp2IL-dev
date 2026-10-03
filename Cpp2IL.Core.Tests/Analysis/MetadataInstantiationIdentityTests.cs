using System;
using System.Linq;
using System.Reflection;
using System.Threading.Tasks;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class MetadataInstantiationIdentityTests
{
    private ApplicationAnalysisContext _app = null!;
    private MetadataQueryIndex Index => MetadataQueryIndex.GetOrCreate(_app);
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private InjectedTypeAnalysisContext Owner(string name, AssemblyAnalysisContext? assembly = null) =>
        new(assembly ?? _app.Assemblies.First(), "InstantiationIdentity", name,
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);

    private static GenericParameterTypeAnalysisContext Parameter(HasGenericParameters owner, string name = "T", int index = 0)
    {
        var parameter = new GenericParameterTypeAnalysisContext(name, index,
            owner is MethodAnalysisContext ? Il2CppTypeEnum.IL2CPP_TYPE_MVAR : Il2CppTypeEnum.IL2CPP_TYPE_VAR, 0, owner);
        owner.GenericParameters.Add(parameter);
        return parameter;
    }

    private (InjectedTypeAnalysisContext Type, MethodAnalysisContext Constructor) Container()
    {
        // Deliberately repeat display names across tests: each injected definition
        // is independent metadata, just as equal names in different assemblies are.
        var type = Owner("List`1"); Parameter(type, "TItem");
        return (type, type.InjectMethodContext(".ctor", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName));
    }

    [TestCase(false)] [TestCase(true)]
    public void CallerOrderDoesNotChangeOpenGenericConstructorProof(bool reverse)
    {
        var (list, ctor) = Container();
        var owners = new[] { Owner("First`1"), Owner("Second`1") };
        foreach (var owner in owners) Parameter(owner);
        if (reverse) Array.Reverse(owners);
        foreach (var owner in owners)
        {
            var parameter = owner.GenericParameters[0];
            var instance = new GenericInstanceTypeAnalysisContext(list, [parameter]);
            var method = owner.InjectMethodContext("Make", instance, MethodAttributes.Public | MethodAttributes.Static);
            var value = new LocalVariable("value", new Register(null, "X0"), instance);
            var allocation = new Instruction(0, OpCode.Newobj, value, new RuntimeClassTypeAnalysisContext(instance, owner.DeclaringAssembly));
            var call = new Instruction(1, OpCode.CallVoid,
                new ConcreteGenericMethodAnalysisContext(ctor, [_app.SystemTypes.SystemInt32Type], []), value);
            method.ControlFlowGraph = new([allocation, call, new(2, OpCode.Return, value)]);
            method.Locals = [value]; method.ParameterLocals = []; method.AnalysisWarnings = [];

            Assert.That(GenericTypePreservation.RefineCalls(method), Is.True);
            Assert.That(((ConcreteGenericMethodAnalysisContext)call.Operands[0]).TypeGenericParameters[0], Is.SameAs(parameter),
                "the refined call must use this caller's T, even after another caller cached its own T");
            Assert.That(ObjectConstructionRecovery.Run(method), Is.True);
            Assert.That(allocation.OpCode, Is.EqualTo(OpCode.ConstructObject));
        }
    }

    [Test]
    public void ConcurrentCallersKeepTheirOwnGenericScopes()
    {
        var (_, ctor) = Container();
        var parameters = Enumerable.Range(0, 64).Select(i => Parameter(Owner("Caller" + i))).ToArray();
        var results = new ConcreteGenericMethodAnalysisContext[parameters.Length * 16];
        Parallel.For(0, results.Length, i => results[i] = Index.GetInstantiation(ctor, [parameters[i % parameters.Length]], []));
        for (var i = 0; i < results.Length; i++)
        {
            Assert.That(results[i].TypeGenericParameters[0], Is.SameAs(parameters[i % parameters.Length]));
            Assert.That(results[i], Is.SameAs(results[i % parameters.Length]));
        }
    }

    [Test]
    public void ParameterOwnerKindAndIndexRemainDistinct()
    {
        var (_, ctor) = Container();
        var owner = Owner("Scope`2");
        var method = owner.InjectMethodContext("Scope", _app.SystemTypes.SystemVoidType, MethodAttributes.Public);
        var parameters = new[] { Parameter(owner, "T", 0), Parameter(owner, "T", 1), Parameter(method, "T", 0) };
        var instances = parameters.Select(p => Index.GetInstantiation(ctor, [p], [])).ToArray();
        for (var i = 0; i < parameters.Length; i++) Assert.That(instances[i].TypeGenericParameters[0], Is.SameAs(parameters[i]));
        Assert.That(instances.Distinct().Count(), Is.EqualTo(3));
    }

    [Test]
    public void MethodGenericArgumentsKeepTheirOwners()
    {
        var target = Owner("Target").InjectMethodContext("Identity", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        Parameter(target);
        var left = Parameter(Owner("Caller").InjectMethodContext("Left", _app.SystemTypes.SystemVoidType, MethodAttributes.Static));
        var right = Parameter(Owner("Caller").InjectMethodContext("Right", _app.SystemTypes.SystemVoidType, MethodAttributes.Static));
        Assert.That(Index.GetInstantiation(target, [], [left]).MethodGenericParameters[0], Is.SameAs(left));
        Assert.That(Index.GetInstantiation(target, [], [right]).MethodGenericParameters[0], Is.SameAs(right));
    }

    [Test]
    public void SameNamedDefinitionsAndAssembliesDoNotShareInstances()
    {
        var (_, ctor) = Container();
        var a = Owner("Payload", new InjectedAssemblyAnalysisContext("First", _app));
        var b = Owner("Payload", new InjectedAssemblyAnalysisContext("Second", _app));
        var c = Owner("Payload", a.DeclaringAssembly);
        var results = new[] { a, b, c }.Select(t => Index.GetInstantiation(ctor, [t], [])).ToArray();
        Assert.That(results.Distinct().Count(), Is.EqualTo(3));
        for (var i = 0; i < results.Length; i++) Assert.That(results[i].TypeGenericParameters[0], Is.SameAs(new[] { a, b, c }[i]));
    }

    [Test]
    public void SameSignatureMethodsAndGenericAritiesKeepDefinitionIdentity()
    {
        var owner = Owner("SameMethods");
        var first = owner.InjectMethodContext("Call", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var second = owner.InjectMethodContext("Call", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var generic = owner.InjectMethodContext("Call", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        Parameter(generic);
        var a = Index.GetInstantiation(first, [], []);
        var b = Index.GetInstantiation(second, [], []);
        var c = Index.GetInstantiation(generic, [], []);
        Assert.That(a.BaseMethodContext, Is.SameAs(first));
        Assert.That(b.BaseMethodContext, Is.SameAs(second));
        Assert.That(c.BaseMethodContext, Is.SameAs(generic));
    }

    [Test]
    public void EquivalentNestedArgumentShapesShareButForeignParametersDoNot()
    {
        var (_, ctor) = Container();
        var (nested, _) = Container();
        var first = Parameter(Owner("First")); var second = Parameter(Owner("Second"));
        TypeAnalysisContext Shape(TypeAnalysisContext t) => new SzArrayTypeAnalysisContext(new GenericInstanceTypeAnalysisContext(nested, [t]));
        var a = Index.GetInstantiation(ctor, [Shape(first)], []);
        var b = Index.GetInstantiation(ctor, [Shape(first)], []);
        var c = Index.GetInstantiation(ctor, [Shape(second)], []);
        Assert.That(a, Is.SameAs(b)); Assert.That(c, Is.Not.SameAs(a));
    }

    [Test]
    public void ArrayRankAndByRefShapesRemainDistinct()
    {
        var (_, ctor) = Container();
        var element = _app.SystemTypes.SystemInt32Type;
        TypeAnalysisContext[] shapes = [new SzArrayTypeAnalysisContext(element), new ArrayTypeAnalysisContext(element, 1),
            new ArrayTypeAnalysisContext(element, 2), new ByRefTypeAnalysisContext(element), new PointerTypeAnalysisContext(element)];
        var results = shapes.Select(t => Index.GetInstantiation(ctor, [t], [])).ToArray();
        Assert.That(results.Distinct().Count(), Is.EqualTo(shapes.Length));
        Assert.That(Index.GetInstantiation(ctor, [new ArrayTypeAnalysisContext(element, 2)], []), Is.SameAs(results[2]));
    }

    [Test]
    public void MutatingCallerArgumentListDoesNotCorruptTheCacheKey()
    {
        var (_, ctor) = Container();
        TypeAnalysisContext[] arguments = [_app.SystemTypes.SystemInt32Type];
        var first = Index.GetInstantiation(ctor, arguments, []);
        arguments[0] = _app.SystemTypes.SystemStringType;
        var second = Index.GetInstantiation(ctor, arguments, []);
        Assert.That(first.TypeGenericParameters[0], Is.SameAs(_app.SystemTypes.SystemInt32Type));
        Assert.That(second.TypeGenericParameters[0], Is.SameAs(_app.SystemTypes.SystemStringType));
        Assert.That(Index.GetInstantiation(ctor, [_app.SystemTypes.SystemInt32Type], []), Is.SameAs(first));
    }

    [Test]
    public void SameMetadataDefinitionContextStillReusesTheCache()
    {
        var method = _app.SystemTypes.SystemObjectType.Methods.First(m => m.Definition != null && m.GenericParameters.Count == 0);
        var duplicate = new MethodAnalysisContext(method.Definition, method.DeclaringType!);
        Assert.That(Index.GetInstantiation(method, [], []), Is.SameAs(Index.GetInstantiation(duplicate, [], [])));
    }

    [Test]
    public void ExistingNativeInstantiationRetainsItsPointerAndMethodRef()
    {
        var existing = _app.MethodsByAddress.Values.SelectMany(m => m).OfType<ConcreteGenericMethodAnalysisContext>()
            .First(m => !m.IsPartialInstantiation && m.UnderlyingPointer != 0);
        var cached = Index.GetInstantiation(existing.BaseMethodContext, existing.TypeGenericParameters, existing.MethodGenericParameters);
        Assert.That(cached.MethodRef, Is.Not.Null);
        Assert.That(cached.UnderlyingPointer, Is.EqualTo(existing.UnderlyingPointer));
        Assert.That(cached, Is.SameAs(existing));
    }
}
