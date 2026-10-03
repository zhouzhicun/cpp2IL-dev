using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class GenericMethodIdentityTests
{
    private ApplicationAnalysisContext _app = null!;

    [OneTimeSetUp]
    public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private InjectedTypeAnalysisContext Owner(string name = "Activity", AssemblyAnalysisContext? assembly = null) =>
        new(assembly ?? _app.Assemblies.First(), "MethodIdentity", name, _app.SystemTypes.SystemObjectType, TypeAttributes.Public);

    private InjectedMethodAnalysisContext GenericMethod(InjectedTypeAnalysisContext owner, params TypeAnalysisContext[] parameters)
    {
        var method = owner.InjectMethodContext("Start", _app.SystemTypes.SystemVoidType, MethodAttributes.Public, parameters);
        method.GenericParameters.Add(new("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, 0, method));
        return method;
    }

    private RuntimeMethodInfoAnalysisContext Handle(MethodAnalysisContext method) => new(method, _app.Assemblies.First());

    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);

    private LocalVariable Merge(MethodAnalysisContext first, MethodAnalysisContext second)
    {
        var destination = Local("joined");
        LocalVariables.PropagatePhi(new(0, OpCode.Phi, destination, Local("first", Handle(first)), Local("second", Handle(second))));
        return destination;
    }

    [TestCase("Close", "Notice")]
    [TestCase("Close", "Launch")]
    [TestCase("Close", "Over")]
    public void DifferentMethodArgumentsNeverChooseOnePhiRepresentative(string first, string second)
    {
        var method = GenericMethod(Owner());
        var left = method.MakeGenericInstanceMethod(Owner(first));
        var right = method.MakeGenericInstanceMethod(Owner(second));

        Assert.That(Merge(left, right).Type, Is.Null);
    }

    [Test]
    public void EquivalentConcreteInstancesRetainTheirExactHandle()
    {
        var method = GenericMethod(Owner());
        var payload = Owner("Payload");
        var first = method.MakeGenericInstanceMethod(new SzArrayTypeAnalysisContext(payload));
        var second = method.MakeGenericInstanceMethod(new SzArrayTypeAnalysisContext(payload));

        Assert.That(Merge(first, second).Type, Is.TypeOf<RuntimeMethodInfoAnalysisContext>());
    }

    [Test]
    public void DifferentOwnerArgumentsDoNotMerge()
    {
        var owner = Owner("Activity`1");
        owner.GenericParameters.Add(new("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, 0, owner));
        var method = GenericMethod(owner);
        var first = method.MakeConcreteGenericMethod([_app.SystemTypes.SystemInt32Type], [_app.SystemTypes.SystemObjectType]);
        var second = method.MakeConcreteGenericMethod([_app.SystemTypes.SystemInt64Type], [_app.SystemTypes.SystemObjectType]);

        Assert.That(Merge(first, second).Type, Is.Null);
    }

    [Test]
    public void EquivalentOwnerAndMethodArgumentStructuresMerge()
    {
        var owner = Owner("Activity`1");
        owner.GenericParameters.Add(new("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, 0, owner));
        var payload = Owner("Payload");
        var method = GenericMethod(owner);
        var first = method.MakeConcreteGenericMethod([new SzArrayTypeAnalysisContext(payload)], [new SzArrayTypeAnalysisContext(payload)]);
        var second = method.MakeConcreteGenericMethod([new SzArrayTypeAnalysisContext(payload)], [new SzArrayTypeAnalysisContext(payload)]);

        Assert.That(Merge(first, second).Type, Is.TypeOf<RuntimeMethodInfoAnalysisContext>());
    }

    [Test]
    public void SameNamedOverloadsKeepSeparateMethodDefinitions()
    {
        var owner = Owner();
        var first = GenericMethod(owner, _app.SystemTypes.SystemInt32Type);
        var second = GenericMethod(owner, _app.SystemTypes.SystemObjectType);

        Assert.That(Merge(first.MakeGenericInstanceMethod(owner), second.MakeGenericInstanceMethod(owner)).Type, Is.Null);
    }

    [Test]
    public void SameSignatureInjectedDefinitionsAreStillDifferentMethods()
    {
        var owner = Owner();
        var first = GenericMethod(owner);
        var second = GenericMethod(owner);

        Assert.That(Merge(first.MakeGenericInstanceMethod(owner), second.MakeGenericInstanceMethod(owner)).Type, Is.Null);
    }

    [Test]
    public void SameNamedMethodsFromDifferentAssembliesDoNotMerge()
    {
        var first = GenericMethod(Owner("Activity", new InjectedAssemblyAnalysisContext("First", _app)));
        var second = GenericMethod(Owner("Activity", new InjectedAssemblyAnalysisContext("Second", _app)));

        Assert.That(Merge(first, second).Type, Is.Null);
    }

    [Test]
    public void SameNamedGenericArgumentDefinitionsDoNotMerge()
    {
        var method = GenericMethod(Owner());
        var first = Owner("Payload");
        var second = Owner("Payload");

        Assert.That(Merge(method.MakeGenericInstanceMethod(first), method.MakeGenericInstanceMethod(second)).Type, Is.Null);
    }

    [Test]
    public void IndependentContextsForTheSameMetadataDefinitionMerge()
    {
        var original = _app.SystemTypes.SystemObjectType.Methods.First(m => m.Definition != null);
        var duplicate = new MethodAnalysisContext(original.Definition, original.DeclaringType!);

        Assert.That(Merge(original, duplicate).Type, Is.TypeOf<RuntimeMethodInfoAnalysisContext>());
    }

    [Test]
    public void ExistingPhiHandleIsRevokedWhenALaterInputConflicts()
    {
        var method = GenericMethod(Owner());
        var first = Local("first", Handle(method.MakeGenericInstanceMethod(Owner("Close"))));
        var second = Local("second", first.Type);
        var destination = Local("joined");
        var phi = new Instruction(0, OpCode.Phi, destination, first, second);
        LocalVariables.PropagatePhi(phi);
        Assert.That(destination.Type, Is.TypeOf<RuntimeMethodInfoAnalysisContext>());

        second.Type = Handle(method.MakeGenericInstanceMethod(Owner("Notice")));
        Assert.That(LocalVariables.PropagatePhi(phi), Is.True);
        Assert.That(destination.Type, Is.Null);
        Assert.That(LocalVariables.PropagatePhi(phi), Is.False);
    }

    [Test]
    public void UnknownPhiInputCannotBorrowAnotherPathsMethodHandle()
    {
        var first = Local("first", Handle(GenericMethod(Owner()).MakeGenericInstanceMethod(Owner("Close"))));
        var unknown = Local("unknown");
        var destination = Local("joined");

        LocalVariables.PropagatePhi(new(0, OpCode.Phi, destination, first, unknown));

        Assert.That(destination.Type, Is.Null);
        Assert.That(unknown.Type, Is.Null);
    }

    private MethodAnalysisContext SlottedMethod(int index = 0)
    {
        var source = _app.SystemTypes.SystemObjectType.Methods.Where(m => m.Definition?.slot is < ushort.MaxValue)
            .OrderBy(m => m.Definition!.slot).ElementAt(index);
        var method = new MethodAnalysisContext(source.Definition, source.DeclaringType!);
        method.GenericParameters.Add(new("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, 0, method));
        return method;
    }

    [TestCase("move")]
    [TestCase("direct_handle")]
    [TestCase("handle_phi")]
    [TestCase("slot_phi")]
    [TestCase("copy_phi")]
    [TestCase("repeated_dag")]
    public void SlotLoadsFollowMoveAndAgreeingPhiSources(string shape)
    {
        var method = SlottedMethod();
        var firstHandle = Handle(method.MakeGenericInstanceMethod(_app.SystemTypes.SystemInt32Type));
        var secondHandle = Handle(method.MakeGenericInstanceMethod(_app.SystemTypes.SystemInt64Type));
        var first = Local("first"); var second = Local("second"); var joined = Local("joined");
        var definitions = new Dictionary<LocalVariable, Instruction>
        {
            [first] = new(0, OpCode.Move, first, firstHandle),
            [second] = new(1, OpCode.Move, second, secondHandle),
            [joined] = new(2, OpCode.Phi, joined, first, second)
        };
        IOperand slot = new MemoryOperand(joined, null, 0x50);
        if (shape == "move") slot = new MemoryOperand(first, null, 0x50);
        if (shape == "direct_handle") slot = new MemoryOperand(firstHandle, null, 0x50);
        if (shape is "slot_phi" or "copy_phi" or "repeated_dag")
        {
            var firstSlot = Local("firstSlot"); var secondSlot = Local("secondSlot"); var slotPhi = Local("slotPhi");
            definitions[firstSlot] = new(3, OpCode.Move, firstSlot, new MemoryOperand(first, null, 0x50));
            definitions[secondSlot] = new(4, OpCode.Move, secondSlot, new MemoryOperand(second, null, 0x50));
            definitions[slotPhi] = new(5, OpCode.Phi, slotPhi, firstSlot, shape == "repeated_dag" ? firstSlot : secondSlot);
            slot = slotPhi;
            if (shape == "copy_phi")
            {
                var copy = Local("copy");
                definitions[copy] = new(6, OpCode.Move, copy, slotPhi);
                slot = copy;
            }
        }

        Assert.That(InterfaceDispatchRecovery.ImmediateOperand(definitions, slot), Is.EqualTo((long)method.Definition!.slot));
        Assert.That(InterfaceDispatchRecovery.ChaseCopies(definitions, joined), Is.SameAs(definitions[joined]),
            "Equal slots do not make different generic MethodInfo handles interchangeable.");
    }

    [TestCase("unknown_handle")]
    [TestCase("different_handle")]
    [TestCase("self_cycle_handle")]
    [TestCase("mutual_cycle_handle")]
    [TestCase("unsupported_handle")]
    [TestCase("unknown_slot")]
    [TestCase("different_slot")]
    [TestCase("self_cycle_slot")]
    [TestCase("mutual_cycle_slot")]
    public void SlotProofRejectsUnknownConflictingAndCyclicDefinitions(string shape)
    {
        var method = SlottedMethod();
        var handle = Handle(method.MakeGenericInstanceMethod(_app.SystemTypes.SystemInt32Type));
        var first = Local("first", handle); var second = Local("second");
        var joined = Local("joined", handle);
        var definitions = new Dictionary<LocalVariable, Instruction>
        {
            [first] = new(0, OpCode.Move, first, handle),
            [joined] = new(1, OpCode.Phi, joined, first, second)
        };
        IOperand slot = new MemoryOperand(joined, null, 0x50);
        if (shape == "different_handle") definitions[second] = new(2, OpCode.Move, second, Handle(SlottedMethod(1)));
        if (shape == "self_cycle_handle") definitions[second] = new(2, OpCode.Move, second, joined);
        if (shape == "mutual_cycle_handle")
        {
            var other = Local("other");
            definitions[second] = new(2, OpCode.Move, second, other);
            definitions[other] = new(3, OpCode.Move, other, second);
        }
        if (shape == "unsupported_handle") definitions[joined] = new(1, OpCode.Add, joined, first, new Immediate(1));
        if (shape.EndsWith("_slot", StringComparison.Ordinal))
        {
            var known = Local("known"); var unknown = Local("unknown"); var result = Local("result");
            definitions[known] = new(3, OpCode.Move, known, new Immediate(method.Definition!.slot));
            definitions[result] = new(4, OpCode.Phi, result, known, unknown);
            slot = result;
            if (shape == "different_slot") definitions[unknown] = new(5, OpCode.Move, unknown, new Immediate(method.Definition.slot + 1));
            if (shape == "self_cycle_slot") definitions[unknown] = new(5, OpCode.Move, unknown, unknown);
            if (shape == "mutual_cycle_slot")
            {
                var other = Local("other");
                definitions[unknown] = new(5, OpCode.Move, unknown, other);
                definitions[other] = new(6, OpCode.Move, other, unknown);
            }
        }

        Assert.That(InterfaceDispatchRecovery.ImmediateOperand(definitions, slot), Is.Null);
    }
}
