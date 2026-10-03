using System;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;
using OpCode = Cpp2IL.Core.ISIL.OpCode;
using CilFieldAttributes = AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes;
using CilMethodAttributes = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using CilTypeAttributes = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;

namespace Cpp2IL.Core.Tests.Analysis;

public class InstanceFieldAddressRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private InjectedTypeAnalysisContext Owner(bool value = false) => new(_app.Assemblies.First(), "Independent", "Storage",
        value ? _app.SystemTypes.SystemValueTypeType : _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private FieldAnalysisContext Field(TypeAnalysisContext owner, int offset, TypeAnalysisContext? type = null)
    {
        var field = new InjectedFieldAnalysisContext("cell" + owner.Fields.Count, type ?? _app.SystemTypes.SystemInt32Type, FieldAttributes.Public, owner, offset);
        owner.Fields.Add(field); return field;
    }

    [TestCase("object", 8)] [TestCase("object", 4)]
    [TestCase("struct_address", 8)] [TestCase("struct_ref", 8)] [TestCase("struct_pointer", 8)]
    public void AddressKindAndMetadataSelectTheStorage(string shape, int pointerSize)
    {
        var owner = Owner(shape != "object");
        var offset = owner.IsValueType ? 4 : 2 * pointerSize;
        var field = Field(owner, offset);
        var local = L("source", shape == "struct_ref" ? new ByRefTypeAnalysisContext(owner)
            : shape == "struct_pointer" ? new PointerTypeAnalysisContext(owner) : owner);
        IOperand source = shape == "struct_address" ? new AddressOf(local) : local;
        var result = L("address");
        var instruction = new Instruction(0, OpCode.Add, result, source, new Immediate(offset));
        Assert.That(InstanceFieldAddressRecovery.TryLift(instruction, pointerSize), Is.True);
        Assert.That(((FieldReference)((AddressOf)instruction.Operands[1]).Target).Field, Is.SameAs(field));
        Assert.That(((FieldReference)((AddressOf)instruction.Operands[1]).Target).Local, Is.SameAs(local));
        Assert.That(((ByRefTypeAnalysisContext)result.Type!).ElementType, Is.SameAs(field.FieldType));
        Assert.That(instruction.Sources.Single(), Is.SameAs(instruction.Operands[1]), "the address expression remains a read dependency");
        Assert.That(InstanceFieldAddressRecovery.TryLift(instruction, pointerSize), Is.False, "the pass must settle");
    }

    [Test] public void InheritedFieldKeepsItsDeclaringType()
    {
        var parent = Owner(); var field = Field(parent, 16);
        var derived = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Derived", parent, TypeAttributes.Public);
        Field(derived, 24);
        var instruction = new Instruction(0, OpCode.Add, L("p"), new Immediate(16), L("source", derived));
        Assert.That(InstanceFieldAddressRecovery.TryLift(instruction, 8), Is.True);
        Assert.That(((FieldReference)((AddressOf)instruction.Operands[1]).Target).Field, Is.SameAs(field));
    }

    [Test]
    public void PreindexedAdjacentFieldAddressUsesClosedGenericLayout()
    {
        var definition = Owner();
        definition.GenericParameters.Add(new GenericParameterTypeAnalysisContext("T", 0,
            Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, definition));
        Field(definition, 16); // List<T>._size
        Field(definition, 20); // List<T>._version
        var closed = new GenericInstanceTypeAnalysisContext(definition, [_app.SystemTypes.SystemStringType]);
        var layout = TypeMemoryLayoutIndex.GetOrCreate(_app).GetLayout(closed, 8);
        var size = layout.InstanceFields.Single(f => f.Offset == 16);
        var version = layout.InstanceFields.Single(f => f.Offset == 20);
        var owner = L("list", closed);
        var result = L("address");
        var add = new Instruction(0, OpCode.Add, result,
            new AddressOf(new FieldReference(version.Field, owner, 20)), new Immediate(-4))
            { IntegerArithmeticWidth = 64 };

        Assert.That(InstanceFieldAddressRecovery.TryRebaseFieldAddress(add, 8), Is.True);
        Assert.That(add.OpCode, Is.EqualTo(OpCode.Move));
        var field = (FieldReference)((AddressOf)add.Operands[1]).Target;
        Assert.That(field.Field, Is.SameAs(size.Field));
        Assert.That(field.Local, Is.SameAs(owner));
        Assert.That(field.Offset, Is.EqualTo(16));
        Assert.That(((ByRefTypeAnalysisContext)result.Type!).ElementType, Is.SameAs(size.FieldType));
        Assert.That(InstanceFieldAddressRecovery.TryRebaseFieldAddress(add, 8), Is.False);
    }

    [TestCase(-4, 32)] [TestCase(-5, 64)] [TestCase(-8, 64)]
    public void AdjacentFieldRebaseRejectsWrongNativeWidthAndUnprovedOffsets(int displacement, int width)
    {
        var ownerType = Owner();
        Field(ownerType, 16);
        var version = Field(ownerType, 20);
        var result = L("address");
        var add = new Instruction(0, OpCode.Add, result,
            new AddressOf(new FieldReference(version, L("list", ownerType), 20)), new Immediate(displacement))
            { IntegerArithmeticWidth = width };
        Assert.That(InstanceFieldAddressRecovery.TryRebaseFieldAddress(add, 8), Is.False);
        Assert.That(add.OpCode, Is.EqualTo(OpCode.Add));
    }

    [TestCase("unknown")] [TestCase("ref_class")] [TestCase("pointer_class")] [TestCase("value_without_address")]
    [TestCase("metadata")] [TestCase("static_storage")] [TestCase("array")] [TestCase("header")]
    [TestCase("middle")] [TestCase("negative")] [TestCase("dynamic")] [TestCase("overlap")]
    [TestCase("unknown_offset")] [TestCase("missing")] [TestCase("wrong_result_type")]
    [TestCase("generic")] [TestCase("scalar")]
    public void UnprovedStorageIsNotRewritten(string shape)
    {
        var owner = Owner(shape == "value_without_address");
        Field(owner, 16, _app.SystemTypes.SystemInt64Type);
        if (shape == "overlap") Field(owner, 16);
        if (shape == "unknown_offset") Field(owner, -1);
        TypeAnalysisContext? sourceType = shape switch
        {
            "unknown" => null,
            "ref_class" => new ByRefTypeAnalysisContext(owner),
            "pointer_class" => new PointerTypeAnalysisContext(owner),
            "metadata" => new RuntimeClassTypeAnalysisContext(owner, owner.DeclaringAssembly),
            "static_storage" => new StaticFieldStorageTypeAnalysisContext(owner, owner.DeclaringAssembly),
            "array" => new SzArrayTypeAnalysisContext(owner),
            "generic" => new GenericInstanceTypeAnalysisContext(owner, []),
            "scalar" => new ByRefTypeAnalysisContext(_app.SystemTypes.SystemInt32Type),
            _ => owner,
        };
        var offset = shape switch { "header" => 8, "middle" => 20, "negative" => -1, "missing" => 32, "scalar" => 0, _ => 16 };
        var result = L("p", shape == "wrong_result_type" ? _app.SystemTypes.SystemDoubleType : null);
        var instruction = new Instruction(0, OpCode.Add, result, L("owner", sourceType), shape == "dynamic" ? L("offset") : new Immediate(offset));
        Assert.That(InstanceFieldAddressRecovery.TryLift(instruction, 8), Is.False);
        Assert.That(instruction.OpCode, Is.EqualTo(OpCode.Add));
    }

    [TestCase(false)] [TestCase(true)]
    public void ActualGeneratorPassesOriginalFieldToAtomicCompareExchange(bool erasedView)
    {
        var assembly = new AssemblyDefinition("FieldAddress" + Guid.NewGuid().ToString("N"), new Version(1, 0));
        var module = new ModuleDefinition("fields.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var factory = module.CorLibTypeFactory;
        var core = ModuleDefinition.FromFile(typeof(object).Assembly.Location);
        var objectType = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "System", "Object", null, TypeAttributes.Public);
        var stringType = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "System", "String", objectType, TypeAttributes.Public);
        objectType.PutExtraData("AsmResolverType", core.TopLevelTypes.Single(t => t.FullName == "System.Object"));
        stringType.PutExtraData("AsmResolverType", core.TopLevelTypes.Single(t => t.FullName == "System.String"));
        var owner = Owner();
        var definition = new TypeDefinition(owner.Namespace, owner.Name, CilTypeAttributes.Public | CilTypeAttributes.Class) { BaseType = factory.Object.Type };
        module.TopLevelTypes.Add(definition); owner.PutExtraData("AsmResolverType", definition);
        var field = Field(owner, 16, stringType);
        var fieldDef = new FieldDefinition(field.Name, CilFieldAttributes.Public, new FieldSignature(factory.String));
        definition.Fields.Add(fieldDef); field.PutExtraData("AsmResolverField", fieldDef);
        var atomic = owner.InjectMethodContext("Exchange", objectType, MethodAttributes.Static,
            new ByRefTypeAnalysisContext(objectType), objectType, objectType);
        var atomicDef = new MethodDefinition("Exchange", CilMethodAttributes.Static,
            MethodSignature.CreateStatic(factory.Object, [new ByReferenceTypeSignature(factory.Object), factory.Object, factory.Object]));
        definition.Methods.Add(atomicDef); atomic.PutExtraData("AsmResolverMethod", atomicDef);
        atomicDef.CilMethodBody = new CilMethodBody();
        var ai = atomicDef.CilMethodBody.Instructions;
        ai.Add(CilOpCodes.Ldarg_0); ai.Add(CilOpCodes.Ldarg_1); ai.Add(CilOpCodes.Ldarg_2);
        ai.Add(CilOpCodes.Call, module.DefaultImporter.ImportMethod(typeof(System.Threading.Interlocked).GetMethod("CompareExchange", [typeof(object).MakeByRefType(), typeof(object), typeof(object)])!));
        ai.Add(CilOpCodes.Ret);
        var caller = owner.InjectMethodContext("Update", objectType, MethodAttributes.Public | MethodAttributes.Static,
            owner, objectType, objectType);
        var callerDef = new MethodDefinition("Update", CilMethodAttributes.Public | CilMethodAttributes.Static,
            MethodSignature.CreateStatic(factory.Object, [definition.ToTypeSignature(), factory.Object, factory.Object]));
        definition.Methods.Add(callerDef);
        var source = L("source", owner); var next = L("next", objectType); var expected = L("expected", objectType);
        var pointer = L("address", erasedView ? new ByRefTypeAnalysisContext(objectType) : null);
        var captured = L("captured", owner);
        var result = L("result", objectType);
        callerDef.ParameterDefinitions.Add(new ParameterDefinition(1, source.Name, 0));
        callerDef.ParameterDefinitions.Add(new ParameterDefinition(2, next.Name, 0));
        callerDef.ParameterDefinitions.Add(new ParameterDefinition(3, expected.Name, 0));
        var add = new Instruction(1, OpCode.Add, pointer, captured, new Immediate(16));
        Assert.That(InstanceFieldAddressRecovery.TryLift(add, 8), Is.True);
        caller.ControlFlowGraph = new ISILControlFlowGraph([new(0, OpCode.Move, captured, source), add,
            new(2, OpCode.Move, source, new Immediate(0)),
            new(3, OpCode.Call, atomic, result, pointer, next, expected), new(4, OpCode.Return, result)]);
        caller.Locals = [source, next, expected, captured, pointer, result]; caller.ParameterLocals = [source, next, expected]; caller.AnalysisWarnings = [];
        Simplifier.Simplify(caller);
        IlGenerator.GenerateIl(caller, callerDef);
        // This harness executes the emitted body directly, with a computed CLR max-stack header.
        callerDef.CilMethodBody!.ComputeMaxStackOnBuild = true;
        foreach (var local in callerDef.CilMethodBody!.LocalVariables)
            local.VariableType = module.DefaultImporter.ImportTypeSignature(local.VariableType);
        Assert.That(callerDef.CilMethodBody!.Instructions.Count(i => i.OpCode == CilOpCodes.Ldflda), Is.EqualTo(1));
        Assert.That(callerDef.CilMethodBody.Instructions.Any(i => i.OpCode == CilOpCodes.Add), Is.False);
        using var stream = new MemoryStream(); module.Write(stream);
        var loaded = Assembly.Load(stream.ToArray()).GetType(owner.FullName)!;
        var instance = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(loaded);
        var runtimeField = loaded.GetField(field.Name)!; var update = loaded.GetMethod("Update")!;
        for (var n = 0; n < 3000; n++)
        {
            var old = new string('a', n % 29 + 1); var replacement = new string('b', n % 31 + 1);
            runtimeField.SetValue(instance, old);
            Assert.That(update.Invoke(null, [instance, replacement, new string('a', old.Length)]), Is.SameAs(old));
            Assert.That(runtimeField.GetValue(instance), Is.SameAs(old), "equal strings with different identity must not exchange");
            Assert.That(update.Invoke(null, [instance, replacement, old]), Is.SameAs(old));
            Assert.That(runtimeField.GetValue(instance), Is.SameAs(replacement), "the original object field must change");
            Assert.That(update.Invoke(null, [instance, null, replacement]), Is.SameAs(replacement));
            Assert.That(runtimeField.GetValue(instance), Is.Null);
        }
    }
}
