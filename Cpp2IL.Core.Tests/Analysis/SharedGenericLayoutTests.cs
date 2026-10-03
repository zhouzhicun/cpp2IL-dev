using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class SharedGenericLayoutTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private sealed class NativeMethod(TypeAnalysisContext owner, TypeAnalysisContext result)
        : InjectedMethodAnalysisContext(owner, "Read", result, MethodAttributes.Public, [])
    {
        public override ulong UnderlyingPointer => 0xFFFFFFFF00001234;
    }

    [TestCase("reference"), TestCase("value"), TestCase("static"), TestCase("method_parameter"),
     TestCase("absent"), TestCase("conflict"), TestCase("other_method"), TestCase("other_owner"),
     TestCase("partial_read"), TestCase("marker"), TestCase("inherited"), TestCase("same_layout")]
    public void DirectFieldUsesOnlyTheCurrentNativeBodyLayout(string evidence)
    {
        var assembly = _app.Assemblies.First();
        var owner = new InjectedTypeAnalysisContext(assembly, "SharedLayout", "Cell" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, owner);
        owner.GenericParameters.Add(parameter);
        var value = owner.InjectFieldContext("Value", parameter, FieldAttributes.Public | (evidence == "static" ? FieldAttributes.Static : 0));
        TypeAnalysisContext methodOwner = owner;
        if (evidence is "method_parameter" or "other_owner")
            methodOwner = new InjectedTypeAnalysisContext(assembly, "SharedLayout", "Factory" + Guid.NewGuid().ToString("N"),
                _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        if (evidence == "inherited")
        {
            var derived = new InjectedTypeAnalysisContext(assembly, "SharedLayout", "Derived" + Guid.NewGuid().ToString("N"),
                _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
            var derivedParameter = new GenericParameterTypeAnalysisContext("U", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, derived);
            derived.GenericParameters.Add(derivedParameter);
            derived.BaseType = new GenericInstanceTypeAnalysisContext(owner, [derivedParameter]);
            methodOwner = derived;
        }
        var method = new NativeMethod(methodOwner, _app.SystemTypes.SystemVoidType);
        TypeAnalysisContext fieldOwner = methodOwner;
        TypeAnalysisContext managedParameter = methodOwner.GenericParameters.FirstOrDefault() ?? parameter;
        if (evidence is "method_parameter" or "other_owner")
        {
            var mvar = new GenericParameterTypeAnalysisContext("M", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, method);
            method.GenericParameters.Add(mvar);
            managedParameter = evidence == "other_owner" ? parameter : mvar;
            fieldOwner = new GenericInstanceTypeAnalysisContext(owner, [managedParameter]);
        }
        var nativeArgument = evidence == "value" ? _app.SystemTypes.SystemInt32Type : _app.SystemTypes.SystemObjectType;
        if (evidence == "marker")
            nativeArgument = new InjectedTypeAnalysisContext(assembly, "Unity.IL2CPP.Metadata", "__Il2CppFullySharedGenericType",
                _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var baseMethod = evidence == "other_method" ? new NativeMethod(methodOwner, _app.SystemTypes.SystemVoidType) : method;
        var candidate = new ConcreteGenericMethodAnalysisContext(baseMethod,
            methodOwner.GenericParameters.Count == 0 ? [] : [nativeArgument], method.GenericParameters.Count == 0 ? [] : [nativeArgument]);
        _app.MethodsByAddress[method.UnderlyingPointer] = evidence == "absent" ? [method] : [method, candidate];
        if (evidence is "conflict" or "same_layout")
            _app.MethodsByAddress[method.UnderlyingPointer].Add(new ConcreteGenericMethodAnalysisContext(method,
                [evidence == "conflict" ? _app.SystemTypes.SystemInt32Type : _app.SystemTypes.SystemStringType], []));
        try
        {
            var expected = evidence is "reference" or "value" or "static" or "method_parameter" or "inherited" or "same_layout";
            var offset = evidence == "static" ? 0 : 2 * _app.Binary.PointerSizeBytes;
            var width = evidence is "value" or "partial_read" ? 4 : _app.Binary.PointerSizeBytes;
            var field = SharedGenericFieldLayout.DirectField(method, fieldOwner, offset, _app.Binary.PointerSizeBytes, evidence == "static", width);
            Assert.That(field != null, Is.EqualTo(expected));
            if (field != null)
            {
                Assert.That(field.Name, Is.EqualTo(value.Name));
                Assert.That(field.FieldType, Is.SameAs(managedParameter));
                Assert.That(SharedGenericFieldLayout.DirectField(method, fieldOwner, offset, _app.Binary.PointerSizeBytes, evidence == "static", width), Is.SameAs(field));
            }
            var global = TypeMemoryLayoutIndex.GetOrCreate(_app).GetLayout(owner);
            Assert.That((evidence == "static" ? global.StaticFields : global.InstanceFields).Single().Size, Is.Null);
        }
        finally { _app.MethodsByAddress.Remove(method.UnderlyingPointer); }
    }

    [TestCase("shared"), TestCase("absent"), TestCase("conflict"), TestCase("other_method"), TestCase("return_value"), TestCase("opaque")]
    public void NativeSharingSuppliesOffsetsWithoutReplacingTheManagedTypeParameter(string evidence)
    {
        InjectedTypeAnalysisContext Type(string name) => new(_app.Assemblies.First(), "SharedLayout",
            name + Guid.NewGuid().ToString("N"), _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        GenericParameterTypeAnalysisContext Parameter(InjectedTypeAnalysisContext type)
        {
            var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, type);
            type.GenericParameters.Add(parameter);
            return parameter;
        }
        var inner = Type("Inner"); var innerParameter = Parameter(inner);
        inner.InjectFieldContext("List", _app.SystemTypes.SystemObjectType, FieldAttributes.Public);
        inner.InjectFieldContext("Node", _app.SystemTypes.SystemObjectType, FieldAttributes.Public);
        inner.InjectFieldContext("Version", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        inner.InjectFieldContext("Current", innerParameter, FieldAttributes.Public);
        inner.InjectFieldContext("Index", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        var outer = Type("Outer"); var parameter = Parameter(outer);
        var openInner = new GenericInstanceTypeAnalysisContext(inner, [parameter]);
        outer.InjectFieldContext("Enumerator", openInner, FieldAttributes.Public);
        if (evidence == "opaque") outer.Fields[0].FieldType = parameter;
        var methodOwner = outer;
        if (evidence == "return_value") { methodOwner = Type("Factory"); parameter = Parameter(methodOwner); }
        var method = new NativeMethod(methodOwner, parameter);
        var owner = new GenericInstanceTypeAnalysisContext(outer, [parameter]);
        var receiver = new LocalVariable("this", new Register(null, "X0"), new ByRefTypeAnalysisContext(owner)) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "X1"));
        var read = new Instruction(0, OpCode.Move, result, new MemoryOperand(receiver, addend: 24)) { MemoryAccessSize = 8 };
        method.ControlFlowGraph = new([read, new(1, OpCode.Return, result)]);
        method.Locals = [receiver, result]; method.ParameterLocals = [receiver]; method.AnalysisWarnings = [];
        var baseMethod = evidence == "other_method" ? new NativeMethod(outer, parameter) : method;
        TypeAnalysisContext argument = evidence == "opaque" ? new GenericInstanceTypeAnalysisContext(inner, [_app.SystemTypes.SystemObjectType]) : _app.SystemTypes.SystemObjectType;
        _app.MethodsByAddress[method.UnderlyingPointer] = evidence == "absent" ? [method] :
            [method, new ConcreteGenericMethodAnalysisContext(baseMethod, [argument], [])];
        if (evidence == "conflict")
            _app.MethodsByAddress[method.UnderlyingPointer].Add(new ConcreteGenericMethodAnalysisContext(method, [_app.SystemTypes.SystemInt32Type], []));
        try
        {
            MetadataResolver.ResolveFieldOffsets(method);
            if (evidence is "shared" or "return_value")
            {
                Assert.That(read.Operands[1], Is.TypeOf<FieldReference>());
                var field = ((FieldReference)read.Operands[1]).Field;
                Assert.That(field.Name, Is.EqualTo("Current"));
                Assert.That(field.FieldType, Is.SameAs(parameter));
                Assert.That(((GenericInstanceTypeAnalysisContext)field.DeclaringType).GenericArguments.Single(), Is.SameAs(parameter));
            }
            else Assert.That(read.Operands[1], Is.TypeOf<MemoryOperand>());
            // Evidence is method-scoped: it must not turn an unconstrained T into an object in the shared index.
            Assert.That(TypeMemoryLayoutIndex.GetOrCreate(_app).GetLayout(openInner).InstanceFields.Single(f => f.Field.Name == "Current").Offset, Is.Null);
        }
        finally { _app.MethodsByAddress.Remove(method.UnderlyingPointer); }
    }
}
