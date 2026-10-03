using System;
using System.IO;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;
using ReflectionAttributes = System.Reflection.MethodAttributes;

namespace Cpp2IL.Core.Tests.Analysis;

public class TypeHandleEmissionTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private TypeAnalysisContext Handle => _app.AllTypes.First(t => t.FullName == "System.RuntimeTypeHandle");

    private (InjectedTypeAnalysisContext Context, TypeDefinition Definition) Type(ModuleDefinition module, string name)
    {
        var context = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", name, _app.SystemTypes.SystemObjectType, System.Reflection.TypeAttributes.Public);
        var definition = new TypeDefinition("Independent", name, TypeAttributes.Public | TypeAttributes.Class) { BaseType = module.CorLibTypeFactory.Object.Type };
        module.TopLevelTypes.Add(definition);
        context.PutExtraData("AsmResolverType", definition);
        return (context, definition);
    }

    private static void Body(InjectedMethodAnalysisContext context, params Instruction[] instructions)
    {
        context.ControlFlowGraph = new ISILControlFlowGraph(instructions.ToList());
        context.Locals = []; context.ParameterLocals = []; context.AnalysisWarnings = [];
    }

    [TestCase("plain", false)] [TestCase("plain", true)]
    [TestCase("array", false)] [TestCase("array", true)]
    [TestCase("closed", false)] [TestCase("closed", true)]
    [TestCase("type_parameter", false)] [TestCase("type_parameter", true)]
    [TestCase("method_parameter", false)] [TestCase("method_parameter", true)]
    public void ActualGeneratorReturnsCorrectRuntimeIdentity(string shape, bool nativeClass)
    {
        var assembly = new AssemblyDefinition("TypeTokens" + Guid.NewGuid().ToString("N"), new Version(1, 0));
        var module = new ModuleDefinition("tokens.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var (payload, _) = Type(module, "Payload");
        var (owner, ownerDef) = Type(module, shape == "type_parameter" ? "Carrier`1" : "Carrier");
        var context = owner.InjectMethodContext("ReadHandle", Handle, ReflectionAttributes.Public | ReflectionAttributes.Static);
        var signature = MethodSignature.CreateStatic(module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true));
        var method = new MethodDefinition("ReadHandle", MethodAttributes.Public | MethodAttributes.Static, signature);
        ownerDef.Methods.Add(method);
        TypeAnalysisContext represented = payload;
        if (shape == "array") represented = new SzArrayTypeAnalysisContext(payload);
        if (shape == "closed")
        {
            var (box, boxDef) = Type(module, "Box`1");
            boxDef.GenericParameters.Add(new GenericParameter("V", 0));
            box.GenericParameters.Add(new("V", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, 0, box));
            represented = new GenericInstanceTypeAnalysisContext(box, [payload]);
        }
        if (shape == "type_parameter")
        {
            ownerDef.GenericParameters.Add(new GenericParameter("V", 0));
            var parameter = new GenericParameterTypeAnalysisContext("V", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, 0, owner);
            owner.GenericParameters.Add(parameter); represented = parameter;
        }
        if (shape == "method_parameter")
        {
            method.GenericParameters.Add(new GenericParameter("V", 0));
            signature.IsGeneric = true;
            signature.GenericParameterCount = 1;
            var parameter = new GenericParameterTypeAnalysisContext("V", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, 0, context);
            context.GenericParameters.Add(parameter); represented = parameter;
        }
        IOperand operand = nativeClass ? new RuntimeClassTypeAnalysisContext(represented, _app.Assemblies.First()) : represented;
        Body(context, new Instruction(0, OpCode.Return, operand));
        IlGenerator.GenerateIl(context, method);
        Assert.That(method.CilMethodBody!.Instructions.Count(i => i.OpCode == CilOpCodes.Ldtoken), Is.EqualTo(1));
        Assert.That(method.CilMethodBody.Instructions.Any(i => i.OpCode == CilOpCodes.Call), Is.False, "a handle consumer must not receive a System.Type object");
        using var stream = new MemoryStream(); module.Write(stream);
        var loaded = System.Reflection.Assembly.Load(stream.ToArray());
        foreach (var genericValue in new[] { typeof(string), typeof(long), typeof(Guid), typeof(int[]) })
        {
            var runtimeOwner = loaded.GetType(owner.FullName)!;
            if (shape == "type_parameter") runtimeOwner = runtimeOwner.MakeGenericType(genericValue);
            var runtimeMethod = runtimeOwner.GetMethod("ReadHandle")!;
            if (shape == "method_parameter") runtimeMethod = runtimeMethod.MakeGenericMethod(genericValue);
            var handle = (RuntimeTypeHandle)runtimeMethod.Invoke(null, null)!;
            var expected = shape switch
            {
                "type_parameter" or "method_parameter" => genericValue,
                "array" => loaded.GetType("Independent.Payload")!.MakeArrayType(),
                "closed" => loaded.GetType("Independent.Box`1")!.MakeGenericType(loaded.GetType("Independent.Payload")!),
                _ => loaded.GetType("Independent.Payload")!,
            };
            Assert.That(System.Type.GetTypeFromHandle(handle), Is.SameAs(expected));
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void AnyKnownManagedHandleParameterReceivesAToken(bool nativeClass)
    {
        var module = new ModuleDefinition("consumer.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var (owner, ownerDef) = Type(module, "Consumer");
        var caller = owner.InjectMethodContext("Caller", _app.SystemTypes.SystemVoidType, ReflectionAttributes.Static);
        var target = owner.InjectMethodContext("UnrelatedName", _app.SystemTypes.SystemVoidType, ReflectionAttributes.Static, Handle);
        var method = new MethodDefinition("Caller", MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        ownerDef.Methods.Add(method);
        var callee = new MethodDefinition("UnrelatedName", MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "RuntimeTypeHandle").ToTypeSignature(true)]));
        ownerDef.Methods.Add(callee); target.PutExtraData("AsmResolverMethod", callee);
        IOperand operand = nativeClass ? new RuntimeClassTypeAnalysisContext(owner, _app.Assemblies.First()) : owner;
        Body(caller, new(0, OpCode.CallVoid, target, operand), new(1, OpCode.Return));
        IlGenerator.GenerateIl(caller, method);
        Assert.That(method.CilMethodBody!.Instructions.Count(i => i.OpCode == CilOpCodes.Ldtoken), Is.EqualTo(1));
        Assert.That(method.CilMethodBody.Instructions.Count(i => i.OpCode == CilOpCodes.Call), Is.EqualTo(1));
    }

    [TestCase("object_consumer")] [TestCase("native_consumer")] [TestCase("no_consumer")]
    [TestCase("local_bound")] [TestCase("unknown_type")] [TestCase("raw_integer")]
    [TestCase("rgctx")] [TestCase("static_storage")]
    public void UnprovedExactTypeOrWrongConsumerIsNotATypeToken(string shape)
    {
        var type = _app.SystemTypes.SystemObjectType;
        IOperand operand = new RuntimeClassTypeAnalysisContext(type, type.DeclaringAssembly);
        if (shape == "local_bound") operand = new LocalVariable("dynamic", new Register(null, "X0"), (TypeAnalysisContext)operand);
        if (shape == "unknown_type") operand = new RuntimeClassTypeAnalysisContext(null!, type.DeclaringAssembly);
        if (shape == "raw_integer") operand = new Immediate(0x123456);
        if (shape == "rgctx") operand = new RgctxTableTypeAnalysisContext(type, type.DeclaringAssembly);
        if (shape == "static_storage") operand = new StaticFieldStorageTypeAnalysisContext(type, type.DeclaringAssembly);
        var consumer = shape == "object_consumer" ? type : shape == "native_consumer" ? _app.SystemTypes.SystemIntPtrType : shape == "no_consumer" ? null : Handle;
        var il = new CilMethodBody().Instructions;
        Assert.That(TypeHandleEmission.TryEmit(operand, consumer, il), Is.False);
        Assert.That(il.Count, Is.Zero);
    }
}
