using System;
using System.Collections;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;
using AType = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;
using AMethod = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;

namespace Cpp2IL.Core.Tests.Analysis;

public class GenericAllocationExecutionTests
{
    [Test]
    public void OpenCallerTypeConstructsUsableListsOfDifferentRuntimeTypes()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var module = new ModuleDefinition("generic-allocation.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var core = ModuleDefinition.FromFile(typeof(List<>).Assembly.Location);
        var voidType = new InjectedTypeAnalysisContext(app.Assemblies.First(), "System", "Void", app.SystemTypes.SystemValueTypeType, TypeAttributes.Public);
        voidType.PutExtraData("AsmResolverType", core.TopLevelTypes.Single(t => t.FullName == "System.Void"));
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Factory`1", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var parameter = new GenericParameterTypeAnalysisContext("T", 0, LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, owner);
        owner.GenericParameters.Add(parameter);
        var container = new TypeDefinition("Generated", "Factory`1", AType.Public, module.CorLibTypeFactory.Object.Type);
        container.GenericParameters.Add(new GenericParameter("T")); module.TopLevelTypes.Add(container); owner.PutExtraData("AsmResolverType", container);
        var list = new InjectedTypeAnalysisContext(app.Assemblies.First(), "System.Collections.Generic", "List`1", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        list.GenericParameters.Add(new("TItem", 0, LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, list));
        var runtimeList = core.TopLevelTypes.Single(t => t.FullName == "System.Collections.Generic.List`1");
        list.PutExtraData("AsmResolverType", runtimeList);
        var ctor = list.InjectMethodContext(".ctor", app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName);
        ctor.PutExtraData("AsmResolverMethod", runtimeList.Methods.Single(m => m.Name == ".ctor" && m.Signature!.ParameterTypes.Count == 0));
        var instance = new GenericInstanceTypeAnalysisContext(list, [parameter]);
        var constructed = new ConcreteGenericMethodAnalysisContext(ctor, [parameter], []);
        var context = owner.InjectMethodContext("Make", instance, MethodAttributes.Public | MethodAttributes.Static);
        var value = new LocalVariable("value", new Register(null, "VALUE"), instance);
        var allocation = new Instruction(0, OpCode.Newobj, value, new RuntimeClassTypeAnalysisContext(instance, owner.DeclaringAssembly));
        context.ControlFlowGraph = new([allocation, new(1, OpCode.CallVoid, constructed, value), new(2, OpCode.Return, value)]);
        context.Locals = [value]; context.ParameterLocals = []; context.AnalysisWarnings = [];
        Assert.That(ObjectConstructionRecovery.Run(context), Is.True);
        Assert.That(allocation.OpCode, Is.EqualTo(OpCode.ConstructObject));
        // Only the synthetic declaration is mapped to the host CLR for emission;
        // analysis above uses the application's canonical void identity.
        ctor.ReturnType = voidType;
        var method = new MethodDefinition("Make", AMethod.Public | AMethod.Static, MethodSignature.CreateStatic(instance.ToTypeSignature()));
        container.Methods.Add(method); IlGenerator.GenerateIl(context, method);
        Assert.That(context.AnalysisWarnings, Is.Empty); method.CilMethodBody!.ComputeMaxStackOnBuild = true;
        foreach (var local in method.CilMethodBody.LocalVariables) local.VariableType = module.DefaultImporter.ImportTypeSignature(local.VariableType);
        foreach (var instruction in method.CilMethodBody.Instructions)
        {
            if (instruction.Operand is IMethodDescriptor called) instruction.Operand = module.DefaultImporter.ImportMethod(called);
            else if (instruction.Operand is ITypeDefOrRef type) instruction.Operand = module.DefaultImporter.ImportType(type);
        }
        method.Signature = module.DefaultImporter.ImportMethodSignature(method.Signature!);
        var assembly = new AssemblyDefinition("GenericAllocation" + Guid.NewGuid().ToString("N"), new Version(1, 0)); assembly.Modules.Add(module);
        using var stream = new MemoryStream(); module.Write(stream);
        var factory = Assembly.Load(stream.ToArray()).GetType("Generated.Factory`1")!;
        foreach (var type in new[] { typeof(int), typeof(string), typeof(Guid) })
        {
            var run = factory.MakeGenericType(type).GetMethod("Make")!;
            var first = (IList)run.Invoke(null, null)!; var second = (IList)run.Invoke(null, null)!;
            Assert.That(first.GetType(), Is.EqualTo(typeof(List<>).MakeGenericType(type)));
            Assert.That(first.Count, Is.Zero); Assert.That(first, Is.Not.SameAs(second));
            object input = type == typeof(int) ? 123456789 : type == typeof(string) ? "generic constructor" : Guid.NewGuid();
            first.Add(input); Assert.That(first[0], Is.EqualTo(input)); Assert.That(second.Count, Is.Zero);
        }
    }
}
