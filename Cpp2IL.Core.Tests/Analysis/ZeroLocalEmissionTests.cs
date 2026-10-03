using System;
using System.IO;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;

namespace Cpp2IL.Core.Tests.Analysis;

public class ZeroLocalEmissionTests
{
    [Test]
    public void ZeroStoreResetsAnObjectFallbackLocalOnClr()
    {
        var assembly = new AssemblyDefinition("ZeroTest" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("ZeroTest.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Zero", TypeAttributes.Public | TypeAttributes.Class)
        { BaseType = module.CorLibTypeFactory.Object.ToTypeDefOrRef() };
        module.TopLevelTypes.Add(owner);
        var method = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Object));
        owner.Methods.Add(method);
        method.CilMethodBody = new CilMethodBody();
        var local = new CilLocalVariable(module.CorLibTypeFactory.Object);
        method.CilMethodBody.LocalVariables.Add(local);
        var il = method.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldstr, "old value"); il.Add(CilOpCodes.Stloc, local);
        ZeroLocalEmission.Emit(il, local);
        il.Add(CilOpCodes.Ldloc, local); il.Add(CilOpCodes.Ret);
        using var stream = new MemoryStream(); module.Write(stream);
        var run = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Tests.Zero")!.GetMethod("Run")!.CreateDelegate<Func<object?>>();
        Assert.That(run(), Is.Null);
    }
}
