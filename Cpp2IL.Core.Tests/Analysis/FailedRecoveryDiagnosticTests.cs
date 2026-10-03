using System;
using System.IO;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.OutputFormats;
using AType = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;
using AMethod = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using AField = AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes;

namespace Cpp2IL.Core.Tests.Analysis;

public class FailedRecoveryDiagnosticTests
{
    [TestCase(false)] [TestCase(true)]
    public void FailureRetainsDiagnosticAndThrowWithoutAnInventedInstructionOffset(bool returnsValue)
    {
        var module = new ModuleDefinition("failure.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        var type = new TypeDefinition("Cpp2ILInjected", "Cpp2ILHelpers", AType.Public | AType.Abstract | AType.Sealed, module.CorLibTypeFactory.Object.Type);
        module.TopLevelTypes.Add(type);
        var saved = new FieldDefinition("LastDiagnostic", AField.Public | AField.Static, new FieldSignature(module.CorLibTypeFactory.String));
        type.Fields.Add(saved);
        var note = new MethodDefinition("NoteDecompilerIssue", AMethod.Public | AMethod.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [module.CorLibTypeFactory.String]));
        type.Methods.Add(note); note.CilMethodBody = new();
        note.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); note.CilMethodBody.Instructions.Add(CilOpCodes.Stsfld, saved); note.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = new MethodDefinition("Run", AMethod.Public | AMethod.Static,
            MethodSignature.CreateStatic(returnsValue ? module.CorLibTypeFactory.Int32 : module.CorLibTypeFactory.Void));
        type.Methods.Add(run);
        AsmResolverDllOutputFormatIlRecovery.FillFailedMethodBody(run, 0x123456, "unresolved test region");
        var assembly = new AssemblyDefinition("FailedRecovery" + Guid.NewGuid().ToString("N"), new Version(1, 0)); assembly.Modules.Add(module);
        using var bytes = new MemoryStream(); module.Write(bytes);
        var runtimeType = Assembly.Load(bytes.ToArray()).GetType(IlGenerator.HelpersFullName)!;
        Assert.That(() => runtimeType.GetMethod("Run")!.Invoke(null, []), Throws.TargetInvocationException.With.InnerException.Message.EqualTo("unresolved test region"));
        Assert.That(runtimeType.GetField("LastDiagnostic")!.GetValue(null), Is.EqualTo("method entry: 0x123456 => CIL recovery failed: unresolved test region"));
    }
}
