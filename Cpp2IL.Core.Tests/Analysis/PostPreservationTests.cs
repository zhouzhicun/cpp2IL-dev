using System;
using System.IO;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Builder;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.PostProcessing;
namespace Cpp2IL.Core.Tests.Analysis;
public class PostPreservationTests
{
    [Test]
    public void ExistingZeroStackHeaderIsPreservedRatherThanSilentlyRecomputed()
    {
        var compiled=PostSourceTests.Compiler().Compile("public static class C {public static int Run()=>1;}","HeaderFixture").Assembly!;
        var initial=ModuleDefinition.FromBytes(compiled);var method=initial.GetAllTypes().SelectMany(t=>t.Methods).Single(m=>m.Name=="Run");
        method.CilMethodBody!.InitializeLocals=true;method.CilMethodBody.MaxStack=0;method.CilMethodBody.ComputeMaxStackOnBuild=false;
        using var original=new MemoryStream();initial.Write(original,new ManagedPEImageBuilder(MetadataBuilderFlags.PreserveAll));
        var reloaded=ModuleDefinition.FromBytes(original.ToArray());PreservationAudit.FreezeUnchangedHeaders(reloaded,[]);
        using var output=new MemoryStream();reloaded.Write(output,new ManagedPEImageBuilder(MetadataBuilderFlags.PreserveAll));
        Assert.DoesNotThrow(()=>PreservationAudit.Verify(original.ToArray(),output.ToArray(),[]));
    }
    [TestCase(false)] [TestCase(true)]
    public void OnlyApprovedMethodBodyMayChange(bool approve)
    {
        var original=PostSourceTests.Compiler().Compile("public static class C {public static int Run()=>1;public static int Stay()=>2;}","AuditFixture").Assembly!;
        var module=ModuleDefinition.FromBytes(original);
        var method=module.GetAllTypes().SelectMany(t=>t.Methods).Single(m=>m.Name=="Run");
        var token=method.MetadataToken.ToInt32();
        method.CilMethodBody!.Instructions[0].OpCode=CilOpCodes.Ldc_I4_3;
        using var stream=new MemoryStream();module.Write(stream,new ManagedPEImageBuilder(MetadataBuilderFlags.PreserveAll));
        if(approve) Assert.DoesNotThrow(()=>PreservationAudit.Verify(original,stream.ToArray(),[token]));
        else Assert.Throws<InvalidDataException>(()=>PreservationAudit.Verify(original,stream.ToArray(),[]));
    }
}
