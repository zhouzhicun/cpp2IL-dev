using System;
using System.IO;
using System.Linq;
using System.Reflection;
using Cpp2IL.PostProcessing;
namespace Cpp2IL.Core.Tests.Analysis;
public class PostSourceTests
{
    internal static CompilerValidation Compiler()=>new(((string)AppContext.GetData("TRUSTED_PLATFORM_ASSEMBLIES")!).Split(Path.PathSeparator));
    [Test]
    public void InvalidCastDiagnosticPreservesTheExactSourceSpan()
    {
        var s="public struct Report { public long A,B,C; } public static class Donor { public static Report Run() { return (Report)(nint)0; } }";
        var r=Compiler().Compile(s,"Diagnostics");Assert.That(r.Success,Is.False);
        var d=r.Diagnostics.Single(d=>d.Id=="CS0030");Assert.That(d.Length,Is.GreaterThan(0));Assert.That(s.Substring(d.Start,d.Length),Does.Contain("Report"));
    }
    [Test]
    public void ProvenAstRepairCompilesAndReturnsAZeroStruct()
    {
        var s=MethodSource.Wrap("public static Report Create() { //IL_0005: Expected O, but got I\n return (Report)(nint)0; }","Fixture");
        Assert.That(s,Does.Contain("Expected O, but got I"));
        var p=new ZeroReturnProof("arm64.complete-zero-indirect-return.v1",0x1000,0x100c,"Fixture.Report",24,"1F7D00A91F0900F9C0035FD6");
        var fixedSource=MethodSource.RepairZeroReturn(s,p)+"\nnamespace Fixture { public struct Report { public long A,B,C; } }";
        var r=Compiler().Compile(fixedSource,"Repaired");Assert.That(r.Success,Is.True,string.Join("\n",r.Diagnostics));
        var asm=Assembly.Load(r.Assembly!);var value=asm.GetType("Fixture.PostRepairDonor")!.GetMethod("RepairTarget")!.Invoke(null,[]);
        Assert.That(value!.GetType().GetFields().All(f=>(long)f.GetValue(value)! == 0),Is.True);
    }
    [Test]
    public void IlspyUsingAndStandaloneMethodCanBeWrapped()
    {
        var source="using System;\npublic static IntPtr Create() { return default(IntPtr); }";
        var wrapped=MethodSource.Wrap(source,"Fixture");
        Assert.That(Compiler().Compile(wrapped,"Standalone").Success,Is.True);
        Assert.That(wrapped,Does.Contain("using System;"));
    }
    [Test]
    public void BadCastWithoutNativeProofIsNeverDefaulted()
    {
        Assert.Throws<NotSupportedException>(()=>MethodSource.RepairZeroReturn("public class C {}",null));
    }
    [Test]
    public void SyntaxOnlyValidationDoesNotPretendToResolveInstanceContext()
    {
        var source=MethodSource.SyntaxWrapper("using X; public Foo Get(){return this.field;}");
        Assert.That(CompilerValidation.SyntaxDiagnostics(source),Is.Empty);
        Assert.That(CompilerValidation.SyntaxDiagnostics(MethodSource.SyntaxWrapper("public void Run(){ int x = ; }")),Is.Not.Empty);
    }
}
