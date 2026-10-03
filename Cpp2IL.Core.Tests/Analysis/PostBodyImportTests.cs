using System;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using Cpp2IL.PostProcessing;
namespace Cpp2IL.Core.Tests.Analysis;
public class PostBodyImportTests
{
    private static ModuleDefinition Module(string source)
    {
        var r=PostSourceTests.Compiler().Compile(source,"Fixture"+Guid.NewGuid().ToString("N"));
        Assert.That(r.Success,Is.True,string.Join("\n",r.Diagnostics));return ModuleDefinition.FromBytes(r.Assembly!);
    }
    private static MethodDefinition Run(ModuleDefinition m)=>m.GetAllTypes().SelectMany(t=>t.Methods).Single(m=>m.Name=="Run");
    private static Assembly Load(ModuleDefinition m){using var stream=new MemoryStream();m.Write(stream);return Assembly.Load(stream.ToArray());}
    [Test]
    public void ImportedBranchesRefWritesAndCatchFinallyExecuteCorrectly()
    {
        var target=Module("public static class Target { public static int Run(ref int x,int mode) {return 0;} }");
        var donor=Module("using System; public static class Donor { public static int Run(ref int x,int mode) { try {switch(mode){case 0:x+=1;return x;case 1:throw new InvalidOperationException();case 2:x+=4;break;case 3:x+=8;break;case 4:x+=16;break;default:x+=32;break;}return x;}catch(InvalidOperationException){x+=100;return -7;}finally{x+=10;} } }");
        var to=Run(target);var from=Run(donor);to.CilMethodBody=MethodBodyImporter.Clone(to,from);
        Assert.That(to.CilMethodBody.ExceptionHandlers.Count,Is.EqualTo(from.CilMethodBody!.ExceptionHandlers.Count));
        var method=Load(target).GetType("Target")!.GetMethod("Run")!;
        object?[] args=[1,0];Assert.That(method.Invoke(null,args),Is.EqualTo(2));Assert.That(args[0],Is.EqualTo(12));
        args=[1,1];Assert.That(method.Invoke(null,args),Is.EqualTo(-7));Assert.That(args[0],Is.EqualTo(111));
        args=[3,2];Assert.That(method.Invoke(null,args),Is.EqualTo(7));Assert.That(args[0],Is.EqualTo(17));
    }
    [Test]
    public void EquivalentMethodGenericContextPreservesIdentity()
    {
        var t=Module("public static class Target { public static T Run<T>(T x) where T:class {return null;} }");
        var d=Module("public static class Donor { public static T Run<T>(T x) where T:class {return x;} }");
        Run(t).CilMethodBody=MethodBodyImporter.Clone(Run(t),Run(d));
        var value=new object();Assert.That(Load(t).GetType("Target")!.GetMethod("Run")!.MakeGenericMethod(typeof(object)).Invoke(null,[value]),Is.SameAs(value));
    }
    [Test]
    public void ExternalConstructorAndMethodReferencesSurviveImport()
    {
        var t=Module("public static class Target {public static int Run(){return 0;}}");
        var d=Module("public static class Donor {public static int Run(){return new System.InvalidOperationException(\"abc\").Message.Length;}}");
        Run(t).CilMethodBody=MethodBodyImporter.Clone(Run(t),Run(d));
        Assert.That(Load(t).GetType("Target")!.GetMethod("Run")!.Invoke(null,[]),Is.EqualTo(3));
    }
    [TestCase("signature")][TestCase("helper")][TestCase("constraints")][TestCase("type_generic")]
    public void UnsupportedImportLeavesTheOriginalBodyUntouched(string kind)
    {
        var target="public static class Target {public static int Run(int x){return 8;}}";
        var donor=kind=="signature"?"public static class Donor {public static int Run(ref int x){return x;}}":"public static class Donor {private static int Help()=>9;public static int Run(int x)=>Help();}";
        if(kind=="constraints") {target="public static class Target {public static T Run<T>(T x) where T:class{return x;}}";donor="public static class Donor {public static T Run<T>(T x) where T:struct{return x;}}";}
        if(kind=="type_generic") {target="public class Target<T> {public static T Run(T x)=>x;}";donor="public class Donor<T> {public static T Run(T x)=>x;}";}
        var t=Run(Module(target));var d=Run(Module(donor));var old=t.CilMethodBody;
        Assert.Throws<NotSupportedException>(()=>MethodBodyImporter.Clone(t,d));Assert.That(t.CilMethodBody,Is.SameAs(old));
    }
    [Test]
    public void TargetLocalFieldReferenceIsMappedBackToExistingDefinition()
    {
        var compiled=PostSourceTests.Compiler().Compile("public static class Target {public static int Value;public static int Run()=>0;}","LocalFields"+Guid.NewGuid().ToString("N"));
        var path=Path.Combine(Path.GetTempPath(),Guid.NewGuid()+".dll");File.WriteAllBytes(path,compiled.Assembly!);
        try
        {
            var refs=((string)AppContext.GetData("TRUSTED_PLATFORM_ASSEMBLIES")!).Split(Path.PathSeparator).Append(path);
            var donor=new CompilerValidation(refs).Compile("public static class Donor {public static int Run(){Target.Value=7;return Target.Value;}}","LocalFieldDonor");
            Assert.That(donor.Success,Is.True,string.Join("\n",donor.Diagnostics));
            var target=ModuleDefinition.FromBytes(compiled.Assembly!);Run(target).CilMethodBody=MethodBodyImporter.Clone(Run(target),Run(ModuleDefinition.FromBytes(donor.Assembly!)));
            var type=Load(target).GetType("Target")!;
            Assert.That(type.GetMethod("Run")!.Invoke(null,[]),Is.EqualTo(7));Assert.That(type.GetField("Value")!.GetValue(null),Is.EqualTo(7));
        }
        finally {File.Delete(path);}
    }
}
