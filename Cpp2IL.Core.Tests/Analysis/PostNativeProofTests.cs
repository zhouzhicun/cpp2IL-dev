using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.PostProcessing;
namespace Cpp2IL.Core.Tests.Analysis;
public class PostNativeProofTests
{
    private ApplicationAnalysisContext _app=null!;
    [OneTimeSetUp] public void Load()=>_app=TestGameLoader.LoadSimple2019Game();
    private (MethodAnalysisContext Method,TypeMemoryLayout Layout) Context()
    {
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Tests","Return24"+Guid.NewGuid().ToString("N"),_app.SystemTypes.SystemValueTypeType,TypeAttributes.Public|TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("A",_app.SystemTypes.SystemUInt64Type,FieldAttributes.Public);
        owner.InjectFieldContext("B",_app.SystemTypes.SystemUInt64Type,FieldAttributes.Public);
        owner.InjectFieldContext("C",_app.SystemTypes.SystemUInt64Type,FieldAttributes.Public);
        var type=new GenericInstanceTypeAnalysisContext(owner,[]);
        return (owner.InjectMethodContext("Default",type,MethodAttributes.Public|MethodAttributes.Static),TypeMemoryLayoutIndex.GetOrCreate(_app).GetLayout(type,8));
    }
    [Test]
    public void CompleteIndirectReturnZeroingHasAWholeFunctionProof()
    {
        var c=Context();var p=NativeProof.ZeroReturn(c.Method,c.Layout,Convert.FromHexString("1F7D00A91F0900F9C0035FD6"),0x1000);
        Assert.That(p,Is.Not.Null);Assert.That(p!.Size,Is.EqualTo(24));Assert.That(p.End,Is.EqualTo(0x100CUL));
    }
    [TestCase("1F7D00A9C0035FD6")]
    [TestCase("1F7D00A91F0D00F9C0035FD6")]
    [TestCase("007D00A91F0900F9C0035FD6")]
    [TestCase("1F7D00A91F0900F900000094C0035FD6")]
    [TestCase("1F7D00A91F0900F900005FD6")]
    [TestCase("0068610E1F7D00A91F0900F9C0035FD6")]
    public void PartialOutsideNonzeroExtraCallAndNonstandardReturnAreRejected(string hex)
    {
        var c=Context();Assert.That(NativeProof.ZeroReturn(c.Method,c.Layout,Convert.FromHexString(hex),0x1000),Is.Null);
    }
    [TestCase(false)][TestCase(true)]
    public void IncompleteExceptionEvidenceRejectsRepairEvenWithoutLsda(bool landingPad)
    {
        var c=Context();c.Method.NativeUnwindInfo=new(0,0x1000,0x100c,0,
            landingPad?[new(0x1000,0x1004,0x1008,0)]:[],landingPad?null:"LSDA incomplete");
        Assert.That(NativeProof.ZeroReturn(c.Method,c.Layout,Convert.FromHexString("1F7D00A91F0900F9C0035FD6"),0x1000),Is.Null);
    }
}
