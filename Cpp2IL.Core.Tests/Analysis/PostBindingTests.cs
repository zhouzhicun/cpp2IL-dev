using System.IO;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.PostProcessing;
namespace Cpp2IL.Core.Tests.Analysis;
public class PostBindingTests
{
    [TestCase("parameter")][TestCase("byref")][TestCase("return")][TestCase("static")][TestCase("generic")]
    public void SameNameCannotBindToADifferentNativeSignature(string mismatch)
    {
        var module=new ModuleDefinition("Fixture");var type=new TypeDefinition("Tests","Owner",0);module.TopLevelTypes.Add(type);
        var target=new MethodDefinition("Run",AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static,MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32,[module.CorLibTypeFactory.Int32]));type.Methods.Add(target);
        NativeMethodBinding.VerifySignature(target,target.Signature!,"Run","Tests.Owner");
        var expected=mismatch switch {
            "parameter"=>MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32,[module.CorLibTypeFactory.String]),
            "byref"=>MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32,[module.CorLibTypeFactory.Int32.MakeByReferenceType()]),
            "return"=>MethodSignature.CreateStatic(module.CorLibTypeFactory.Int64,[module.CorLibTypeFactory.Int32]),
            "static"=>MethodSignature.CreateInstance(module.CorLibTypeFactory.Int32,[module.CorLibTypeFactory.Int32]),
            _=>MethodSignature.CreateStatic(module.CorLibTypeFactory.Int32,1,[module.CorLibTypeFactory.Int32])};
        Assert.Throws<InvalidDataException>(()=>NativeMethodBinding.VerifySignature(target,expected,"Run","Tests.Owner"));
    }
}
