using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;
namespace Cpp2IL.PostProcessing;

public static class NativeMethodBinding
{
    public static void BindTypes(ApplicationAnalysisContext app,IEnumerable<ModuleDefinition> modules)
    {
        var lookup=modules.ToDictionary(m=>m.Assembly!.Name!.ToString());
        foreach(var assembly in app.Assemblies)
        {
            if(!lookup.TryGetValue(assembly.CleanAssemblyName,out var module))continue;
            var types=module.GetAllTypes().ToDictionary(t=>t.FullName.Replace('/','+'));
            foreach(var type in assembly.Types)
                if(types.TryGetValue(type.FullName.Replace('/','+'),out var definition))type.PutExtraData("AsmResolverType",definition);
        }
    }
    public static void Verify(MethodDefinition target,MethodAnalysisContext native)
    {
        var returnType=native.ReturnType.ToTypeSignature();
        var parameters=native.Parameters.Select(p=>p.ParameterType.ToTypeSignature());
        var expected=native.IsStatic?MethodSignature.CreateStatic(returnType,native.GenericParameters.Count,parameters)
            :MethodSignature.CreateInstance(returnType,native.GenericParameters.Count,parameters);
        VerifySignature(target,expected,native.Name,native.DeclaringType!.FullName);
    }
    public static void VerifySignature(MethodDefinition target,MethodSignature expected,string name,string owner)
    {
        if(target.Name!=name||target.DeclaringType!.FullName.Replace('/','+')!=owner.Replace('/','+')
            ||target.IsStatic==expected.HasThis||!new SignatureComparer().Equals(target.Signature,expected))
            throw new InvalidDataException("Managed/native method identity mismatch: "+target.FullName);
    }
}
