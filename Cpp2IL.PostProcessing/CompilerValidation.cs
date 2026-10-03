using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
namespace Cpp2IL.PostProcessing;
public sealed record SourceDiagnostic(string Id,string Severity,string Message,int Start,int Length,int Line,int Column);
public sealed record CompilationResult(bool Success,[property: System.Text.Json.Serialization.JsonIgnore] byte[]? Assembly,IReadOnlyList<SourceDiagnostic> Diagnostics);
public sealed class CompilerValidation(IEnumerable<string> references)
{
    private readonly MetadataReference[] _references=references.Distinct().Select(p=>MetadataReference.CreateFromFile(p)).ToArray();
    private static SourceDiagnostic Describe(Diagnostic d)
    {
        var line=d.Location.GetLineSpan().StartLinePosition;var span=d.Location.SourceSpan;
        return new(d.Id,d.Severity.ToString(),d.GetMessage(),span.Start,span.Length,line.Line+1,line.Character+1);
    }
    public static SourceDiagnostic[] SyntaxDiagnostics(string source)=>CSharpSyntaxTree.ParseText(source).GetDiagnostics().Select(Describe).ToArray();
    public CompilationResult Compile(string source,string name)
    {
        var tree=CSharpSyntaxTree.ParseText(source,path:name+".cs");
        var compilation=CSharpCompilation.Create(name,[tree],_references,new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary,
            optimizationLevel:OptimizationLevel.Release,deterministic:true,checkOverflow:false));
        using var bytes=new MemoryStream();var result=compilation.Emit(bytes);
        return new(result.Success,result.Success?bytes.ToArray():null,result.Diagnostics.Select(Describe).ToArray());
    }
}
