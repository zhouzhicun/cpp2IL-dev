using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using static Microsoft.CodeAnalysis.CSharp.SyntaxFactory;
namespace Cpp2IL.PostProcessing;
public static class MethodSource
{
    public static string SyntaxWrapper(string ilspySource)
    {
        var parsed=ParseCompilationUnit(ilspySource);
        var text=parsed.RemoveNodes(parsed.Usings,SyntaxRemoveOptions.KeepNoTrivia)!.ToFullString();
        return string.Concat(parsed.Usings.Select(u=>u.ToFullString()))+"\nclass PostSyntaxContext {\n"+text+"\n}";
    }
    public static string Wrap(string ilspySource,string ns)
    {
        var parsed=ParseCompilationUnit(ilspySource);
        var methods=parsed.DescendantNodes().OfType<MethodDeclarationSyntax>().ToArray();
        // ILSpy emits usings followed by a standalone method. At compilation-unit
        // scope Roslyn treats this as a local function, so parse it in member context.
        var memberText=parsed.RemoveNodes(parsed.Usings,SyntaxRemoveOptions.KeepNoTrivia)!.ToFullString();
        if(methods.Length==0&&ParseMemberDeclaration(memberText) is MethodDeclarationSyntax standalone)methods=[standalone];
        if(methods.Length!=1||methods[0].Body==null||!methods[0].Modifiers.Any(SyntaxKind.StaticKeyword)
            ||methods[0].TypeParameterList!=null||methods[0].ExplicitInterfaceSpecifier!=null)throw new NotSupportedException("Wrapper currently requires one static, nongeneric method body");
        var method=methods[0].WithIdentifier(Identifier("RepairTarget")).WithModifiers(TokenList(Token(SyntaxKind.PublicKeyword),Token(SyntaxKind.StaticKeyword)));
        MemberDeclarationSyntax owner=ClassDeclaration("PostRepairDonor").AddModifiers(Token(SyntaxKind.PublicKeyword),Token(SyntaxKind.StaticKeyword)).AddMembers(method);
        if(ns.Length!=0)owner=NamespaceDeclaration(ParseName(ns)).AddMembers(owner);
        var usings=parsed.Usings;
        if(!usings.Any(u=>u.Name?.ToString()=="System"))usings=usings.Add(UsingDirective(ParseName("System")));
        return CompilationUnit().WithUsings(usings).AddMembers(owner).NormalizeWhitespace().ToFullString();
    }
    public static string RepairZeroReturn(string source,ZeroReturnProof? proof)
    {
        if(proof==null)throw new NotSupportedException("No proven repair");
        var root=ParseCompilationUnit(source);var method=root.DescendantNodes().OfType<MethodDeclarationSyntax>().Single();
        if(method.ParameterList.Parameters.Count!=0||method.TypeParameterList!=null||!method.Modifiers.Any(SyntaxKind.StaticKeyword))throw new NotSupportedException("Proof requires a static parameterless method");
        var result=method.WithBody(Block(ReturnStatement(DefaultExpression(ParseTypeName("global::"+proof.ReturnType.Replace('/', '.').Replace('+','.'))))));
        return root.ReplaceNode(method,result).NormalizeWhitespace().ToFullString();
    }
}
