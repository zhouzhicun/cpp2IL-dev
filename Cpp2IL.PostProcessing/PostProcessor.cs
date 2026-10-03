using System.Reflection.Metadata.Ecma335;
using System.Security.Cryptography;
using System.Text.Json;
using System.Text.RegularExpressions;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Builder;
using Cpp2IL.Core;
using Cpp2IL.Core.Analysis.HighLevel;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;

namespace Cpp2IL.PostProcessing;

public static class PostProcessor
{
    public static readonly string[] Assemblies=["GFRunning","Assembly-CSharp","DebugSystem","DebugSystem.RuntimeInspector","GFHanldMono","__Generated"];
    private static readonly JsonSerializerOptions Json=new(){WriteIndented=true,TypeInfoResolver=new System.Text.Json.Serialization.Metadata.DefaultJsonTypeInfoResolver()};
    public static string Hash(string file)=>Convert.ToHexString(SHA256.HashData(File.ReadAllBytes(file))).ToLowerInvariant();
    private static void Save(string file,object value)=>File.WriteAllText(file,JsonSerializer.Serialize(value,Json));
    public static void ValidatePaths(string input,string output)
    {
        input=Path.GetFullPath(input).TrimEnd(Path.DirectorySeparatorChar);output=Path.GetFullPath(output).TrimEnd(Path.DirectorySeparatorChar);
        if(input==output||output.StartsWith(input+Path.DirectorySeparatorChar,StringComparison.Ordinal)||input.StartsWith(output+Path.DirectorySeparatorChar,StringComparison.Ordinal))
            throw new ArgumentException("Input/output directories may not overlap");
    }
    public static string[] ReferenceFiles(string input)
    {
        var runtime=new DirectoryInfo(System.Runtime.InteropServices.RuntimeEnvironment.GetRuntimeDirectory());
        var packs=Path.Combine(runtime.Parent!.Parent!.Parent!.FullName,"packs","Microsoft.NETCore.App.Ref");
        var version=Directory.GetDirectories(packs).OrderByDescending(p=>Version.Parse(Path.GetFileName(p))).First();
        var platform=Directory.GetFiles(Path.Combine(version,"ref","net10.0"),"*.dll");
        return platform.Concat(Directory.GetFiles(input,"*.dll").Where(p=>
        {
            var n=Path.GetFileNameWithoutExtension(p);return n is not ("mscorlib" or "netstandard" or "System")&&!n.StartsWith("System.")&&!n.StartsWith("Microsoft.");
        })).OrderBy(p=>p,StringComparer.Ordinal).ToArray();
    }
    public static void Run(ApplicationAnalysisContext app,string input,string output,bool generatedInCurrentContext=false)
    {
        input=Path.GetFullPath(input);output=Path.GetFullPath(output);ValidatePaths(input,output);
        if(Directory.Exists(output))throw new IOException("Use a new output directory; existing evidence is never overwritten");
        if(app.InstructionSet is not NewArmV8InstructionSet)throw new NotSupportedException("Initial native proof backend requires ARM64");
        foreach(var name in Assemblies)if(!File.Exists(Path.Combine(input,name+".dll")))throw new FileNotFoundException("Missing selected DLL",name);
        Directory.CreateDirectory(output);var sourceDir=Path.Combine(output,"methods");Directory.CreateDirectory(sourceDir);
        Save(Path.Combine(output,"native-inputs.json"),new {
            binary_sha256=Convert.ToHexString(SHA256.HashData(app.Binary.GetRawBinaryContent())).ToLowerInvariant(),
            metadata_path=Cpp2IlApi.RuntimeOptions?.PathToMetadata,
            metadata_sha256=File.Exists(Cpp2IlApi.RuntimeOptions?.PathToMetadata)?Hash(Cpp2IlApi.RuntimeOptions!.PathToMetadata):null,
            unity_version=Cpp2IlApi.RuntimeOptions?.UnityVersion.ToString()});
        var patched=Path.Combine(output,"patched-dll");Directory.CreateDirectory(patched);
        var inputHashes=Directory.GetFiles(input,"*.dll").ToDictionary(p=>Path.GetFileName(p)!,p=>Hash(p));
        foreach(var file in Directory.GetFiles(input,"*.dll"))File.Copy(file,Path.Combine(patched,Path.GetFileName(file)));
        var references=ReferenceFiles(input);Save(Path.Combine(output,"references.json"),references.Select(p=>new {path=p,sha256=Hash(p)}));
        var compiler=new CompilerValidation(references);var rows=new List<MethodResult>();int inspected=0;
        var modules=Directory.GetFiles(input,"*.dll").Select(p=>ModuleDefinition.FromFile(p)).ToArray();
        NativeMethodBinding.BindTypes(app,modules);
        Save(Path.Combine(output,"status.json"),new {status="running",input,output});
        foreach(var name in Assemblies)
        {
            var file=Path.Combine(input,name+".dll");var module=modules.Single(m=>m.Assembly!.Name==name);var decompiler=new CSharpDecompiler(file,new DecompilerSettings());
            var context=app.Assemblies.Single(a=>a.CleanAssemblyName==name);
            var types=context.Types.ToDictionary(t=>t.FullName.Replace('/','+'));
            var changed=new List<(AsmResolver.DotNet.MethodDefinition Method,MethodResult Row)>();
            foreach(var type in module.GetAllTypes())
            {
                if(!types.TryGetValue(type.FullName.Replace('/','+'),out var nativeType))continue;
                if(type.Methods.Count!=nativeType.Methods.Count)throw new InvalidDataException("Metadata method count mismatch: "+type.FullName);
                for(int index=0;index<type.Methods.Count;index++)
                {
                    var method=type.Methods[index];var native=nativeType.Methods[index];
                    if(method.Name!=native.Name)throw new InvalidDataException("Metadata method order mismatch");
                    NativeMethodBinding.Verify(method,native);
                    if(method.CilMethodBody==null||native.UnderlyingPointer==0)continue;
                    native.EnsureRawBytes();if(native.RawBytes.Length==0||native.RawBytes.Length>MethodAnalysisContext.MaxMethodSizeBytes&&MethodAnalysisContext.MaxMethodSizeBytes!=-1)continue;
                    inspected++;
                    var handle=MetadataTokens.MethodDefinitionHandle((int)method.MetadataToken.Rid);
                    var tree=decompiler.Decompile(handle);var (warnings,notes)=Issues(tree);
                    if(warnings.Length==0&&notes==0)continue;
                    var token=method.MetadataToken.ToInt32();var stem=$"{name}-{token:X8}-{native.UnderlyingPointer:X}";
                    var row=new MethodResult{Assembly=name,Token=token,Signature=native.FullNameWithSignature,NativeStart=native.UnderlyingPointer,
                        NativeEnd=native.UnderlyingPointer+(ulong)native.RawBytes.Length,WarningsBefore=warnings,NotesBefore=notes,Stem=stem};rows.Add(row);
                    var text=tree.ToString();File.WriteAllText(Path.Combine(sourceDir,stem+".ilspy.cs"),text);
                    var syntaxSource=MethodSource.SyntaxWrapper(text);File.WriteAllText(Path.Combine(sourceDir,stem+".syntax.cs"),syntaxSource);
                    row.SyntaxDiagnostics=CompilerValidation.SyntaxDiagnostics(syntaxSource);
                    File.WriteAllBytes(Path.Combine(sourceDir,stem+".native.bin"),native.RawBytes.ToArray());
                    File.WriteAllText(Path.Combine(sourceDir,stem+".arm64.txt"),string.Join("\n",Disassembler.Disassemble(native.RawBytes.ToArray(),native.UnderlyingPointer,new Disassembler.Options(true,true,false)).Select(i=>$"0x{i.Address:X}: {i}")));
                    var layout=TypeMemoryLayoutIndex.GetOrCreate(app).GetLayout(native.ReturnType);
                    Save(Path.Combine(sourceDir,stem+".evidence.json"),new {assembly=name,token,signature=native.FullNameWithSignature,row.NativeStart,row.NativeEnd,
                        native_sha256=Convert.ToHexString(SHA256.HashData(native.RawBytes.ToArray())),mapping_precision="method_range; IL offsets are retained separately; no guessed instruction-level mapping",
                        unwind=native.NativeUnwindInfo,unwind_issue=native.NativeUnwindIssue,
                        return_type=native.ReturnType.FullName,parameters=native.Parameters.Select(p=>new {p.Name,type=p.ParameterType.FullName}),
                        return_layout=new {layout.InstanceSize,layout.IsVariableSize,layout.UnknownReasons,fields=layout.InstanceFields.Select(f=>new {name=f.Field.Name,type=f.FieldType.FullName,f.Offset,f.Size})},
                        declaring_fields=nativeType.Fields.Select(f=>new {f.Name,type=f.FieldType.FullName,f.Offset,f.IsStatic}),
                        cil=method.CilMethodBody.Instructions.Select(i=>new {offset=i.Offset,opcode=i.OpCode.ToString(),operand=i.Operand?.ToString()})});
                    try
                    {
                        row.Proof=NativeProof.ZeroReturn(native,layout,native.RawBytes.ToArray(),native.UnderlyingPointer);
                        if(!native.IsStatic||native.GenericParameters.Count!=0||nativeType.GenericParameters.Count!=0)throw new NotSupportedException("Source wrapper: instance/constructor/open generic context not yet supported");
                        var source=MethodSource.Wrap(text,nativeType.Namespace);File.WriteAllText(Path.Combine(sourceDir,stem+".before.cs"),source);
                        row.Before=compiler.Compile(source,"Before_"+token.ToString("X8"));
                        if(row.Proof==null){row.Status="validation_only_no_proof";continue;}
                        if(!generatedInCurrentContext){row.Status="validation_only_unbound_origin";row.Reason="Standalone DLL provenance is not bound to this native input; automatic repair requires same-run generation.";continue;}
                        if(method.CilMethodBody.ExceptionHandlers.Count!=0)throw new NotSupportedException("Existing EH body requires an EH-specific repair proof");
                        var repaired=MethodSource.RepairZeroReturn(source,row.Proof);File.WriteAllText(Path.Combine(sourceDir,stem+".after.cs"),repaired);
                        var result=compiler.Compile(repaired,"Donor_"+token.ToString("X8"));row.After=result;
                        if(!result.Success||result.Diagnostics.Any(d=>d.Severity is "Warning" or "Error"))throw new NotSupportedException("Repaired source did not compile without warnings");
                        File.WriteAllBytes(Path.Combine(sourceDir,stem+".donor.dll"),result.Assembly!);
                        var donor=ModuleDefinition.FromBytes(result.Assembly!);var donorMethod=donor.GetAllTypes().SelectMany(t=>t.Methods).Single(m=>m.Name=="RepairTarget");
                        method.CilMethodBody=MethodBodyImporter.Clone(method,donorMethod);row.Status="candidate";changed.Add((method,row));
                    }
                    catch(NotSupportedException e){row.Status="unsupported";row.Reason=e.Message;}
                }
            }
            if(changed.Count!=0)
            {
                // Staging is isolated from published output. Preserve tokens for diagnostics and MethodDef identity.
                var staging=Path.Combine(output,name+".candidate.dll");
                PreservationAudit.FreezeUnchangedHeaders(module,changed.Select(c=>c.Row.Token).ToArray());
                using(var stream=File.Create(staging))module.Write(stream,new ManagedPEImageBuilder(MetadataBuilderFlags.PreserveAll));
                PreservationAudit.Verify(File.ReadAllBytes(file),File.ReadAllBytes(staging),changed.Select(c=>c.Row.Token).ToArray());
                Save(Path.Combine(output,name+".preservation.json"),new {status="passed",approved_tokens=changed.Select(c=>$"0x{c.Row.Token:X8}"),
                    checks="All original metadata rows (except relocated MethodDef RVA), original heap bytes, and every unapproved method's CIL, locals, max stack and EH regions are unchanged."});
                var resolver=new UniversalAssemblyResolver(staging,false,null);resolver.AddSearchDirectory(input);resolver.AddSearchDirectory(patched);
                var check=new CSharpDecompiler(staging,resolver,new DecompilerSettings());
                var reopened=ModuleDefinition.FromFile(staging);var reopenedMethods=reopened.GetAllTypes().SelectMany(t=>t.Methods).ToDictionary(m=>m.MetadataToken.ToInt32());
                foreach(var entry in changed)
                {
                    var r=entry.Row;var roundtrip=reopenedMethods[r.Token];
                    if(roundtrip.FullName!=entry.Method.FullName)throw new InvalidDataException("Roundtrip changed method identity");
                    var code=check.Decompile(MetadataTokens.MethodDefinitionHandle(r.Token&0xffffff));var (warnings,notes)=Issues(code);
                    r.WarningsAfter=warnings;r.NotesAfter=notes;
                    if(warnings.Length!=0||notes!=0)throw new InvalidDataException("Roundtrip did not eliminate the target diagnostics");
                    File.WriteAllText(Path.Combine(sourceDir,r.Stem+".roundtrip.cs"),code.ToString());r.Status="patched";
                }
                File.Copy(staging,Path.Combine(patched,name+".dll"),true);
            }
            Save(Path.Combine(output,"results.json"),rows);
            Console.WriteLine($"Postprocess {name}: inspected={inspected}, issue methods={rows.Count}, patched={rows.Count(r=>r.Status=="patched")}");
        }
        foreach(var pair in inputHashes)if(Hash(Path.Combine(input,pair.Key!))!=pair.Value)throw new IOException("Input assembly changed during postprocessing");
        Save(Path.Combine(output,"manifest.json"),new {status="complete",input,output,inspected_methods=inspected,issue_methods=rows.Count,
            patched_methods=rows.Count(r=>r.Status=="patched"),syntax_validated=rows.Count,source_validated=rows.Count(r=>r.Before!=null),source_unsupported=rows.Count(r=>r.Before==null),
            input_hashes=inputHashes,output_hashes=Directory.GetFiles(patched,"*.dll").ToDictionary(p=>Path.GetFileName(p)!,p=>Hash(p)),
            core_sha256=Hash(typeof(Cpp2IlApi).Assembly.Location),postprocessor_sha256=Hash(typeof(PostProcessor).Assembly.Location),
            compiler=typeof(Microsoft.CodeAnalysis.CSharp.CSharpCompilation).Assembly.FullName,generated_in_current_context=generatedInCurrentContext,
            note="Roslyn spans refer to saved .syntax.cs/.before.cs/.after.cs wrappers. Only static nongeneric wrappers receive semantic compilation, which lacks original private/inheritance context. Other methods receive syntax validation only. Native mapping is method-level unless a complete native proof is attached. Compilation is not a correctness certificate."});
        Save(Path.Combine(output,"status.json"),new {status="complete"});
    }
    private static (string[] Warnings,int Notes) Issues(SyntaxTree tree)
    {
        var warnings=tree.Descendants.OfType<Comment>().SelectMany(c=>Regex.Matches(c.Content,@"\bIL_[0-9a-fA-F]+: ([^\r\n]*)").Select(m=>m.Groups[1].Value)).ToArray();
        var notes=tree.Descendants.OfType<InvocationExpression>().Count(c=>c.Target is MemberReferenceExpression {MemberName:"NoteDecompilerIssue"} t&&t.Target.ToString().EndsWith("Cpp2ILHelpers",StringComparison.Ordinal));
        return(warnings,notes);
    }
    public sealed class MethodResult
    {
        public string Assembly{get;set;}="";public int Token{get;set;}public string Signature{get;set;}="";public string Stem{get;set;}="";
        public ulong NativeStart{get;set;}public ulong NativeEnd{get;set;}public string Status{get;set;}="unproven";public string? Reason{get;set;}
        public string[] WarningsBefore{get;set;}=[];public int NotesBefore{get;set;}public string[]? WarningsAfter{get;set;}public int? NotesAfter{get;set;}
        public ZeroReturnProof? Proof{get;set;}
        public SourceDiagnostic[] SyntaxDiagnostics{get;set;}=[];
        public CompilationResult? Before{get;set;}public CompilationResult? After{get;set;}
    }
}
