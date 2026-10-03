using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Security.Cryptography;
using System.Text.Json;
using System.Text.RegularExpressions;
using AssetRipper.Primitives;
using Cpp2IL.Core;
using Cpp2IL.Core.Model.Contexts;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;

Cpp2IlApi.Init();
Cpp2IlApi.InitializeLibCpp2Il(Path.GetFullPath("android_tower.defense.ant.conquer.games/v1.45/binary/libil2cpp.so"),
    Path.GetFullPath("android_tower.defense.ant.conquer.games/v1.45/binary/global-metadata.decrypted.dat"),new UnityVersion(2021,3,56,UnityVersionType.Final,2));
var app=Cpp2IlApi.CurrentAppContext!;
var names=new[]{"GFRunning","Assembly-CSharp","DebugSystem","DebugSystem.RuntimeInspector","GFHanldMono","__Generated"};
var jsonOptions=new JsonSerializerOptions{WriteIndented=true};
var warningPattern=new Regex(@"\bIL_[0-9a-fA-F]+: ([^\r\n]*)",RegexOptions.Compiled);
foreach(var rootArgument in args)
{
    var root=Path.GetFullPath(rootArgument);
    var outDir=Path.Combine(root,"reports/method-success");Directory.CreateDirectory(outDir);
    var summaries=new List<object>();var all=new List<Row>();
    File.WriteAllText(Path.Combine(outDir,"status.json"),"{\"status\":\"running\"}");
    foreach(var assembly in names)
    {
        var path=Path.Combine(root,"dll",assembly+".dll");
        using var stream=File.OpenRead(path);using var pe=new PEReader(stream);var reader=pe.GetMetadataReader();
        string TypeName(TypeDefinitionHandle h)
        {
            var t=reader.GetTypeDefinition(h);var parent=t.GetDeclaringType();var ns=reader.GetString(t.Namespace);var name=reader.GetString(t.Name);
            return parent.IsNil?(ns.Length==0?name:ns+"."+name):TypeName(parent)+"+"+name;
        }
        var nativeTypes=app.Assemblies.Single(a=>a.CleanAssemblyName==assembly).Types.ToDictionary(t=>t.FullName);
        var decompiler=new CSharpDecompiler(path,new DecompilerSettings());
        var rows=new List<Row>();var clock=System.Diagnostics.Stopwatch.StartNew();
        foreach(var th in reader.TypeDefinitions)
        {
            if(!nativeTypes.TryGetValue(TypeName(th),out var type))continue; // injected helpers are not game methods
            var handles=reader.GetTypeDefinition(th).GetMethods().ToArray();
            if(handles.Length!=type.Methods.Count)throw new Exception("Method count mismatch: "+type.FullName);
            for(var i=0;i<handles.Length;i++)
            {
                var handle=handles[i];var md=reader.GetMethodDefinition(handle);var native=type.Methods[i];
                if(reader.GetString(md.Name)!=native.Name)throw new Exception("Method order mismatch: "+type.FullName);
                var row=new Row{assembly=assembly,type=type.FullName,name=native.Name,signature=native.FullNameWithSignature,
                    token=MetadataTokens.GetToken(handle),native_va=native.UnderlyingPointer};rows.Add(row);
                if(md.RelativeVirtualAddress==0){row.excluded="no_managed_body";continue;}
                if(native.UnderlyingPointer==0)row.excluded="no_native_address";
                else
                {
                    native.EnsureRawBytes();row.native_size=native.RawBytes.Length;
                    if(row.native_size==0)row.excluded="empty_native_range";
                    else if(MethodAnalysisContext.MaxMethodSizeBytes!=-1&&row.native_size>MethodAnalysisContext.MaxMethodSizeBytes)row.excluded="oversized_skipped";
                }
                try
                {
                    // Independent MethodDef decompilation also inspects bodies hidden by whole-type
                    // async/iterator/property transforms. Never infer success merely from absence in a file.
                    var tree=decompiler.Decompile(handle);
                    row.warnings=tree.Descendants.OfType<Comment>().SelectMany(c=>warningPattern.Matches(c.Content).Select(m=>m.Groups[1].Value)).ToArray();
                    row.note_calls=tree.Descendants.OfType<InvocationExpression>().Count(c=>
                        c.Target is MemberReferenceExpression {MemberName:"NoteDecompilerIssue"} target
                        && target.Target.ToString().EndsWith("Cpp2ILHelpers",StringComparison.Ordinal));
                    row.clean_by_user_rule=row.warnings.Length==0&&row.note_calls==0;
                }
                catch(Exception e){row.error=e.ToString();row.clean_by_user_rule=false;}
                if(rows.Count%2000==0)Console.WriteLine($"{Path.GetFileName(root)} {assembly}: inspected {rows.Count} methods ({clock.Elapsed.TotalSeconds:F1}s)");
            }
        }
        all.AddRange(rows);
        var eligible=rows.Where(r=>r.excluded==null).ToArray();var success=eligible.Count(r=>r.clean_by_user_rule);
        var summary=new{assembly,total_method_definitions=rows.Count,eligible_methods=eligible.Length,successful_methods=success,
            failed_methods=eligible.Length-success,success_percent=eligible.Length==0?0:Math.Round(100.0*success/eligible.Length,4),
            warning_only=eligible.Count(r=>r.warnings.Length>0&&r.note_calls==0),note_only=eligible.Count(r=>r.warnings.Length==0&&r.note_calls>0),
            warnings_and_note=eligible.Count(r=>r.warnings.Length>0&&r.note_calls>0),inspection_errors=eligible.Count(r=>r.error!=null),
            excluded=rows.Where(r=>r.excluded!=null).GroupBy(r=>r.excluded!).ToDictionary(g=>g.Key,g=>g.Count()),
            all_body_methods_clean_by_user_rule=rows.Count(r=>r.excluded!="no_managed_body"&&r.clean_by_user_rule),
            all_body_methods=rows.Count(r=>r.excluded!="no_managed_body"),
            dll_sha256=Convert.ToHexString(SHA256.HashData(File.ReadAllBytes(path))).ToLowerInvariant(),seconds=clock.Elapsed.TotalSeconds};
        summaries.Add(summary);
        File.WriteAllText(Path.Combine(outDir,assembly+".json"),JsonSerializer.Serialize(rows,jsonOptions));
        File.WriteAllText(Path.Combine(outDir,"assemblies.json"),JsonSerializer.Serialize(summaries,jsonOptions));
        Console.WriteLine(JsonSerializer.Serialize(summary));
    }
    var eAll=all.Where(r=>r.excluded==null).ToArray();
    File.WriteAllText(Path.Combine(outDir,"summary.json"),JsonSerializer.Serialize(new{
        criterion="Each MethodDef independently decompiled with ILSpy 10.1.1.8388; zero IL warnings and zero Cpp2ILHelpers.NoteDecompilerIssue invocations",
        denominator="Game methods with managed body, native address and nonempty native range, not skipped for size; constructors, accessors and compiler-generated MethodDefs included; injected helpers excluded",
        eligible_methods=eAll.Length,successful_methods=eAll.Count(r=>r.clean_by_user_rule),failed_methods=eAll.Count(r=>!r.clean_by_user_rule),
        success_percent=Math.Round(100.0*eAll.Count(r=>r.clean_by_user_rule)/eAll.Length,4),
        warning_only=eAll.Count(r=>r.warnings.Length>0&&r.note_calls==0),note_only=eAll.Count(r=>r.warnings.Length==0&&r.note_calls>0),
        warnings_and_note=eAll.Count(r=>r.warnings.Length>0&&r.note_calls>0),inspection_errors=eAll.Count(r=>r.error!=null),
        excluded=all.Where(r=>r.excluded!=null).GroupBy(r=>r.excluded!).ToDictionary(g=>g.Key,g=>g.Count()),
        total_method_definitions=all.Count,all_body_methods=all.Count(r=>r.excluded!="no_managed_body"),
        all_body_methods_clean_by_user_rule=all.Count(r=>r.excluded!="no_managed_body"&&r.clean_by_user_rule)
    },jsonOptions));
    File.WriteAllText(Path.Combine(outDir,"status.json"),"{\"status\":\"complete\"}");
}

sealed class Row
{
    public string assembly{get;set;}="";public string type{get;set;}="";public string name{get;set;}="";public string signature{get;set;}="";
    public int token{get;set;}public ulong native_va{get;set;}public int native_size{get;set;}
    public string? excluded{get;set;}public string[] warnings{get;set;}=[];public int note_calls{get;set;}
    public bool clean_by_user_rule{get;set;}public string? error{get;set;}
}
