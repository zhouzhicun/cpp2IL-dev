using System.Security.Cryptography;
using System.Text.Json;
using System.Text.Json.Serialization;
using AssetRipper.Primitives;
using Cpp2IL.Core;
using Cpp2IL.Core.Analysis.HighLevel;
using Cpp2IL.Core.Analysis.Unity;
using Cpp2IL.Core.Model.Contexts;

public static class SemanticAudit
{
    public static readonly JsonSerializerOptions Json = new() { WriteIndented=true, NumberHandling=JsonNumberHandling.AllowNamedFloatingPointLiterals, Converters={new JsonStringEnumConverter()} };
    public static string Hash(string path)=>Convert.ToHexString(SHA256.HashData(File.ReadAllBytes(path))).ToLowerInvariant();
    public static void Save(string path, object value)=>File.WriteAllText(path,JsonSerializer.Serialize(value,Json));
    public static void Run(string output, Action<HighLevelMethod,string>? consume=null)
    {
        Directory.CreateDirectory(output);
        var input=Path.GetFullPath("android_tower.defense.ant.conquer.games/v1.45/binary");
        var binary=Path.Combine(input,"libil2cpp.so"); var metadata=Path.Combine(input,"global-metadata.decrypted.dat");
        Cpp2IlApi.Init();
        Cpp2IlApi.InitializeLibCpp2Il(binary,metadata,new UnityVersion(2021,3,56,UnityVersionType.Final,2));
        var app=Cpp2IlApi.CurrentAppContext!;
        _=app.GetOrCreateKeyFunctionAddresses(); IlGenerator.InjectHelpersType(app);
        var map=UnityMemberMap.GetOrCreate(app);
        var mappings=app.AllTypes.Where(UnityMemberMap.IsUnityType).ToArray();
        Save(Path.Combine(output,"unity-fields.json"),mappings.Select(t=>new {type=t.FullName,assembly=t.DeclaringAssembly.CleanAssemblyName,
            fields=map.Fields(t).Select(f=>new {name=f.Layout.Field.Name,type=f.Layout.FieldType.FullName,offset=f.Layout.Offset,size=f.Layout.Size,
                f.IsStatic,f.StorageKind})}));
        Save(Path.Combine(output,"unity-accessors.json"),map.Accessors.Select(a=>new {type=a.Property.DeclaringType.FullName,property=a.Property.Name,
            method=a.Method.FullNameWithSignature,ea=$"0x{a.Method.UnderlyingPointer:X}",a.IsWrite,a.Status,
            proof=a.FieldProof is {} p ? new {field=p.Field.Name,p.Offset,p.Width,evidence=p.EvidenceAddresses.Select(e=>$"0x{e:X}")} : null}));
        string[] names=["UnityEngine.Rect","UnityEngine.Color","UnityEngine.Vector2","UnityEngine.Vector3","ConsoleSearchCtrl","DynamicScrollView","ChildTaskOffNetStrategy"];
        var types=app.AllTypes.Where(t=>names.Contains(t.FullName)||names.Contains(t.Name.Split('`')[0])).ToArray();
        var rows=new List<object>(); int analyzed=0,failed=0,unsupported=0;
        foreach(var method in types.SelectMany(t=>t.Methods).Where(m=>m.UnderlyingPointer!=0&&!m.IsAbstract))
        {
            string stem=$"{method.UnderlyingPointer:X}-{rows.Count}";
            try
            {
                method.EnsureRawBytes(); method.Analyze();
                var body=HighLevelBuilder.Build(method);
                Save(Path.Combine(output,stem+".high.json"),new {method=method.FullNameWithSignature,entry=body.EntryBlock,
                    locals=body.Locals.Select(l=>new {l.Id,l.Name,type=l.Type?.FullName,l.ParameterIndex,l.IsThis}),body.Diagnostics,
                    blocks=body.Blocks.Select(b=>new {b.Id,b.Successors,statements=b.Statements.Select(s=>new {s.Kind,s.Evidence,s.Effects,s.BranchTarget,target=Value(s.Target),value=Value(s.Value)})})});
                consume?.Invoke(body,stem);
                analyzed++; if(body.Diagnostics.Count!=0)unsupported++;
                rows.Add(new {stem,method=method.FullNameWithSignature,type=method.DeclaringType!.FullName,ea=$"0x{method.UnderlyingPointer:X}",diagnostics=body.Diagnostics.Count});
            }
            catch(Exception e){failed++;rows.Add(new {stem,method=method.FullNameWithSignature,error=e.ToString()});}
        }
        Save(Path.Combine(output,"methods.json"),rows);
        Save(Path.Combine(output,"manifest.json"),new {binary,binary_sha256=Hash(binary),metadata_sha256=Hash(metadata),core_sha256=Hash(typeof(Cpp2IlApi).Assembly.Location),
            selected_types=types.Select(t=>t.FullName),unity_types=mappings.Length,fields=mappings.Sum(t=>map.Fields(t).Count),
            accessors=map.Accessors.Count,proven_accessors=map.Accessors.Count(a=>a.FieldProof!=null),attempted=rows.Count,analyzed,failed,unsupported});
        Console.WriteLine($"Semantic audit: {rows.Count} attempted, {analyzed} snapshots, {failed} failures, {unsupported} with diagnostics; {map.Accessors.Count(a=>a.FieldProof!=null)} proven accessors.");
    }
    private static object? Value(HighValue? v)=>v==null?null:new {v.Kind,type=v.Type?.FullName,v.Effects,local=v.Local?.Id,v.Integer,v.Floating,v.Text,
        field=v.Field?.DeclaringType.FullName+"::"+v.Field?.Name,method=v.Method?.FullNameWithSignature,accessor=v.Accessor?.Property.Name,
        v.Operation,args=v.Arguments.Select(Value).ToArray()};
}
