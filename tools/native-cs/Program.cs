using Cpp2IL.NativeDiagnostics;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;
using System.Reflection.Metadata.Ecma335;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;

if(args.Length != 4) throw new ArgumentException("Usage: native-cs <DLL> <native-map.tsv> <references> <output directory>");
var dll = Path.GetFullPath(args[0]);
var warnings = new NativeWarnings(dll, args[1]);
var resolver = new UniversalAssemblyResolver(dll, false, null);
resolver.AddSearchDirectory(Path.GetFullPath(args[2]));
using var module = new PEFile(dll);
var decompiler = new CSharpDecompiler(dll, resolver, new DecompilerSettings());
warnings.Install(decompiler);
var output = Path.GetFullPath(args[3]);
Directory.CreateDirectory(output);
// CLR names are case-sensitive; many destination file systems are not. Reserve
// normalized paths and use TypeDef tokens on collisions, never overwrite a type.
var paths = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
var exported = new List<object>();
string Segment(string value)
{
    var result = new string(value.Select(c => char.IsControl(c) || "/\\:*?\"<>|".Contains(c) ? '_' : c).ToArray()).TrimEnd(' ', '.');
    return result.Length == 0 ? "_" : result;
}
foreach(var handle in module.Metadata.TypeDefinitions)
{
    var type = module.Metadata.GetTypeDefinition(handle);
    if(!type.GetDeclaringType().IsNil) continue;
    var name = module.Metadata.GetString(type.Name);
    if(name == "<Module>") continue;
    var ns = module.Metadata.GetString(type.Namespace);
    var code = decompiler.DecompileTypeAsString(new FullTypeName(ns.Length == 0 ? name : ns + "." + name));
    var directory = ns.Length == 0 ? output : Path.Combine(output, Segment(ns));
    Directory.CreateDirectory(directory);
    var token = MetadataTokens.GetToken(handle);
    var stem = Segment(name.Replace('`','_'));
    var path = Path.Combine(directory, stem + ".cs");
    var suffix = 0;
    while (!paths.Add(path.Normalize(NormalizationForm.FormC)) || File.Exists(path))
        path = Path.Combine(directory, stem + "__" + token.ToString("X8") + (suffix++ == 0 ? "" : "_" + suffix) + ".cs");
    using (var stream = new FileStream(path, FileMode.CreateNew, FileAccess.Write))
    using (var writer = new StreamWriter(stream, new UTF8Encoding(false))) writer.Write(code);
    exported.Add(new { token = "0x" + token.ToString("X8"), type = ns.Length == 0 ? name : ns + "." + name,
        path = Path.GetRelativePath(output, path), sha256 = Convert.ToHexString(SHA256.HashData(Encoding.UTF8.GetBytes(code))).ToLowerInvariant() });
}
File.WriteAllText(Path.Combine(output, "export-manifest.json"), JsonSerializer.Serialize(new {
    dll, dll_sha256 = Convert.ToHexString(SHA256.HashData(File.ReadAllBytes(dll))).ToLowerInvariant(),
    top_level_types = exported.Count, files = exported
}, new JsonSerializerOptions { WriteIndented = true }));
Console.WriteLine($"Exported {exported.Count} top-level types with native warning addresses: {output}");
