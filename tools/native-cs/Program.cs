using Cpp2IL.NativeDiagnostics;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;

if(args.Length != 4) throw new ArgumentException("Usage: native-cs <DLL> <native-map.tsv> <references> <output directory>");
var dll = Path.GetFullPath(args[0]);
var warnings = new NativeWarnings(dll, args[1]);
var resolver = new UniversalAssemblyResolver(dll, false, null);
resolver.AddSearchDirectory(Path.GetFullPath(args[2]));
using var module = new PEFile(dll);
var decompiler = new CSharpDecompiler(dll, resolver, new DecompilerSettings());
warnings.Install(decompiler);
foreach(var handle in module.Metadata.TypeDefinitions)
{
    var type = module.Metadata.GetTypeDefinition(handle);
    if(!type.GetDeclaringType().IsNil) continue;
    var name = module.Metadata.GetString(type.Name);
    if(name == "<Module>") continue;
    var ns = module.Metadata.GetString(type.Namespace);
    var code = decompiler.DecompileTypeAsString(new FullTypeName(ns.Length == 0 ? name : ns + "." + name));
    var directory = Path.Combine(args[3], ns);
    Directory.CreateDirectory(directory);
    File.WriteAllText(Path.Combine(directory, name.Replace('`','_') + ".cs"), code);
}
Console.WriteLine("Exported C# with native warning addresses: " + args[3]);
