using System.Text;
using System.Text.Json;
using System.Security.Cryptography;
using AsmResolver.DotNet;
using AssetRipper.Primitives;
using AssetRipper.CIL;
using Cpp2IL.Core;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;

var output = Path.GetFullPath(args[0]);
Directory.CreateDirectory(output);
var runId = Guid.NewGuid().ToString("N");
var binaryPath = Path.GetFullPath("android_tower.defense.ant.conquer.games/v1.45/binary/libil2cpp.so");
var metadataPath = Path.GetFullPath("android_tower.defense.ant.conquer.games/v1.45/binary/global-metadata.decrypted.dat");
string Sha(string path) => Convert.ToHexString(SHA256.HashData(File.ReadAllBytes(path))).ToLowerInvariant();
var manifest = new Dictionary<string,object> { ["status"]="running", ["run_id"]=runId };
void SaveManifest() => File.WriteAllText(Path.Combine(output,"manifest.json"),JsonSerializer.Serialize(manifest,new JsonSerializerOptions{WriteIndented=true}));
SaveManifest();
manifest["binary_sha256"]=Sha(binaryPath); manifest["metadata_sha256"]=Sha(metadataPath);
manifest["core_sha256"]=Sha(typeof(Cpp2IlApi).Assembly.Location);
SaveManifest();
File.WriteAllText(Path.Combine(output,"memory-audit.log"),"");
Logger.WarningLog += (s, source) => Console.Write($"[WARN][{source}] {s}");
Logger.ErrorLog += (s, source) => Console.Write($"[ERROR][{source}] {s}");
Logger.InfoLog += (s, source) => Console.Write($"[INFO][{source}] {s}");
Logger.VerboseLog += (s, source) => { if (source == "MemoryStoreAudit") File.AppendAllText(Path.Combine(output, "memory-audit.log"), s); };
Logger.VerboseLog += (s, source) => { if (source == "Idiom") File.AppendAllText(Path.Combine(output, "idioms.log"), s); };
Cpp2IlApi.Init();
Cpp2IlApi.InitializeLibCpp2Il(Path.GetFullPath("android_tower.defense.ant.conquer.games/v1.45/binary/libil2cpp.so"),
    Path.GetFullPath("android_tower.defense.ant.conquer.games/v1.45/binary/global-metadata.decrypted.dat"), new UnityVersion(2021,3,56,UnityVersionType.Final,2));
var app = Cpp2IlApi.CurrentAppContext!;
string[] shortNames = args[1].Split(",");
var targets = app.AllTypes.Where(t => shortNames.Contains(t.FullName)).ToArray();
if (shortNames.Any(n => !targets.Any(t => t.FullName == n))) throw new Exception("Missing requested fully qualified type: " + string.Join(",",shortNames));
string[] names = targets.Select(t=>t.FullName).ToArray();
File.WriteAllText(Path.Combine(output,"target-descriptors.json"),JsonSerializer.Serialize(targets.Select(t=>new { name=t.FullName,assembly=t.DeclaringAssembly.CleanAssemblyName }),new JsonSerializerOptions{WriteIndented=true}));
if (args.Length > 2) { var traced = targets.SelectMany(t => t.Methods).First(m => m.Name == args[2]); Environment.SetEnvironmentVariable("CPP2IL_TRACE_METHOD", "0x" + traced.UnderlyingPointer.ToString("X")); Environment.SetEnvironmentVariable("CPP2IL_TRACE_DIR", Path.Combine(output, "trace")); }
bool Wanted(TypeAnalysisContext? type)
{
    while (type != null)
    {
        if (names.Contains(type.FullName)) return true;
        type = type.DeclaringType;
    }
    return false;
}
foreach (var name in names)
    if (!app.Assemblies.SelectMany(a => a.Types).Any(t => t.FullName == name)) throw new Exception("Missing target " + name);
File.WriteAllText(Path.Combine(output,"targets.json"),JsonSerializer.Serialize(names));
AsmResolverDllOutputFormatIlRecovery.MethodFilter = m => Wanted(m.DeclaringType);
var format = new CaptureFormat(output, m => Wanted(m.DeclaringType));
format.DoOutput(app, Path.Combine(output, "dll"));
File.WriteAllText(Path.Combine(output,"methods.json"), JsonSerializer.Serialize(format.Rows,new JsonSerializerOptions{WriteIndented=true}));
File.WriteAllText(Path.Combine(output,"type-layouts.json"), JsonSerializer.Serialize(format.Types,new JsonSerializerOptions{WriteIndented=true}));
manifest["status"]="complete"; manifest["attempted_methods"]=format.Attempted; SaveManifest();
Console.WriteLine($"Captured {format.Rows.Count} method bodies");
sealed class CaptureFormat(string output, Func<MethodAnalysisContext, bool> wanted) : AsmResolverDllOutputFormatIlRecovery
{
    public List<object> Rows = [];
    public int Attempted;
    public Dictionary<string, object> Types = [];
    void CaptureType(TypeAnalysisContext? type, int depth)
    {
        if (type == null) return;
        if (type is WrappedTypeAnalysisContext wrapped) { CaptureType(wrapped.ElementType, depth); return; }
        var key = type.DeclaringAssembly.CleanAssemblyName + ":" + type.FullName;
        if (Types.ContainsKey(key)) return;
        Types[key] = new { name=type.FullName, assembly=type.DeclaringAssembly.CleanAssemblyName, value_type=type.IsValueType,
            base_type=type.BaseType?.FullName, fields=type.Fields.Select(f=>new {name=f.Name,type=f.FieldType.FullName,offset=f.Offset,is_static=f.IsStatic}).ToArray() };
        if (depth > 0)
        {
            CaptureType(type.BaseType, depth-1);
            foreach (var field in type.Fields.Where(f=>!f.IsStatic)) CaptureType(field.FieldType, depth-1);
        }
    }
    static string Visible(string s) => string.Concat(s.Select(c => char.IsControl(c) ? "\\u" + ((int)c).ToString("X4") : c.ToString()));
    protected override void FillMethodBody(MethodDefinition definition, MethodAnalysisContext method)
    {
        string? stem = null;
        if (wanted(method) && definition.IsManagedMethodWithBody())
        {
            Attempted++;
            stem = method.UnderlyingPointer.ToString("X") + "-" + method.DeclaringType!.Methods.IndexOf(method);
            Directory.CreateDirectory(Path.Combine(output,"isil"));
            try
            {
                method.Analyze();
                var instructions = method.ControlFlowGraph?.Blocks.SelectMany(b => b.Instructions).ToList() ?? [];
                foreach (var local in method.Locals) CaptureType(local.Type, 2);
                var sb = new StringBuilder(Visible(method.FullNameWithSignature) + "\n");
                foreach (var block in method.ControlFlowGraph?.Blocks ?? [])
                {
                    sb.AppendLine($"BLOCK b{block.ID}");
                    foreach (var i in block.Instructions)
                        sb.AppendLine($"0x{i.Address:X} | {Visible(i.ToString())} | shift={i.IntegerShiftWidth},arith={i.IntegerArithmeticWidth},move={i.IntegerMoveWidth},mem={i.MemoryAccessSize},native={i.NativeMemoryAccess}");
                }
                File.WriteAllText(Path.Combine(output,"isil",stem+".txt"),sb.ToString());
                Directory.CreateDirectory(Path.Combine(output,"facts"));
                var addresses = new ManagedAddresses(instructions, method.AppContext.Binary.PointerSizeBytes);
                var facts = instructions.Select(i => new {
                    ea=i.Address, op=i.OpCode.ToString(), text=Visible(i.ToString()), memory_width=i.MemoryAccessSize,
                    comparison_width=i.IntegerComparisonWidth,
                    managed_address_paths=addresses.At(i).ToArray(),
                    call_target=i.IsCall && i.Operands[0] is MethodAnalysisContext called && called.Definition != null ? (ulong?)called.UnderlyingPointer : null,
                    unresolved_memory=i.Operands.Any(o=>o is MemoryOperand),
                    fields=i.Operands.OfType<FieldReference>().Select(f=>new {offset=f.Offset,metadata_offset=f.Field.Offset,type=f.Field.FieldType.FullName,owner=f.Local?.Type?.FullName}),
                    unknown=i.Operands.OfType<LocalVariable>().Where(l=>l.Type==null).Select(l=>l.Name).ToArray()
                });
                File.WriteAllText(Path.Combine(output,"facts",stem+".json"),JsonSerializer.Serialize(facts,new JsonSerializerOptions{WriteIndented=true}));
                Rows.Add(new {assembly=method.DeclaringType!.DeclaringAssembly.CleanAssemblyName,type=method.DeclaringType.FullName,name=method.Name,signature=method.FullNameWithSignature,native_va=method.UnderlyingPointer,stem,
                    native_end=method.UnderlyingPointer+(ulong)method.RawBytes.Length,
                    memory_operands=instructions.Sum(i=>i.Operands.Count(o=>o is MemoryOperand)),
                    memory_stores=instructions.Count(i=>i.OpCode==OpCode.Move && i.Operands[0] is MemoryOperand),
                    unknown_locals=method.Locals.Count(l=>l.Type==null)});
            }
            catch(Exception e)
            {
                File.WriteAllText(Path.Combine(output,"isil",stem+".error.txt"),e.ToString());
                Rows.Add(new {assembly=method.DeclaringType!.DeclaringAssembly.CleanAssemblyName,type=method.DeclaringType.FullName,
                    name=method.Name,signature=method.FullNameWithSignature,native_va=method.UnderlyingPointer,stem,error=e.ToString()});
            }
        }
        base.FillMethodBody(definition,method);
        if (stem != null && definition.CilMethodBody is {} body)
        {
            Directory.CreateDirectory(Path.Combine(output,"cil"));
            File.WriteAllText(Path.Combine(output,"cil",stem+".txt"), "// Pre-serialization CIL: offsets have not been calculated; use serialized-il for byte offsets.\n"+string.Join("\n",body.LocalVariables.Select(l=>Visible(l.ToString())))+"\n"+string.Join("\n",body.Instructions.Select(i=>Visible(i.ToString()))));
        }
    }
}
