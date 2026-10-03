using System.Security.Cryptography;
using System.Text.Json;
using System.Text.Json.Serialization;
using AssetRipper.Primitives;
using Cpp2IL.Core;
using Cpp2IL.Core.Utils;
using Disarm;

// Run from workspace root. Explicit display delta is independent of ELF decoding.
var output = Path.GetFullPath(args[0]); Directory.CreateDirectory(output);
var binary = Path.GetFullPath(args.Length > 1 ? args[1] : "android_tower.defense.ant.conquer.games/v1.45/binary/libil2cpp.so");
var metadata = Path.GetFullPath(args.Length > 2 ? args[2] : "android_tower.defense.ant.conquer.games/v1.45/binary/global-metadata.decrypted.dat");
ulong displayDelta = args.Length > 3 ? Convert.ToUInt64(args[3],16) : 0;
void Save(string name, object value) => File.WriteAllText(Path.Combine(output,name+".json"),JsonSerializer.Serialize(value,new JsonSerializerOptions{WriteIndented=true,Converters={new JsonStringEnumConverter()}}));
Save("manifest",new {status="running",binary,metadata,displayDelta});
Cpp2IlApi.Init();
Cpp2IlApi.InitializeLibCpp2Il(binary,metadata,new UnityVersion(2021,3,56,UnityVersionType.Final,2));
var app = Cpp2IlApi.CurrentAppContext!;
var index = ElfUnwindIndex.GetOrCreate(app);
var prober = Arm64FunctionBoundaryProber.GetOrCreate(app);
var known = app.AllKnownFunctionStarts;
var coverage = new Dictionary<string,int>(); var conflicts = new List<object>();
for (var i=0;i<known.Count;i++)
{
    var start=known[i]; var next=i+1<known.Count ? known[i+1] : 0;
    var selected=index.Select(start,next,out var issue);
    var category=selected!=null ? "anchored" : issue==null ? "uncovered" : "conflict";
    coverage[category]=coverage.GetValueOrDefault(category)+1;
    if(issue!=null) conflicts.Add(new {start,issue});
}
Save("coverage",new {frames=index.Frames.Count,lsda_frames=index.Frames.Count(f=>f.Lsda!=0),
    valid_lsda=index.Frames.Count(f=>f.Lsda!=0 && f.ExceptionDataIssue==null),
    call_sites=index.Frames.Sum(f=>f.CallSites.Count),issues=index.Issues,coverage});
Save("conflicts",conflicts);
Save("lsda-issues",index.Frames.Where(f=>f.ExceptionDataIssue!=null));
Save("fde-ranges",index.Frames.Select(f=>new {f.Start,f.End,f.Lsda}));
var names=new[]{"CommonGameModule.Activity.ActivityItemData","Proj_hczzq.LevelControl","CommonGameModule.Debugger.UGUI.ConsoleWindow.ConsoleSearchCtrl"};
var starts=app.AllTypes.Where(t=>names.Contains(t.FullName)).SelectMany(t=>t.Methods).Select(m=>m.UnderlyingPointer).Where(s=>s!=0)
    .Concat(index.Frames.Where(f=>f.Lsda!=0 && known.Contains(f.Start)).Take(100).Select(f=>f.Start))
    .Concat(args.Contains("--all") ? known : Array.Empty<ulong>())
    .Append(0xbb3a74UL).Distinct().Order().ToArray();
var results=starts.Select(s=>prober.Probe(s)).ToArray();
Save("boundaries",results);
var example=index.Covering(0xbb3a74).Single();
var bytes=app.Binary.GetRawBinaryContent().Slice((int)app.Binary.MapVirtualAddressToRaw(example.Start),(int)(example.End-example.Start));
var body=Disassembler.Disassemble(bytes,example.Start).ToList();
Save("example",new {binary_sha256=Convert.ToHexString(SHA256.HashData(File.ReadAllBytes(binary))).ToLowerInvariant(),
    elf=example,display_start=checked(example.Start+displayDelta),display_end=checked(example.End+displayDelta),displayDelta,
    boundary=prober.Probe(example.Start),
    instructions=body.Select(i=>new {elf_address=i.Address,display_address=checked(i.Address+displayDelta),instruction=i.ToString(),
        import=i.Mnemonic==Arm64Mnemonic.BL ? Arm64ImportResolver.GetImportName(app,i.BranchTarget) : null})});
Save("manifest",new {status="complete",binary,metadata,displayDelta,unwind_enabled=Environment.GetEnvironmentVariable("CPP2IL_ARM64_UNWIND")!="0",
    core_sha256=Convert.ToHexString(SHA256.HashData(File.ReadAllBytes(typeof(Cpp2IlApi).Assembly.Location))).ToLowerInvariant(),samples=results.Length});
Console.WriteLine($"FDEs={index.Frames.Count}; issues={index.Issues.Count}; samples={results.Length}");
