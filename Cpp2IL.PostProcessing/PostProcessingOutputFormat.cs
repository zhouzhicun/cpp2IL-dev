using Cpp2IL.Core.Api;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.OutputFormats;
namespace Cpp2IL.PostProcessing;
public sealed class PostProcessingOutputFormat:Cpp2IlOutputFormat
{
    public override string OutputFormatId=>"dll_il_recovery_roslyn";
    public override string OutputFormatName=>"IL Recovery DLLs followed by evidence-constrained Roslyn validation";
    public override void DoOutput(ApplicationAnalysisContext context,string outputRoot)
    {
        if(Directory.Exists(outputRoot)&&Directory.EnumerateFileSystemEntries(outputRoot).Any())throw new IOException("Use an empty output root for the postprocessing format");
        var dll=Path.Combine(outputRoot,"dll");new AsmResolverDllOutputFormatIlRecovery().DoOutput(context,dll);
        PostProcessor.Run(context,dll,Path.Combine(outputRoot,"roslyn"),generatedInCurrentContext:true);
    }
}
