using System;
using System.IO;
using Cpp2IL.PostProcessing;
namespace Cpp2IL.Core.Tests.Analysis;
public class PostPipelineTests
{
    [TestCase("same")][TestCase("child")][TestCase("parent")]
    public void InputAndOutputMayNotOverlap(string variant)
    {
        var input=Path.Combine(Path.GetTempPath(),"post-input");
        var output=variant=="same"?input:variant=="child"?Path.Combine(input,"nested"):Path.GetDirectoryName(input)!;
        Assert.Throws<ArgumentException>(()=>PostProcessor.ValidatePaths(input,output));
    }
}
