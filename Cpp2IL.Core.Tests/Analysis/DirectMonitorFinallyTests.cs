using System;
using System.IO;
using System.Linq;
using System.Text.Json;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class DirectMonitorFinallyTests
{
    private static MonitorFinallyProof? Prove(ulong change=0,uint replacement=0,bool resume=true,bool terminate=true)
    {
        using var document=JsonDocument.Parse(File.ReadAllText(Path.Combine(TestContext.CurrentContext.TestDirectory,"Fixtures/direct-monitor-finally.json")));
        var frame=JsonSerializer.Deserialize<ElfUnwindIndex.Frame>(document.RootElement.GetProperty("frame").GetRawText())!;
        var bytes=Convert.FromHexString(document.RootElement.GetProperty("rawHex").GetString()!);
        if(change!=0)BitConverter.GetBytes(replacement).CopyTo(bytes,(int)(change-frame.Start));
        var code=Disassembler.Disassemble(bytes,frame.Start,new(true,true,false)).ToList();
        return Arm64MonitorFinally.DescribeDirect(code,frame,
            at=>at switch {0x1F7F100=>"__cxa_begin_catch",0x1F7F110=>"__cxa_end_catch",_=>null},
            (at,enter)=>at==(enter?0x1806120UL:0x1808DD4UL),
            (at,type)=>at==0xD613C4 && frame.ActionChains[3][0].TypeInfo==type,
            at=>resume&&at==0xE44ECC,at=>terminate&&at==0xC1B4BC,at=>at==0xD613CC,
            at=>BitConverter.ToUInt32(bytes,(int)(at-frame.Start)));
    }

    [Test] public void CompleteDirectFlagLockIncludesForeignAndSecondaryCleanup()
    {
        var proof=Prove();Assert.That(proof,Is.Not.Null);
        Assert.That(proof!.CompleteNativeContract,Is.True);
        Assert.That(proof.Enter,Is.EqualTo(0xE58AB4UL));Assert.That(proof.Cleanup,Is.EqualTo(0xE58B50UL));
        Assert.That(proof.Exit,Is.EqualTo(0xE58B60UL));Assert.That(proof.LockTakenSlot,Is.EqualTo(12));
    }

    [TestCase(false,true)] [TestCase(true,false)]
    public void MustProveBothForeignResumeAndTermination(bool resume,bool terminate)
        =>Assert.That(Prove(resume:resume,terminate:terminate),Is.Null);

    [TestCase(0xE58AA4UL,0x390033e0U)] // flag not initialized false
    [TestCase(0xE58AACUL,0xaa1403e0U)] // different entered receiver
    [TestCase(0xE58B58UL,0xaa1403e0U)] // different normal Exit receiver
    [TestCase(0xE58BC0UL,0xaa1403e0U)] // different exceptional Exit receiver
    [TestCase(0xE58BB8UL,0x394037e8U)] // different exceptional flag slot
    [TestCase(0xE58BA4UL,0xd503201fU)] // omit end_catch
    [TestCase(0xE58BD0UL,0xaa1403e0U)] // resume wrong exception
    [TestCase(0xE58B44UL,0xaa0003f4U)] // normal path retains an arbitrary pending exception
    [TestCase(0xE58B24UL,0x910043f3U)] // clobber captured receiver with stack address
    public void RejectsAlteredFlagReceiverAndExceptionIdentity(ulong at,uint replacement)
        =>Assert.That(Prove(at,replacement),Is.Null);
}
