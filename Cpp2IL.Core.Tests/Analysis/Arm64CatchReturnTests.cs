using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class Arm64CatchReturnTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static byte[] Body() => Convert.FromHexString(string.Concat(File.ReadAllLines(Path.Combine(AppContext.BaseDirectory, "Fixtures/catch-return.arm64.hex"))));
    private static ElfUnwindIndex.Frame Frame() => new(0,0xA29328,0xA299E0,0x53CD64,
        [new(0xA295F8,0xA29604,0xA29960,3),new(0xA29978,0xA29990,0xA299CC,0),
         new(0xA299BC,0xA299CC,0xA299CC,0),new(0xA299D0,0xA299D4,0xA299DC,5)],null)
    { ActionChains = new Dictionary<ulong,IReadOnlyList<ElfUnwindIndex.ExceptionAction>>
        { [3]=[new(0,1,0,0x159E9C8),new(0,0,0,null)], [5]=[new(0,2,0,0)] } };
    private TypedCatchProof? Prove(byte[]? bytes = null, ElfUnwindIndex.Frame? frame = null, bool assignable = true,
        bool resume = true, bool endCatch = true, bool terminate = true) => Arm64TypedCatch.Describe(
        Disassembler.Disassemble(bytes ?? Body(),0xA29328,new(true,true,false)).ToList(),frame ?? Frame(),
        at => at switch { 0x1598780=>"__cxa_begin_catch", 0x1598790 when endCatch=>"__cxa_end_catch",
            0x15987A0=>"__cxa_allocate_exception",0x15987B0=>"__cxa_throw",_=>null },
        at=>at==0x1638498?_app.SystemTypes.SystemObjectType:null,
        at=>assignable&&at==0x909BF0,at=>at==0x909588,at=>at is 0x9097D0 or 0x9097C8,
        at=>at==0x159E9C8,at=>terminate&&at==0x831F5C,at=>resume&&at==0x9ED258,true,TestContext.Out.WriteLine,
        at=>BitConverter.ToUInt32(bytes ?? Body(),(int)(at-0xA29328)));
    [Test] public void ProvesCallScopeAndCatchReturnWithoutCapturingPostCallState()
    {
        var proof=Prove(); Assert.That(proof,Is.Not.Null);
        Assert.That(proof!.ReturnOnly,Is.True); Assert.That(proof.CatchType.FullName,Is.EqualTo("System.Object"));
        Assert.That(proof.ProtectedStart,Is.EqualTo(0xA295F8UL)); Assert.That(proof.ProtectedEnd,Is.EqualTo(0xA29604UL));
        Assert.That(proof.HandlerStart,Is.EqualTo(0xA29994UL)); Assert.That(proof.Captures,Is.Empty);
    }
    [TestCase(0xA29994,0xA9444FF5U)] // wrong restored register
    [TestCase(0xA29994,0xB94003F3U)] // truncated saved register
    [TestCase(0xA29994,0xF9000260U)] // observable store instead of restore
    [TestCase(0xA299A4,0xA8C54FFEU)] // wrong paired register
    [TestCase(0xA299A8,0xD65F03C0U)] // missing end_catch
    [TestCase(0xA29960,0x7100083FU)] // wrong exception selector
    [TestCase(0xA299B8,0xB9000008U)] // partial rethrow wrapper
    [TestCase(0xA299C4,0xAA1303E2U)] // nonnull destructor
    [TestCase(0xA295F8,0xF9400021U)] // throwing load instead of inert setup
    [TestCase(0xA2933C,0xF90003F3U)] // overwrite private saved LR
    [TestCase(0xA2933C,0x910043FFU)] // mutate SP
    [TestCase(0xA2933C,0x910003E8U)] // MOV X8,SP (ADD alias), not MOV X8,XZR
    public void RejectsChangedNativeContract(int at,uint word)
    { var bytes=Body(); BitConverter.GetBytes(word).CopyTo(bytes,at-0xA29328); Assert.That(Prove(bytes),Is.Null); }
    [Test] public void RejectsNormalEntryToHandlerAndUnprovedRuntimeHelpers()
    {
        var bytes=Body(); BitConverter.GetBytes(0x14000000U|((0xA29960U-0xA2933CU)>>2)).CopyTo(bytes,0x14);
        Assert.That(Prove(bytes),Is.Null); Assert.That(Prove(assignable:false),Is.Null);
        Assert.That(Prove(resume:false),Is.Null); Assert.That(Prove(endCatch:false),Is.Null); Assert.That(Prove(terminate:false),Is.Null);
        Assert.That(Prove(frame:Frame() with { CallSites=[..Frame().CallSites,new(0xA29608,0xA2960C,0xA29960,3)] }),Is.Null);
    }
}
