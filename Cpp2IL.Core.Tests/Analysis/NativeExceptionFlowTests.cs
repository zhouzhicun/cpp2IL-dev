using System;
using System.Collections.Generic;
using System.Linq;
using System.IO;
using System.Reflection;
using AsmResolver.DotNet;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeExceptionFlowTests
{
    public static Exception? Pending;
    [System.Runtime.CompilerServices.MethodImpl(System.Runtime.CompilerServices.MethodImplOptions.NoInlining)]
    public static void ThrowFromA() { if (Pending != null) throw Pending; }

    [Test] public void EmittedCallsPreserveExceptionIdentityAcrossTwoUnprotectedManagedFrames()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(),"Tests","Propagation",app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var a = owner.InjectMethodContext("A",app.SystemTypes.SystemVoidType,MethodAttributes.Public|MethodAttributes.Static);
        var b = owner.InjectMethodContext("B",app.SystemTypes.SystemVoidType,MethodAttributes.Public|MethodAttributes.Static);
        var c = owner.InjectMethodContext("C",app.SystemTypes.SystemVoidType,MethodAttributes.Public|MethodAttributes.Static);
        var harness = new AggregateExecutionHarness(app);
        var bd = harness.Method(b); var cd = harness.Method(c); var module = bd.DeclaringModule!;
        var testModule=ModuleDefinition.FromFile(typeof(NativeExceptionFlowTests).Assembly.Location);
        a.PutExtraData("AsmResolverMethod",testModule.TopLevelTypes.Single(t=>t.FullName==typeof(NativeExceptionFlowTests).FullName)
            .Methods.Single(m=>m.Name==nameof(ThrowFromA)));
        foreach (var pair in new[] {(Method:b,Callee:a,Definition:bd),(Method:c,Callee:b,Definition:cd)})
        {
            pair.Method.NativeUnwindInfo=Frame(); pair.Method.NativeExceptionFlow=Flow(Frame());
            pair.Method.ControlFlowGraph=new([new(0,OpCode.CallVoid,pair.Callee) {Address=0x1000,CallArgumentLayout=CallArgumentLayout.Signature},new(1,OpCode.Return)]);
            pair.Method.Locals=[]; pair.Method.ParameterLocals=[];
            IlGenerator.GenerateIl(pair.Method,pair.Definition);
            Assert.That(pair.Method.AnalysisWarnings,Is.Empty);
            Assert.That(pair.Definition.CilMethodBody!.ExceptionHandlers,Is.Empty);
        }
        var assembly=new AssemblyDefinition("Propagation"+Guid.NewGuid().ToString("N"),new Version(1,0)); assembly.Modules.Add(module);
        using var stream=new MemoryStream(); module.Write(stream);
        var invoke=Assembly.Load(stream.ToArray()).GetType("Generated.Functions")!.GetMethod("C")!;
        try
        {
            Pending=null; Assert.DoesNotThrow(()=>invoke.Invoke(null,null));
            Pending=new InvalidOperationException("same exception through A, B and C");
            var failure=Assert.Throws<TargetInvocationException>(()=>invoke.Invoke(null,null));
            Assert.That(failure!.InnerException,Is.SameAs(Pending));
            Assert.That(Pending.StackTrace,Does.Contain(nameof(ThrowFromA)));
        }
        finally { Pending=null; }
    }

    private static List<Arm64Instruction> Decode(params uint[] words)
        => Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), 0x1000, new(true,true,false)).ToList();
    private static ElfUnwindIndex.Frame Frame(ulong lsda = 0, params ElfUnwindIndex.CallSite[] sites)
        => new(0, 0x1000, 0x1100, lsda, sites, null);
    private static NativeExceptionFlow Flow(ElfUnwindIndex.Frame? frame, string? issue = null,
        NativeExceptionOperation? operation = null, uint[]? words = null)
    {
        var body = Decode(words ?? [0x94000400, 0xd63f0100, 0xd65f03c0]); // BL 0x2000; BLR x8; RET
        var targets = Arm64CallPreanalysis.FindTargets(body, _ => null, _ => null)
            .ToDictionary(p => p.Key, p => new Arm64CallPreanalysis.CallSite(p.Value, []));
        return NativeExceptionFlow.Describe(frame, issue, body, targets, _ => operation);
    }

    [Test] public void OrdinaryDirectAndUnknownIndirectCallsPropagateWithoutInventingHandlers()
    {
        var flow = Flow(Frame());
        Assert.That(flow.Calls.Keys, Is.EquivalentTo(new ulong[] {0x1000,0x1004}));
        Assert.That(flow.Calls.Values.All(c => c.Route == NativeExceptionRoute.Caller && !c.DoesNotReturn), Is.True);
        Assert.That(flow.HasLocalHandlers, Is.False);
        Assert.That(NativeExceptionDiagnostics.Describe(0x1000, flow.Frame, flow.UnwindIssue), Is.Null);
    }

    [TestCase("Throw")] [TestCase("Rethrow")] [TestCase("ResumeUnwind")]
    public void TerminalRuntimeCallsDoNotImplyLocalHandlers(string operation)
    {
        var flow = Flow(Frame(), operation: Enum.Parse<NativeExceptionOperation>(operation));
        Assert.That(flow.Calls[0x1000].DoesNotReturn, Is.True);
        Assert.That(flow.HasLocalHandlers, Is.False);
        Assert.That(flow.HasUnwindContinuation, Is.EqualTo(operation == "ResumeUnwind"));
        Assert.That(NativeExceptionDiagnostics.Describe(0x1000, flow.Frame, flow.UnwindIssue), Is.Null);
    }

    [TestCase(0UL)] [TestCase(3UL)]
    public void NativeLandingPadKeepsItsExactRangeAndActionWithoutGuessingManagedHandlerKind(ulong action)
    {
        var region = new ElfUnwindIndex.CallSite(0x1000,0x1004,0x1080,action);
        var flow = Flow(Frame(0x2000,region,new(0x1004,0x1008,0,0)));
        Assert.That(flow.HasLocalHandlers, Is.True);
        Assert.That(flow.Calls[0x1000].Route, Is.EqualTo(NativeExceptionRoute.LandingPad));
        Assert.That(flow.Calls[0x1000].Region, Is.EqualTo(region));
        Assert.That(flow.Calls[0x1004].Route, Is.EqualTo(NativeExceptionRoute.Caller));
        Assert.That(NativeExceptionDiagnostics.Describe(0x1000,flow.Frame,null), Does.Contain("0x1080"));
    }

    [Test] public void MissingMalformedOrOverlappingTablesRemainUnknown()
    {
        ElfUnwindIndex.Frame?[] frames = [null, Frame() with {ExceptionDataIssue="truncated"},
            Frame(0x2000,new ElfUnwindIndex.CallSite(0x1000,0x1008,0x1080,0),new(0x1004,0x100C,0x1090,0)),
            Frame(0x2000,new ElfUnwindIndex.CallSite(0x1000,0x1008,0x1200,0)), Frame(0x2000,new ElfUnwindIndex.CallSite(0x1008,0x1010,0x1080,0))];
        foreach (var frame in frames) Assert.That(Flow(frame).Calls.Values.All(c => c.Route == NativeExceptionRoute.Unknown), Is.True);
        Assert.That(Flow(Frame(),"overlapping FDE").Calls[0x1000].Route, Is.EqualTo(NativeExceptionRoute.Unknown));
    }

    [Test] public void IncompleteTypeActionStillPreservesKnownLandingPadEdge()
    {
        var flow = Flow(Frame(0x2000,new ElfUnwindIndex.CallSite(0x1000,0x1008,0x1080,1)) with {ActionDataIssue="bad RTTI"});
        Assert.That(flow.Calls[0x1000].Route, Is.EqualTo(NativeExceptionRoute.LandingPad));
        Assert.That(flow.Frame!.ActionDataIssue, Is.EqualTo("bad RTTI"));
    }

    [Test] public void LocalBranchesAndUnresolvedSwitchAreNotTailCalls()
    {
        Assert.That(Flow(Frame(), words:[0x14000001,0xd61f0100,0xd65f03c0]).Calls, Is.Empty);
        var tail = Flow(Frame(), words:[0x14000400]).Calls[0x1000];
        Assert.That(tail.TailCall, Is.True);
        Assert.That(tail.Target, Is.EqualTo(0x2000UL));
    }

    [Test] public void MetadataProvenIndirectTailCallIsNotMistakenForAnUnknownSwitch()
    {
        var app=TestGameLoader.LoadSimple2019Game();
        var owner=new InjectedTypeAnalysisContext(app.Assemblies.First(),"Tests","Tail",app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var callee=owner.InjectMethodContext("Target",app.SystemTypes.SystemVoidType,MethodAttributes.Public|MethodAttributes.Static);
        var code=Decode(0xd61f0100);
        var targets=new Dictionary<ulong,Arm64CallPreanalysis.CallSite>
        { [0x1000]=new(new(null,null),[callee]) };
        var flow=NativeExceptionFlow.Describe(Frame(),null,code,targets,_=>null);
        Assert.That(flow.Calls[0x1000].TailCall,Is.True);
        Assert.That(flow.Calls[0x1000].Target,Is.Null);
        Assert.That(flow.Calls[0x1000].Route,Is.EqualTo(NativeExceptionRoute.Caller));
    }

    [TestCase("__cxa_throw")] [TestCase("__cxa_rethrow")] [TestCase("il2cpp_raise_exception")]
    public void UserVisibleThrowingOperationsAreNeverRemovableBookkeeping(string name)
        => Assert.That(ExceptionLandingPadRemover.IsBookkeeping(Arm64ExceptionRuntimeProof.Known(name)), Is.False);

    [Test] public void CompleteResumeWrapperPreservesArgumentsAndReturningOrTruncatedWrappersAreRejected()
    {
        var resume = Arm64ExceptionRuntimeProof.Describe(0x1000, _ => Decode(0xf81f0ffe,0x940003ff), _ => null);
        Assert.That(resume, Is.Null);
        foreach (var symbol in new[] {"_Unwind_Resume","__cxa_begin_catch"})
        {
            var proof = Arm64ExceptionRuntimeProof.Describe(0x1000, _ => Decode(0xf81f0ffe,0x940003ff),
                at => at == 0x2000 ? symbol : null);
            Assert.That(proof?.Operation == NativeExceptionOperation.ResumeUnwind, Is.EqualTo(symbol == "_Unwind_Resume"));
        }
        Assert.That(Arm64ExceptionRuntimeProof.Describe(0x1000, _ => Decode(0xaa0103e0,0x940003ff),
            at => at == 0x2000 ? "_Unwind_Resume" : null), Is.Null);
    }
}
