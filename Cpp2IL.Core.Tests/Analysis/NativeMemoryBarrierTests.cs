using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Threading;
using System.Threading.Tasks;
using AsmResolver.DotNet;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeMemoryBarrierTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Load() => app = TestGameLoader.LoadSimple2019Game();
    private Action EmitBarrier(int domain,bool codegenWrapper=false)
    {
        var t=app.SystemTypes; var assembly=app.Assemblies.First();
        var helpers=assembly.GetTypeByFullName(IlGenerator.HelpersFullName)
            ?? assembly.InjectType("Cpp2ILInjected","Cpp2ILHelpers",t.SystemObjectType,TypeAttributes.Public);
        if(helpers.Methods.All(m=>m.Name!="NativeMemoryBarrier"))
            helpers.Methods.Add(new InjectedMethodAnalysisContext(helpers,"NativeMemoryBarrier",t.SystemVoidType,MethodAttributes.Public|MethodAttributes.Static,[t.SystemInt32Type]));
        var owner=new InjectedTypeAnalysisContext(assembly,"Tests","Fence"+Guid.NewGuid().ToString("N"),t.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Run",t.SystemVoidType,MethodAttributes.Public|MethodAttributes.Static);
        var bytes=BitConverter.GetBytes(0xD50330BFU | (uint)domain<<8); method.RawBytes=new BinarySlice(bytes);
        var native=Disassembler.Disassemble(bytes,0,new Disassembler.Options(true,true,false)).ToList();
        Assert.That(native[0].Mnemonic,Is.EqualTo(Arm64Mnemonic.DMB));
        List<Instruction> body=[];
        if(codegenWrapper) body.Add(new(0,OpCode.CallVoid,new StringLiteral("il2cpp_codegen_memory_barrier")));
        else new NewArmV8InstructionSet().ConvertInstructionStatement(native[0],native,0,body,[],method);
        body.Add(new(-1,OpCode.Return)); for(var i=0;i<body.Count;i++) body[i].Index=i;
        method.AnalysisWarnings=[]; method.ControlFlowGraph=new(body); method.DominatorInfo=new(method.ControlFlowGraph);
        if(codegenWrapper) KeyFunctionRecovery.Run(method);
        SsaForm.Build(method); LocalVariables.CreateAll(method); LocalVariables.ResolveTypesAndFields(method);
        SsaSimplifier.Run(method); DeadCodeEliminator.Run(method); SsaForm.Remove(method); LocalVariables.RemoveUnused(method);
        Assert.That(method.ControlFlowGraph.Instructions.Count(i=>i.OpCode==OpCode.CallVoid),Is.EqualTo(1),"An unused barrier must survive cleanup.");
        var harness=new AggregateExecutionHarness(app); var run=harness.Emit(method).GetMethod("Run")!;
        Assert.That(harness.Owner.Methods.Single(m=>m.Name=="Run").CilMethodBody!.Instructions.Any(i=>i.OpCode==CilOpCodes.Call
            && i.Operand is IMethodDescriptor callee && callee.Name?.ToString()=="MemoryBarrier"
            && callee.DeclaringType?.FullName=="System.Threading.Thread"),Is.True);
        return run.CreateDelegate<Action>();
    }

    [TestCase(1)] [TestCase(2)] [TestCase(3)] [TestCase(5)] [TestCase(6)] [TestCase(7)]
    [TestCase(9)] [TestCase(10)] [TestCase(11)] [TestCase(13)] [TestCase(14)] [TestCase(15)]
    public void EveryDomainAndDirectionEmitsAConservativeFullFence(int domain) => EmitBarrier(domain)();

    [Test] public void CodegenWrapperCannotDisappearDuringKeyFunctionRecovery()=>EmitBarrier(15,true)();

    private sealed class Cell { public int X,Y,R1,R2; }

    [TestCase(11)] [TestCase(15)]
    public void StoreBufferingHasNoBothZeroOutcomeWithGeneratedFences(int domain)
    {
        var fence=EmitBarrier(domain); var cell=new Cell(); const int iterations=10000;
        using var phases=new Barrier(3); using var timeout=new CancellationTokenSource(TimeSpan.FromSeconds(45));
        void Sync() => phases.SignalAndWait(timeout.Token);
        var first=Task.Run(()=>{for(var i=0;i<iterations;i++){Sync(); cell.X=1; fence(); cell.R1=cell.Y; Sync();}});
        var second=Task.Run(()=>{for(var i=0;i<iterations;i++){Sync(); cell.Y=1; fence(); cell.R2=cell.X; Sync();}});
        var forbidden=0;
        try
        {
            for(var i=0;i<iterations;i++)
            {
                cell.X=cell.Y=cell.R1=cell.R2=0; Sync(); Sync();
                if(cell.R1==0 && cell.R2==0) forbidden++;
            }
            Task.WaitAll(first,second);
            Assert.That(forbidden,Is.Zero,"Forbidden store-buffering outcomes are not masked by the phase barriers outside the measured operations.");
        }
        finally { timeout.Cancel(); }
    }
}
