using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text.Json;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeMoveWideSequenceTests
{
    private ApplicationAnalysisContext _app=null!;
    [OneTimeSetUp] public void Load()=>_app=TestGameLoader.LoadSimple2019Game();
    private static readonly Lazy<Dictionary<int,JsonElement>> Evidence=new(()=>
    {
        using var document=JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory,"Fixtures","arm64-move-wide-oracle.json")));
        return document.RootElement.GetProperty("cases").EnumerateArray().ToDictionary(r=>r.GetProperty("id").GetInt32(),r=>r.Clone());
    });
    public static IEnumerable<TestCaseData> Variants()=>Evidence.Value.SelectMany(g=>new[]{false,true}
        .Select(oldValue=>new TestCaseData(g.Key,oldValue).SetName($"MoveWideSequence_{g.Key}_"+(oldValue?"Intermediate":"Final"))));

    [TestCaseSource(nameof(Variants))]
    public void CombinedPrepassAndEmittedCilPreserveEveryObservedDefinition(int id,bool observeOldValue)
    {
        var row=Evidence.Value[id];var t=_app.SystemTypes;
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","MoveSequence"+Guid.NewGuid().ToString("N"),t.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Run",t.SystemUInt64Type,MethodAttributes.Public|MethodAttributes.Static,
            Enumerable.Repeat<TypeAnalysisContext>(t.SystemUInt64Type,4).ToArray());
        var bytes=row.GetProperty("words").EnumerateArray().SelectMany(w=>BitConverter.GetBytes(w.GetUInt32())).ToArray();
        method.RawBytes=new BinarySlice(bytes);
        var native=Disassembler.Disassemble(bytes,0,new Disassembler.Options(true,true,false)).ToList();
        Register R(string name)=>new(null,name);
        List<Instruction> body=[];var addresses=new List<ulong>();var lifter=new NewArmV8InstructionSet();
        for(var i=0;i<native.Count;i++) lifter.ConvertInstructionStatement(native[i],native,i,body,addresses,method);
        var description=string.Join("; ",row.GetProperty("operations").EnumerateArray().Select(v=>v.GetString()));
        void Trace(string stage)
        {
            if(Environment.GetEnvironmentVariable("CPP2IL_MOV_TRACE")!=id.ToString())return;
            TestContext.Out.WriteLine(stage);
            foreach(var insn in method.ControlFlowGraph?.Instructions??body)
                TestContext.Out.WriteLine($"{insn} [move={insn.IntegerMoveWidth}, arithmetic={insn.IntegerArithmeticWidth}]");
        }
        Assert.That(body.Any(i=>i.OpCode is OpCode.NotImplemented or OpCode.Invalid || i.IsCall),Is.False,description);
        // The native evidence must remain attributable before ordinary SSA dead-code removal.
        foreach(var instruction in native)
            Assert.That(body.Any(i=>i.Address==instruction.Address),Is.True,$"Missing producer at {instruction.Address:X}: {description}");
        foreach(var branch in body.Where(i=>i.OpCode is OpCode.Jump or OpCode.ConditionalJump).ToArray())
            if(branch.Operands[0] is Immediate target)
                branch.SetOperand(0,body.First(i=>i.Address==target.UnsignedValue));
        body.Add(new(body.Count,OpCode.Return,R(observeOldValue?"X2":"X0")));
        for(var i=0;i<body.Count;i++)body[i].Index=i;
        method.ParameterOperands=[R("X0"),R("X1"),R("X2"),R("X3")];method.AnalysisWarnings=[];
        method.ControlFlowGraph=new(body);method.DominatorInfo=new(method.ControlFlowGraph);
        SsaForm.Build(method);LocalVariables.CreateAll(method);LocalVariables.ResolveTypesAndFields(method);
        Trace("types");
        for(var pass=0;pass<4;pass++)
        {
            FlagConditionRecovery.Run(method);ConstantFolder.Run(method);SsaSimplifier.Run(method);LocalVariables.PropagateTypes(method);
            Trace("pass "+pass);
        }
        DeadCodeEliminator.Run(method);SsaForm.Remove(method);CopyCoalescer.Run(method);LocalVariables.RemoveUnused(method);
        Trace("final");
        var run=new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        foreach(var sample in row.GetProperty("samples").EnumerateArray())
        {
            var arguments=sample.GetProperty("inputs").EnumerateArray().Select(v=>(object)v.GetUInt64()).ToArray();
            Assert.That(run.Invoke(null,arguments),Is.EqualTo(sample.GetProperty("result")[observeOldValue?1:0].GetUInt64()),
                $"{description}; inputs={string.Join(",",arguments.Select(v=>((ulong)v).ToString("X16")))}");
        }
    }
}
