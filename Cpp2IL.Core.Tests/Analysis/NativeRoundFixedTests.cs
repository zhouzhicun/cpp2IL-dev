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

public class NativeRoundFixedTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Load() => app = TestGameLoader.LoadSimple2019Game();
    private static readonly Lazy<JsonElement[]> Evidence = new(() =>
    {
        using var data = JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory,"Fixtures","arm64-round-fixed-oracle.json")));
        return data.RootElement.GetProperty("cases").EnumerateArray().Select(r=>r.Clone()).ToArray();
    });
    public static IEnumerable<TestCaseData> Variants() => Evidence.Value.GroupBy(r=>r.GetProperty("word").GetUInt32())
        .Select(g=>new TestCaseData(g.Key).SetName("NativeRoundFixed_"+g.Key.ToString("X8")));

    [TestCaseSource(nameof(Variants))]
    public void CILBitsMatchNativeRoundingAndEveryFixedPointScale(uint word)
    {
        var rows = Evidence.Value.Where(r=>r.GetProperty("word").GetUInt32()==word).ToArray(); var first=rows[0];
        var t=app.SystemTypes;
        var fp=first.GetProperty("fp").GetInt32(); var width=first.GetProperty("width").GetInt32();
        var rounding=first.GetProperty("rounding").GetBoolean(); var unsigned=first.GetProperty("unsigned").GetBoolean();
        var target=fp==32?t.SystemSingleType:t.SystemDoubleType;
        var source=rounding?target:width==32?unsigned?t.SystemUInt32Type:t.SystemInt32Type:unsigned?t.SystemUInt64Type:t.SystemInt64Type;
        var owner=new InjectedTypeAnalysisContext(app.Assemblies.First(),"Independent","RoundFixed"+Guid.NewGuid().ToString("N"),t.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Run",target,MethodAttributes.Public|MethodAttributes.Static,source);
        var bytes=BitConverter.GetBytes(word); method.RawBytes=new BinarySlice(bytes);
        var native=Disassembler.Disassemble(bytes,0,new Disassembler.Options(true,true,false)).ToList();
        List<Instruction> body=[];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0],native,0,body,[],method);
        Assert.That(body.Any(i=>i.OpCode==OpCode.NotImplemented),Is.False,native[0].ToString());
        Assert.That(body.Count(i=>i.OpCode==(rounding?OpCode.RoundFloat:OpCode.IntegerToFloat)),Is.EqualTo(1),native[0].ToString());
        body.Add(new(-1,OpCode.Return,new Register(null,"V"+first.GetProperty("destination").GetInt32())));
        for(var i=0;i<body.Count;i++) body[i].Index=i;
        method.ParameterOperands=[new Register(null,rounding?"V1":"X0")]; method.AnalysisWarnings=[];
        method.ControlFlowGraph=new(body); method.DominatorInfo=new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method); LocalVariables.ResolveTypesAndFields(method);
        SsaSimplifier.Run(method); DeadCodeEliminator.Run(method); SsaForm.Remove(method); CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
        var run=new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        foreach(var row in rows)
        {
            var bits=row.GetProperty("input").GetUInt64();
            object input=rounding ? fp==32?(object)BitConverter.Int32BitsToSingle(unchecked((int)bits)):BitConverter.Int64BitsToDouble(unchecked((long)bits))
                : width==32?unsigned?(object)(uint)bits:unchecked((int)bits):unsigned?(object)bits:unchecked((long)bits);
            var result=run.Invoke(null,[input])!;
            var resultBits=fp==32?(ulong)unchecked((uint)BitConverter.SingleToInt32Bits((float)result)):unchecked((ulong)BitConverter.DoubleToInt64Bits((double)result));
            Assert.That(resultBits,Is.EqualTo(row.GetProperty("result").GetUInt64()),$"{word:X8} input={bits:X16}");
        }
    }
}
