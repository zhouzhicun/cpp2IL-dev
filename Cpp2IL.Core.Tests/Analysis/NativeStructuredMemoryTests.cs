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

public class NativeStructuredMemoryTests
{
    private ApplicationAnalysisContext _app=null!;
    [OneTimeSetUp] public void Load()=>_app=TestGameLoader.LoadSimple2019Game();
    private static readonly Lazy<Dictionary<uint,JsonElement[]>> Evidence=new(()=>
    {
        using var doc=JsonDocument.Parse(File.ReadAllText(Path.Combine(AppContext.BaseDirectory,"Fixtures","arm64-structured-memory-oracle.json")));
        return doc.RootElement.GetProperty("cases").EnumerateArray().Select(r=>r.Clone())
            .GroupBy(r=>r.GetProperty("word").GetUInt32()).ToDictionary(g=>g.Key,g=>g.ToArray());
    });
    public static IEnumerable<TestCaseData> Variants()=>Evidence.Value.Select(g=>new TestCaseData(g.Key).SetName("StructuredCpu_"+g.Value[0].GetProperty("operation").GetString()));

    [TestCaseSource(nameof(Variants))]
    public void EmittedCilMatchesAllRegisterBitsMemoryGuardsAndWriteback(uint word)
    {
        var rows=Evidence.Value[word]; var regs=rows[0].GetProperty("registers").EnumerateArray().Select(v=>v.GetInt32()).ToArray();
        var t=_app.SystemTypes;
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Tests","Structured"+Guid.NewGuid().ToString("N"),t.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Run",t.SystemVoidType,MethodAttributes.Public|MethodAttributes.Static,
            new SzArrayTypeAnalysisContext(t.SystemByteType),new SzArrayTypeAnalysisContext(t.SystemUInt64Type),new SzArrayTypeAnalysisContext(t.SystemUInt64Type));
        var parameters=method.Parameters.Select((p,i)=>new LocalVariable(p.ParameterName,new Register(null,"P"+i),p.ParameterType){ParameterIndex=i}).ToArray();
        method.ParameterLocals=[..parameters];method.Locals=[..parameters];method.AnalysisWarnings=[];
        var variables=new Dictionary<string,LocalVariable>(); List<Instruction> code=[];
        LocalVariable New(string name,TypeAnalysisContext type)
        {
            var local=new LocalVariable("l"+method.Locals.Count,new Register(null,name),type);
            method.Locals.Add(local);variables[name]=local;return local;
        }
        var original=New("X9",new ByRefTypeAnalysisContext(t.SystemByteType));
        code.Add(new(-1,OpCode.Move,original,new AddressOf(new ArrayAccess(parameters[0],new Immediate(1)))));
        code.Add(new(-1,OpCode.Move,New("X10",t.SystemUInt64Type),new Immediate(73)));
        for(var i=0;i<regs.Length;i++)
        for(var half=0;half<2;half++)
            code.Add(new(-1,OpCode.Move,New($"V{regs[i]}"+(half==0?"":"_H"),t.SystemUInt64Type),new ArrayAccess(parameters[1],new Immediate(i*2+half))));
        var bytes=BitConverter.GetBytes(word);method.RawBytes=new BinarySlice(bytes);
        var native=Disassembler.Disassemble(bytes,0,new Disassembler.Options(true,true,false)).ToList();
        List<Instruction> body=[];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0],native,0,body,[],method);
        Assert.That(body.Any(i=>i.OpCode==OpCode.NotImplemented || i.IsCall),Is.False);
        var transfers=body.Where(i=>i.Operands.Any(o=>o is MemoryOperand)).ToArray();
        var elementBytes=rows[0].GetProperty("elementBytes").GetInt32();
        var transferBytes=rows[0].GetProperty("transferBytes").GetInt32();
        Assert.That(transfers.Length,Is.EqualTo(transferBytes/elementBytes));
        for(var n=0;n<transfers.Length;n++)
        {
            Assert.That(transfers[n].MemoryAccessSize,Is.EqualTo(elementBytes));
            Assert.That(transfers[n].NativeMemoryLane,Is.EqualTo(new NativeMemoryLane(transferBytes,n*elementBytes,elementBytes,false)));
        }
        foreach(var instruction in body)
        {
            Assert.That(instruction.Address,Is.EqualTo(0));
            Register? destination=instruction.Destination is Register register ? register : null;
            IOperand Read(IOperand operand)=>operand switch
            {
                Register r=>variables[r.Name],
                MemoryOperand m=>new MemoryOperand(m.Base is null?null:Read(m.Base),m.Index is null?null:Read(m.Index),m.Addend,m.Scale),
                _=>operand
            };
            for(var n=0;n<instruction.Operands.Count;n++)
                if(n!=0 || destination==null) instruction.SetOperand(n,Read(instruction.Operands[n]));
            if(destination is {} target)
            {
                var type=instruction.OpCode is OpCode.Convert or OpCode.ExtractIntegerWord ? (TypeAnalysisContext)instruction.Operands[1]
                    : instruction.OpCode==OpCode.Move && instruction.Operands[1] is LocalVariable source ? source.Type!
                    : target.Name=="X9"?original.Type!:t.SystemUInt64Type;
                instruction.SetOperand(0,New(target.Name,type));
            }
            if(instruction.Operands.Any(o=>o is MemoryOperand))
                Assert.That(ScalarMemoryRecovery.TryLift(instruction,8),Is.True);
            code.Add(instruction);
        }
        for(var i=0;i<regs.Length;i++)
        for(var half=0;half<2;half++)
            code.Add(new(-1,OpCode.Move,new ArrayAccess(parameters[2],new Immediate(i*2+half)),variables[$"V{regs[i]}"+(half==0?"":"_H")]));
        var delta=New("delta",t.SystemUInt64Type);
        code.Add(new(-1,OpCode.Subtract,delta,variables["X9"],original){IntegerArithmeticWidth=64});
        code.Add(new(-1,OpCode.Move,new ArrayAccess(parameters[2],new Immediate(regs.Length*2)),delta));
        code.Add(new(-1,OpCode.Return));
        for(var i=0;i<code.Count;i++)code[i].Index=i;
        method.ControlFlowGraph=new(code);
        IntegerWordExtractionRecovery.Run(method);
        Assert.That(method.ControlFlowGraph.Instructions.Any(i=>i.OpCode==OpCode.ExtractIntegerWord),Is.False);
        var run=new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        foreach(var row in rows)
        {
            var memory=Convert.FromHexString(row.GetProperty("memory").GetString()!);
            var input=Convert.FromHexString(row.GetProperty("inputs").GetString()!);
            var values=Enumerable.Range(0,input.Length/8).Select(i=>BitConverter.ToUInt64(input,i*8)).ToArray();
            var output=new ulong[regs.Length*2+1];run.Invoke(null,[memory,values,output]);
            Assert.That(memory,Is.EqualTo(Convert.FromHexString(row.GetProperty("resultMemory").GetString()!)));
            var expected=Convert.FromHexString(row.GetProperty("result").GetString()!);
            Assert.That(output.Take(regs.Length*2).SelectMany(BitConverter.GetBytes),Is.EqualTo(expected));
            Assert.That(output[^1],Is.EqualTo(row.GetProperty("delta").GetUInt64()));
        }
    }

    [TestCase(0x0D010000U)] // Rm is reserved in the no-writeback encoding.
    [TestCase(0x0D004400U)] // Halfword scale with odd size.
    [TestCase(0x0D008800U)] // Word/doubleword scale with size<1> set.
    [TestCase(0x0D009400U)] // Doubleword with S set.
    [TestCase(0x0D00C000U)] // Replicate is load-only.
    [TestCase(0x0D40D000U)] // Replicate with S set.
    [TestCase(0x8D400000U)] // Fixed bit 31 must be zero.
    [TestCase(0x2D400000U)] // Fixed bit 29 must be zero.
    public void ReservedSingleStructureEncodingIsNotAccepted(uint word)
    {
        var t=_app.SystemTypes;
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Tests","InvalidStructured"+Guid.NewGuid().ToString("N"),t.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Run",t.SystemVoidType,MethodAttributes.Public|MethodAttributes.Static);
        List<Instruction> body=[];
        Assert.That(Arm64StructuredMemoryLifter.TryLift(word,0x9000,method,(address,op,operands)=>
        {
            var instruction=new Instruction(body.Count,op,operands){Address=address};
            body.Add(instruction); return instruction;
        }),Is.False);
        Assert.That(body,Is.Empty);
    }

    [Test]
    public void SingleStructureStackWritebackRetainsOriginalAddressAndExactTransferSize()
    {
        var t=_app.SystemTypes;
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Tests","StackStructured"+Guid.NewGuid().ToString("N"),t.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Run",t.SystemVoidType,MethodAttributes.Public|MethodAttributes.Static);
        // LD4 {V30.D,V31.D,V0.D,V1.D}[1],[SP],#32; encoding is assembled and
        // executed in the CPU fixture with X9 as base, then only Rn is changed.
        var row=Evidence.Value.Values.SelectMany(v=>v).First(r=>r.GetProperty("operation").GetString()=="ld4 {v0.d,v1.d,v2.d,v3.d}[1],[x9],#32");
        var word=(row.GetProperty("word").GetUInt32()&~0x3FFU)|0x3FEU;
        List<Instruction> body=[];
        Assert.That(Arm64StructuredMemoryLifter.TryLift(word,0x91234,method,(address,op,operands)=>
        {
            var instruction=new Instruction(body.Count,op,operands){Address=address};
            body.Add(instruction); return instruction;
        }),Is.True);
        Assert.That(body.All(i=>i.Address==0x91234),Is.True);
        Assert.That(body.Count(i=>i.Operands.Any(o=>o is StackOffset)),Is.EqualTo(4));
        Assert.That(body.Where(i=>i.Operands.Any(o=>o is StackOffset)).Select(i=>i.MemoryAccessSize),Is.All.EqualTo(8));
        Assert.That(body[^1].OpCode,Is.EqualTo(OpCode.ShiftStack));
        Assert.That(((Immediate)body[^1].Operands[0]).Value,Is.EqualTo(32));
        Assert.That(body.Where(i=>i.Destination is Register r && r.Name.EndsWith("_H")).Select(i=>((Register)i.Destination!).Name),
            Is.EquivalentTo(new[]{"V30_H","V31_H","V0_H","V1_H"}));
    }
}
