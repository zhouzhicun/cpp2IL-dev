using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
namespace Cpp2IL.Core.Tests.Analysis;
public class FloatingArithmeticIdentityTests
{
    private ApplicationAnalysisContext _app=null!;
    [OneTimeSetUp]public void Load()=>_app=TestGameLoader.LoadSimple2019Game();
    [MethodImpl(MethodImplOptions.NoInlining|MethodImplOptions.NoOptimization)]private static float Single(float a,float b,bool sub)=>sub?a-b:a+b;
    [MethodImpl(MethodImplOptions.NoInlining|MethodImplOptions.NoOptimization)]private static double Double(double a,double b,bool sub)=>sub?a-b:a+b;
    [Test,Combinatorial]
    public void NativeZeroAdditionAndSubtractionRemainIeeeOperations([Values]bool wide,[Values]bool sub,[Values]bool early)
    {
        var t=_app.SystemTypes;var scalar=wide?t.SystemDoubleType:t.SystemSingleType;
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","FloatIdentity"+Guid.NewGuid().ToString("N"),t.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Run",scalar,MethodAttributes.Public|MethodAttributes.Static,scalar);
        uint move=wide?0x9e6703e1U:0x1e2703e1U;uint operation=(wide?0x1e612800U:0x1e212800U)+(sub?0x1000U:0U);
        var native=Disassembler.Disassemble(new[]{move,operation}.SelectMany(BitConverter.GetBytes).ToArray(),0xc000).ToList();var body=new List<Instruction>();
        for(var i=0;i<native.Count;i++)new NewArmV8InstructionSet().ConvertInstructionStatement(native[i],native,i,body,[],method);
        var arithmetic=body.Single(i=>i.OpCode==(sub?OpCode.Subtract:OpCode.Add));
        Assert.That(typeof(Instruction).GetField("FloatingArithmeticWidth")?.GetValue(arithmetic),Is.EqualTo(wide?64:32));
        if(early){arithmetic.SetOperand(2,new Immediate(0));var g=new ISILControlFlowGraph(body);ConstantFolder.Run(g);Assert.That(arithmetic.OpCode,Is.EqualTo(sub?OpCode.Subtract:OpCode.Add));}
        body.Add(new(body.Count,OpCode.Return,new Register(null,"V0")));method.ParameterOperands=[new Register(null,"V0")];method.AnalysisWarnings=[];
        method.ControlFlowGraph=new(body);method.DominatorInfo=new(method.ControlFlowGraph);SsaForm.Build(method);LocalVariables.CreateAll(method);LocalVariables.ResolveTypesAndFields(method);
        for(var i=0;i<3;i++){SsaSimplifier.Run(method);ConstantFolder.Run(method);DeadCodeEliminator.Run(method);}SsaForm.Remove(method);FloatLiteralRecovery.Run(method);CopyCoalescer.Run(method);LocalVariables.RemoveUnused(method);
        var run=new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;var random=new Random(394);var bytes=new byte[8];
        ulong[] edges=[0,0x8000000080000000,0x7ff000007f800000,0xfff00000ff800000,0x7ff000007f800001,0xfff00000ff800001,0x7ff123457fc01234,ulong.MaxValue];
        for(var i=0;i<2000;i++)
        {
            random.NextBytes(bytes);var bits=i<edges.Length?edges[i]:BitConverter.ToUInt64(bytes);object value=wide?(object)BitConverter.Int64BitsToDouble((long)bits):BitConverter.Int32BitsToSingle((int)bits);
            object expected=wide?(object)Double((double)value,0d,sub):Single((float)value,0f,sub);var actual=run.Invoke(null,[value])!;
            Assert.That(AggregateExecutionHarness.Bits(actual),Is.EqualTo(AggregateExecutionHarness.Bits(expected)), $"{wide}/{sub}/{early}/{i}");
        }
    }
    [TestCase(false)] [TestCase(true)]
    public void NativeNegationOfZeroKeepsNegativeZeroBeforeTypeInference(bool wide)
    {
        var t=_app.SystemTypes;var type=wide?t.SystemDoubleType:t.SystemSingleType;var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","NegateZero",t.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Run",type,MethodAttributes.Public|MethodAttributes.Static);
        var native=Disassembler.Disassemble(new[]{wide?0x9e6703e0U:0x1e2703e0U,wide?0x1e614000U:0x1e214000U}.SelectMany(BitConverter.GetBytes).ToArray(),0xc000).ToList();var body=new List<Instruction>();
        for(var i=0;i<native.Count;i++)new NewArmV8InstructionSet().ConvertInstructionStatement(native[i],native,i,body,[],method);
        body.Add(new(body.Count,OpCode.Return,new Register(null,"V0")));method.ParameterOperands=[];method.AnalysisWarnings=[];method.ControlFlowGraph=new(body);method.DominatorInfo=new(method.ControlFlowGraph);
        SsaForm.Build(method);LocalVariables.CreateAll(method);SsaSimplifier.Run(method);ConstantFolder.Run(method);LocalVariables.ResolveTypesAndFields(method);FloatLiteralRecovery.Run(method);SsaForm.Remove(method);CopyCoalescer.Run(method);LocalVariables.RemoveUnused(method);
        var run=new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        Assert.That(AggregateExecutionHarness.Bits(run.Invoke(null,[])!),Is.EqualTo(wide?long.MinValue:(long)int.MinValue));
    }
    [MethodImpl(MethodImplOptions.NoInlining|MethodImplOptions.NoOptimization)]private static float SingleOp(float a,float b,string op)=>op=="add"?a+b:op=="sub"?a-b:a*b;
    [MethodImpl(MethodImplOptions.NoInlining|MethodImplOptions.NoOptimization)]private static double DoubleOp(double a,double b,string op)=>op=="add"?a+b:op=="sub"?a-b:a*b;
    [Test,Combinatorial]
    public void NativeFloatingOperationsInterpretGpSourcesAsBits([Values]bool wide,[Values("add","sub","mul","neg")]string op)
    {
        var t=_app.SystemTypes;var scalar=wide?t.SystemDoubleType:t.SystemSingleType;var integer=wide?t.SystemUInt64Type:t.SystemUInt32Type;
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","FloatGp"+Guid.NewGuid().ToString("N"),t.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Run",scalar,MethodAttributes.Public|MethodAttributes.Static,scalar,integer);
        uint operation=op switch{"add"=>0x1e212800U,"sub"=>0x1e213800U,"mul"=>0x1e210800U,_=>0x1e214020U};if(wide)operation|=0x400000U;
        var native=Disassembler.Disassemble(new[]{wide?0x9e670001U:0x1e270001U,operation}.SelectMany(BitConverter.GetBytes).ToArray(),0xc000).ToList();var body=new List<Instruction>();
        for(var i=0;i<native.Count;i++)new NewArmV8InstructionSet().ConvertInstructionStatement(native[i],native,i,body,[],method);
        body.Add(new(body.Count,OpCode.Return,new Register(null,"V0")));method.ParameterOperands=[new Register(null,"V0"),new Register(null,"X0")];method.AnalysisWarnings=[];method.ControlFlowGraph=new(body);method.DominatorInfo=new(method.ControlFlowGraph);
        SsaForm.Build(method);LocalVariables.CreateAll(method);LocalVariables.ResolveTypesAndFields(method);for(var i=0;i<3;i++){SsaSimplifier.Run(method);ConstantFolder.Run(method);DeadCodeEliminator.Run(method);}SsaForm.Remove(method);CopyCoalescer.Run(method);LocalVariables.RemoveUnused(method);
        var run=new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;var random=new Random(394);var bytes=new byte[8];ulong[] edges=[0,ulong.MaxValue,0x8000000080000000,0x7ff000007f800001,0xfff00000ff800001,0x7ff123457fc05678];
        for(var i=0;i<2000;i++)
        {
            random.NextBytes(bytes);var a=BitConverter.ToUInt64(bytes);random.NextBytes(bytes);var b=i<edges.Length?edges[i]:BitConverter.ToUInt64(bytes);
            object input=wide?(object)BitConverter.Int64BitsToDouble((long)a):BitConverter.Int32BitsToSingle((int)a);object other=wide?(object)BitConverter.Int64BitsToDouble((long)b):BitConverter.Int32BitsToSingle((int)b);
            long expected=op=="neg"?wide?unchecked((long)(b^0x8000000000000000UL)):unchecked((int)((uint)b^0x80000000U))
                :wide?BitConverter.DoubleToInt64Bits(DoubleOp((double)input,(double)other,op)):BitConverter.SingleToInt32Bits(SingleOp((float)input,(float)other,op));
            Assert.That(AggregateExecutionHarness.Bits(run.Invoke(null,[input,wide?(object)b:(uint)b])!),Is.EqualTo(expected),$"{wide}/{op}/{i}");
        }
    }
    [TestCase(OpCode.Add)] [TestCase(OpCode.Subtract)] [TestCase(OpCode.Multiply)] [TestCase(OpCode.Negate)]
    public void ManagedFloatingTypesAlsoPreventIntegerIdentities(OpCode op)
    {
        var t=_app.SystemTypes;var input=new LocalVariable("input",new Register(null,"INPUT"),t.SystemSingleType);var result=new LocalVariable("result",new Register(null,"RESULT"),t.SystemSingleType);
        var i=new Instruction(0,op,op==OpCode.Negate?[result,new Immediate(0)]:[result,input,new Immediate(op==OpCode.Multiply?1:0)]);
        Assert.That(ConstantFolder.Run(new ISILControlFlowGraph([i])),Is.False);Assert.That(i.OpCode,Is.EqualTo(op));
    }
    [Test]public void ChangingOpcodeClearsFloatingDomain(){var i=new Instruction(0,OpCode.Add);typeof(Instruction).GetField("FloatingArithmeticWidth")?.SetValue(i,32);i.OpCode=OpCode.Move;Assert.That(typeof(Instruction).GetField("FloatingArithmeticWidth")?.GetValue(i),Is.EqualTo(0));}
}
