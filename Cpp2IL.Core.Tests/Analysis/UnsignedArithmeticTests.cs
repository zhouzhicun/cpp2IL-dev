using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class UnsignedArithmeticTests
{
    [TestCase(false,true),TestCase(true,false),TestCase(false,false),TestCase(true,true)]
    public void ZeroDivisorPathUsesTheEffectiveArithmeticStackWidth(bool sourceWide,bool operationWide)
    {
        var app=TestGameLoader.LoadSimple2019Game();var t=app.SystemTypes;
        var inputType=sourceWide?t.SystemUInt64Type:t.SystemUInt32Type;
        var outputType=operationWide?t.SystemUInt64Type:t.SystemUInt32Type;
        var owner=new InjectedTypeAnalysisContext(app.Assemblies.First(),"Tests","DivisionWidth",t.SystemObjectType,System.Reflection.TypeAttributes.Public);
        var method=owner.InjectMethodContext("Run",outputType,System.Reflection.MethodAttributes.Public|System.Reflection.MethodAttributes.Static,inputType,inputType);
        var p=method.Parameters.Select((v,i)=>new LocalVariable(v.ParameterName,new Register(null,"P"+i),inputType){ParameterIndex=i}).ToArray();
        var result=new LocalVariable("result",new Register(null,"RESULT"),outputType);
        method.Locals=[..p,result];method.ParameterLocals=[..p];method.AnalysisWarnings=[];
        method.ControlFlowGraph=new([new(0,OpCode.DivideUnsigned,result,p[0],p[1]){IntegerArithmeticWidth=operationWide?64:32},new(1,OpCode.Return,result)]);
        var run=new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        var il=method.GetExtraData<MethodDefinition>("AsmResolverMethod")!.CilMethodBody!.Instructions;
        // Both branches must leave the same I4/I8 stack category, regardless of source-local type.
        var zero=il.Single(i=>i.OpCode.Code is CilCode.Ldc_I4_0 or CilCode.Ldc_I8);
        Assert.That(zero.OpCode.Code,Is.EqualTo(operationWide?CilCode.Ldc_I8:CilCode.Ldc_I4_0));
        foreach(var a in new ulong[]{0,17,0x80000000,0xFFFFFFFF,0x100000007,ulong.MaxValue})
        foreach(var b in new ulong[]{0,1,7,0x100000000})
        {
            var inputA=sourceWide?a:(uint)a;var inputB=sourceWide?b:(uint)b;
            var dividend=operationWide?inputA:(uint)inputA;var divisor=operationWide?inputB:(uint)inputB;
            object argA=sourceWide?(object)a:(uint)a;object argB=sourceWide?(object)b:(uint)b;
            var expected=divisor==0?0:dividend/divisor;
            Assert.That(run.Invoke(null,[argA,argB]),Is.EqualTo(operationWide?(object)expected:(uint)expected));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void GeneratedDivisionRunsOnClrIncludingZeroAndHighBits(bool wide)
    {
        var assembly = new AssemblyDefinition("UnsignedTest" + Guid.NewGuid().ToString("N"), new Version(1, 0, 0, 0));
        var module = new ModuleDefinition("UnsignedTest.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module);
        var owner = new TypeDefinition("Tests", "Arithmetic", TypeAttributes.Public | TypeAttributes.Class);
        owner.BaseType = module.CorLibTypeFactory.Object.ToTypeDefOrRef();
        module.TopLevelTypes.Add(owner);
        var type = wide ? module.CorLibTypeFactory.UInt64 : module.CorLibTypeFactory.UInt32;
        var method = new MethodDefinition("Divide", MethodAttributes.Public | MethodAttributes.Static, MethodSignature.CreateStatic(type, [type, type]));
        owner.Methods.Add(method);
        method.CilMethodBody = new CilMethodBody();
        var il = method.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1);
        UnsignedDivisionEmission.Emit(il, wide);
        il.Add(CilOpCodes.Ret);
        using var stream = new MemoryStream();
        module.Write(stream);
        var loaded = System.Reflection.Assembly.Load(stream.ToArray()).GetType("Tests.Arithmetic")!.GetMethod("Divide")!;
        var values = new ulong[] { 0, 1, 7, 10, 0x80000000, uint.MaxValue, 0x8000000000000001UL, ulong.MaxValue };
        foreach (var a in values)
        foreach (var b in values)
        {
            if (wide)
            {
                var run = loaded.CreateDelegate<Func<ulong, ulong, ulong>>();
                Assert.That(run(a, b), Is.EqualTo(b == 0 ? 0 : a / b), $"{a:X}/{b:X}");
            }
            else
            {
                var run = loaded.CreateDelegate<Func<uint, uint, uint>>();
                Assert.That(run((uint)a, (uint)b), Is.EqualTo((uint)b == 0 ? 0 : (uint)a / (uint)b), $"{(uint)a:X}/{(uint)b:X}");
            }
        }
    }

    [TestCase(32, -1L, 9L, 0L)]
    [TestCase(64, long.MinValue, 9L, 0L)]
    [TestCase(32, 0x100000001L, 9L, 1L)]
    [TestCase(64, 0x100000001L, 9L, 0L)]
    public void UnsignedComparisonConstantFoldingHonorsMachineWidth(int width, long left, long right, long expected)
    {
        var result = new LocalVariable("result", new Register(null, "result"));
        var instruction = new Instruction(0, OpCode.CheckLessUnsigned, result, new Immediate(left), new Immediate(right)) { IntegerComparisonWidth = width };
        ConstantFolder.Run(new ISILControlFlowGraph([instruction]));
        Assert.That(((Immediate)instruction.Operands[1]).Value, Is.EqualTo(expected));
    }

    [Test]
    public void LiftedWordMsubTruncatesAllInputsBeforeArithmetic()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "WordMsub", app.SystemTypes.SystemObjectType, System.Reflection.TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", app.SystemTypes.SystemVoidType, System.Reflection.MethodAttributes.Static);
        var arm = Disassembler.Disassemble(BitConverter.GetBytes(0x1B00CD08U), 0).ToList(); // MSUB W8,W8,W0,W19
        var instructions = new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(arm[0], arm, 0, instructions, [], method);
        Assert.That(instructions.Select(i => i.OpCode), Is.EqualTo(new[] { OpCode.Convert, OpCode.Convert, OpCode.Convert, OpCode.Multiply, OpCode.Subtract, OpCode.Convert }));
        Assert.That(instructions.Last().Operands[1], Is.SameAs(app.SystemTypes.SystemUInt32Type), "A W-register write clears the upper 32 bits.");
        Assert.That(instructions.Take(3).All(i => i.Operands[1] == app.SystemTypes.SystemInt32Type), Is.True);
        Assert.That(instructions.Take(3).Select(i => ((Register)i.Operands[2]).Name), Is.EqualTo(new[] { "X8", "X0", "X19" }));
    }

    [Test]
    public void UnsignedInstructionsExposeBothReadOperands()
    {
        var result = new LocalVariable("result", new Register(null, "result"));
        var a = new LocalVariable("a", new Register(null, "a")); var b = new LocalVariable("b", new Register(null, "b"));
        foreach (var opcode in new[] { OpCode.DivideUnsigned, OpCode.CheckLessUnsigned, OpCode.CheckGreaterUnsigned, OpCode.CheckLessOrEqualUnsigned, OpCode.CheckGreaterOrEqualUnsigned })
        {
            var instruction = new Instruction(0, opcode, result, a, b);
            Assert.That(instruction.Destination, Is.SameAs(result));
            Assert.That(instruction.Sources.ToArray(), Is.EquivalentTo(new IOperand[] { a, b }));
        }
    }
}
