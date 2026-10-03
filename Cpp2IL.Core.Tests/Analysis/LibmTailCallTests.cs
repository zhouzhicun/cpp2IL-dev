using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class LibmTailCallTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [Test, Combinatorial]
    public void BranchAndBranchLinkUseTheSameFloatingPrototype(
        [Values("sinf", "sin", "exp2f", "exp2", "fmodf", "fmod")] string import, [Values] bool tail)
    {
        const ulong target = 0x800;
        var t = _app.SystemTypes; var single = import.EndsWith('f'); var exponent = import.StartsWith("exp2"); var remainder = import.StartsWith("fmod");
        var scalar = single ? t.SystemSingleType : t.SystemDoubleType;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "MathCall" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", scalar, MethodAttributes.Public | MethodAttributes.Static,
            remainder ? [scalar, scalar] : [scalar]);
        method.ParameterOperands = remainder ? [new Register(null, "V0"), new Register(null, "V1")] : [new Register(null, "V0")];
        method.AnalysisWarnings = [];
        _app.PutExtraData("Arm64ImportNames", new ConcurrentDictionary<ulong, string?>([new(target, import)]));
        var harness = new AggregateExecutionHarness(_app);
        if (!remainder)
        {
            var math = _app.AllTypes.First(x => x.FullName == "System.Math"); var name = exponent ? "Pow" : "Sin"; var arity = exponent ? 2 : 1;
            var callee = math.Methods.FirstOrDefault(m => m.IsStatic && m.Name == name && m.Parameters.Count == arity
                && m.Parameters.All(p => p.ParameterType.FullName == "System.Double"));
            if (callee == null)
            {
                callee = new InjectedMethodAnalysisContext(math, name, t.SystemDoubleType, MethodAttributes.Public | MethodAttributes.Static,
                    Enumerable.Repeat<TypeAnalysisContext>(t.SystemDoubleType, arity).ToArray());
                math.Methods.Add(callee);
            }
            var bound = harness.Method(callee); bound.CilMethodBody = new CilMethodBody();
            for (var i = 0; i < arity; i++) bound.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, bound.Parameters[i]);
            bound.CilMethodBody.Instructions.Add(CilOpCodes.Call, bound.DeclaringModule!.DefaultImporter.ImportMethod(
                typeof(Math).GetMethod(name, Enumerable.Repeat(typeof(double), arity).ToArray())!));
            bound.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        uint[] words = tail ? [0x14000200] : [0x94000200, 0xD65F03C0];
        var bytes = words.SelectMany(BitConverter.GetBytes).ToArray(); method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0).ToList(); var body = new List<Instruction>();
        for (var i = 0; i < native.Count; i++) new NewArmV8InstructionSet().ConvertInstructionStatement(native[i], native, i, body, [], method);
        Assert.That(body.Any(i => i.OpCode == OpCode.ReadCallResult), Is.False);
        Assert.That(body.Last().Operands, Has.Count.EqualTo(1));
        Assert.That(body.Last().Operands[0], Is.TypeOf<Register>());
        Assert.That(((Register)body.Last().Operands[0]).Name, Is.EqualTo("V0"));
        if (!remainder)
        {
            var call = body.Single(i => i.OpCode == OpCode.Call);
            Assert.That(call.HasSignatureArguments, Is.True);
            Assert.That(body.Count(i => i.OpCode == OpCode.Convert), Is.EqualTo(single ? 1 : 0));
        }
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ControlFlowGraph = new ISILControlFlowGraph(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method); LocalVariables.ResolveTypesAndFields(method);
        DeadCodeEliminator.Run(method); SsaForm.Remove(method); CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
        var run = harness.Emit(method).GetMethod("Run")!;
        double[] inputs = [0, -0d, 0.5, -0.5, 1, -1, 2.3, -19.75, 88.3, double.NaN, double.PositiveInfinity, double.NegativeInfinity];
        foreach (var x in inputs)
        {
            object input = single ? (object)(float)x : x;
            var argument = Convert.ToDouble(input);
            object[] args = remainder ? [input, single ? (object)2.75f : 2.75d] : [input];
            var actual = run.Invoke(null, args)!;
            var expected = remainder ? argument % 2.75d : exponent ? Math.Pow(2d, argument) : Math.Sin(argument);
            if (double.IsNaN(expected)) Assert.That(Convert.ToDouble(actual), Is.NaN);
            else if (single) Assert.That(BitConverter.SingleToInt32Bits((float)actual), Is.EqualTo(BitConverter.SingleToInt32Bits((float)expected)));
            else Assert.That(BitConverter.DoubleToInt64Bits((double)actual), Is.EqualTo(BitConverter.DoubleToInt64Bits(expected)));
        }
    }

    [TestCase("round")] [TestCase("roundf")] [TestCase("fmin")] [TestCase("fminf")]
    [TestCase("fmax")] [TestCase("fmaxf")] [TestCase("unknown")]
    public void DifferentRoundingAndNanContractsAreNotPlainMathAliases(string import)
    {
        var method = _app.AllTypes.First(t => t.Methods.Count > 0).Methods[0];
        _app.PutExtraData("Arm64ImportNames", new ConcurrentDictionary<ulong, string?>([new(0x800, import)]));
        Assert.That(LibmIntrinsics.Describe(method, 0x800), Is.Null);
    }
}
