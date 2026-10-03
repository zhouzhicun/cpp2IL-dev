using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class ScalarAbsoluteDifferenceTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load()
    {
        _app = TestGameLoader.LoadSimple2019Game();
        BindAbsoluteMetadata(_app);
    }

    internal static void BindAbsoluteMetadata(ApplicationAnalysisContext app, AggregateExecutionHarness? harness = null)
    {
        var math = app.AllTypes.First(t => t.FullName == "System.Math");
        foreach (var type in new[] { app.SystemTypes.SystemSingleType, app.SystemTypes.SystemDoubleType })
        {
            var absolute = math.Methods.FirstOrDefault(m => m.Name == "Abs" && m.Parameters.Count == 1
                && m.Parameters[0].ParameterType.FullName == type.FullName);
            if (absolute == null)
            {
                absolute = new InjectedMethodAnalysisContext(math, "Abs", type, MethodAttributes.Public | MethodAttributes.Static, [type]);
                math.Methods.Add(absolute);
            }
            if (harness != null)
            {
                var facade = harness.Method(absolute);
                facade.CilMethodBody = new CilMethodBody();
                facade.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
                facade.CilMethodBody.Instructions.Add(CilOpCodes.Call, facade.DeclaringModule!.DefaultImporter.ImportMethod(
                    typeof(Math).GetMethod("Abs", [type.FullName == "System.Single" ? typeof(float) : typeof(double)])!));
                facade.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
            }
        }
    }

    [TestCase(false, 9, 0, 1)]
    [TestCase(false, 3, 17, 28)]
    [TestCase(true, 8, 4, 31)]
    [TestCase(true, 1, 1, 0)]
    public void NativeAbsoluteDifferenceReadsBothEncodedSources(bool wide, int rd, int rn, int rm)
    {
        var type = wide ? _app.SystemTypes.SystemDoubleType : _app.SystemTypes.SystemSingleType;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Distance" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static, type, type);
        var bytes = BitConverter.GetBytes((wide ? 0x7EE0D400U : 0x7EA0D400U) | (uint)rm << 16 | (uint)rn << 5 | (uint)rd);
        method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
        List<Instruction> body = [];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        var difference = body.Single(i => i.OpCode == OpCode.Subtract);
        Assert.That(((Register)difference.Operands[1]).Name, Is.EqualTo("V" + rn));
        Assert.That(((Register)difference.Operands[2]).Name, Is.EqualTo("V" + rm), "Rm is encoded in bits 20:16 independently of Rn");
        body.Add(new(body.Count, OpCode.Return, new Register(null, "V" + rd)));
        method.ParameterOperands = [new Register(null, "V" + rn), new Register(null, "V" + rm)];
        method.AnalysisWarnings = []; method.ControlFlowGraph = new(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method); LocalVariables.ResolveTypesAndFields(method);
        SsaForm.Remove(method); LocalVariables.RemoveUnused(method);
        var harness = new AggregateExecutionHarness(_app);
        BindAbsoluteMetadata(_app, harness);
        var run = harness.Emit(method).GetMethod("Run")!;
        foreach (var (a, b) in new[] { (10.0, 1.0), (-3.0, 7.0), (0.25, 0.75), (-0.0, 0.0) })
        {
            object first = wide ? (object)a : (float)a;
            object second = wide ? (object)b : (float)b;
            object expected = wide ? (object)Math.Abs(a - b) : Math.Abs((float)a - (float)b);
            Assert.That(run.Invoke(null, [first, second]), Is.EqualTo(expected));
        }
    }
}
