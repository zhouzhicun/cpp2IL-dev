using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.InstructionSets;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class PackedFloatInsertTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase(1, 0, false, 0, 10f)] [TestCase(1, 0, false, 1, 30f)]
    [TestCase(0, 1, false, 0, 40f)] [TestCase(0, 1, false, 1, 20f)]
    [TestCase(1, 0, true, 0, 10f)] [TestCase(1, 0, true, 1, 10f)]
    [TestCase(0, 1, true, 0, 20f)] [TestCase(0, 1, true, 1, 20f)]
    public void NativeInsertCapturesSourcesAndKeepsTheUntouchedLane(int targetLane, int sourceLane, bool self, int outputLane, float expected)
    {
        var t = _app.SystemTypes; var assembly = _app.Assemblies.First();
        var vector = new InjectedTypeAnalysisContext(assembly, "Independent", "InsertPair" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        vector.InjectFieldContext("x", t.SystemSingleType, FieldAttributes.Public).Offset = 0;
        vector.InjectFieldContext("y", t.SystemSingleType, FieldAttributes.Public).Offset = 4;
        var array = new SzArrayTypeAnalysisContext(new GenericInstanceTypeAnalysisContext(vector, []));
        Assert.That(Cpp2IL.Core.Utils.Arm64HfaLayout.Get(array.ElementType), Has.Count.EqualTo(2));
        var method = vector.InjectMethodContext("Run", t.SystemSingleType, MethodAttributes.Public | MethodAttributes.Static, array);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "INPUT"), array);
        var left = new LocalVariable("left", new Register(null, "LEFT")); var right = new LocalVariable("right", new Register(null, "RIGHT"));
        var result = new LocalVariable("result", new Register(null, "RESULT"));
        var scalar = new LocalVariable("scalar", new Register(null, "SCALAR"), t.SystemSingleType);
        var helpers = assembly.GetTypeByFullName(IlGenerator.HelpersFullName)
            ?? assembly.InjectType("Cpp2ILInjected", "Cpp2ILHelpers", t.SystemObjectType, TypeAttributes.Public);
        foreach (var (name, arity) in Cpp2IL.Core.Utils.SimdHelperCatalog.Helpers)
            if (helpers.Methods.All(m => m.Name != name))
                helpers.Methods.Add(new InjectedMethodAnalysisContext(helpers, name, t.SystemObjectType, MethodAttributes.Static,
                    Enumerable.Repeat(t.SystemObjectType, arity).ToArray()));
        var word = 0x6E040400U | (uint)targetLane << 19 | (uint)sourceLane << 13 | (self ? 1U : 2U) << 5 | 1U;
        var bytes = BitConverter.GetBytes(word); method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
        List<Instruction> lifted = [];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, lifted, [], method);
        var insert = lifted.Single(i => i.IsCall && i.Operands[0] is MethodAnalysisContext { Name: "SimdINSERTS4" });
        Assert.That(lifted.Any(i => i.Destination is Register { Name: "V1_H" }), Is.False, "INS must not zero the preserved upper half");
        insert.SetOperand(1, result); insert.SetOperand(2, left); insert.SetOperand(3, self ? left : right);
        Instruction Read(LocalVariable local, int index) => new(-1, OpCode.Move, local, new ArrayAccess(input, new Immediate(index)))
            { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, false) };
        method.ControlFlowGraph = new([Read(left, 0), Read(right, 1), insert,
            new(-1, OpCode.Call, helpers.Methods.Single(m => m.Name == "SimdEXTRACTS2"), scalar, result, new Immediate(outputLane)), new(-1, OpCode.Return, scalar)]);
        method.Locals = [input, left, right, result, scalar]; method.ParameterLocals = [input]; method.AnalysisWarnings = [];
        Assert.That(PackedFloatSnapshotRecovery.Run(method), Is.True);
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!; var values = Array.CreateInstance(element, 2);
        for (var i = 0; i < 2; i++)
        {
            var value = Activator.CreateInstance(element)!;
            element.GetField("x")!.SetValue(value, 10f + 20f * i); element.GetField("y")!.SetValue(value, 20f + 20f * i); values.SetValue(value, i);
        }
        Assert.That(run.Invoke(null, [values]), Is.EqualTo(expected));
    }
}
