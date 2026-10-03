using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class VectorIntegerConversionTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [Test, Combinatorial]
    public void NativeConversionKeepsSignednessEveryLaneAndOverlappingSources(
        [Values] bool unsigned, [Values] bool quad, [Values] bool overlap, [Values] bool negate,
        [Values("bits", "pair", "wide", "alias")] string shapeKind, [Values(0, 1)] int laneInHalf)
    {
        var t = _app.SystemTypes; var assembly = _app.Assemblies.First();
        var owner = new InjectedTypeAnalysisContext(assembly, "Independent", "VectorConvert" + Guid.NewGuid().ToString("N"),
            t.SystemObjectType, TypeAttributes.Public);
        TypeAnalysisContext inputType = t.SystemUInt64Type;
        var structure = shapeKind != "bits";
        if (shapeKind == "alias")
        {
            var alias = new TypeAnalysisContext(t.SystemInt64Type.Definition!, t.SystemInt64Type.DeclaringAssembly)
            {
                OverrideName = "Alias" + Guid.NewGuid().ToString("N"), OverrideNamespace = "Independent",
                OverrideAttributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout, OverrideBaseType = t.SystemValueTypeType
            };
            alias.Fields.Clear(); alias.Methods.Clear();
            alias.Fields.Add(new MetadataLayoutTestField("First", t.SystemUInt32Type, FieldAttributes.Public, alias, 0));
            alias.Fields.Add(new MetadataLayoutTestField("FirstAlias", t.SystemUInt32Type, FieldAttributes.Public, alias, 0));
            alias.Fields.Add(new MetadataLayoutTestField("Second", t.SystemInt32Type, FieldAttributes.Public, alias, 4));
            inputType = alias;
        }
        else if (structure)
        {
            var definition = new InjectedTypeAnalysisContext(assembly, "Independent", "Words" + Guid.NewGuid().ToString("N"),
                t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            definition.InjectFieldContext("First", t.SystemUInt32Type, FieldAttributes.Public);
            definition.InjectFieldContext("Second", t.SystemInt32Type, FieldAttributes.Public);
            if (shapeKind == "wide") definition.InjectFieldContext("Unobserved", t.SystemInt64Type, FieldAttributes.Public);
            inputType = new GenericInstanceTypeAnalysisContext(definition, []);
        }
        var method = owner.InjectMethodContext("Run", t.SystemSingleType, MethodAttributes.Public | MethodAttributes.Static,
            inputType, t.SystemUInt64Type);
        var helpers = assembly.GetTypeByFullName(IlGenerator.HelpersFullName)
            ?? assembly.InjectType("Cpp2ILInjected", "Cpp2ILHelpers", t.SystemObjectType, TypeAttributes.Public);
        foreach (var (name, arity) in Cpp2IL.Core.Utils.SimdHelperCatalog.Helpers)
            if (helpers.Methods.All(m => m.Name != name))
                helpers.Methods.Add(new InjectedMethodAnalysisContext(helpers, name, t.SystemObjectType, MethodAttributes.Static,
                    Enumerable.Repeat(t.SystemObjectType, arity).ToArray()));
        var rd = overlap ? 1U : 2U; var shape = quad ? 0x40000000U : 0U;
        var words = new List<uint>();
        if (negate) words.Add(0x2EA0B800U | shape | 1U << 5 | 1U);
        words.Add(0x0E21D800U | shape | (unsigned ? 0x20000000U : 0U) | 1U << 5 | rd);
        var bytes = words.SelectMany(BitConverter.GetBytes).ToArray(); method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
        List<Instruction> body = [];
        for (var i = 0; i < native.Count; i++) new NewArmV8InstructionSet().ConvertInstructionStatement(native[i], native, i, body, [], method);
        Assert.That(body.Any(i => i.OpCode == OpCode.NotImplemented), Is.False);
        var output = new Register(null, "OBSERVED");
        body.Add(new(-1, OpCode.Call, helpers.Methods.Single(m => m.Name == "SimdEXTRACTS2"), output,
            new Register(null, $"V{rd}"), new Immediate(laneInHalf + (quad ? 2 : 0))));
        body.Add(new(-1, OpCode.Return, output));
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ParameterOperands = [new Register(null, "V1"), new Register(null, "V1_H")]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method);
        for (var pass = 0; pass < 4; pass++)
        {
            LocalVariables.ResolveTypesAndFields(method); IntegerWordExtractionRecovery.Run(method);
            PackedFloatSnapshotRecovery.Run(method); SsaSimplifier.Run(method); DeadCodeEliminator.Run(method);
        }
        Assert.That(method.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.ExtractIntegerWord || i.IsCall), Is.False,
            "proved conversion must become scalar CIL, without an executable helper fallback");
        SsaForm.Remove(method); CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        ulong[] inputs = [0, 0x7FFFFFFF80000000, 0x80000000FFFFFFFF, 0xFFFFFFFF00000001, 0x7FC0000101000001];
        foreach (var bits in inputs)
        {
            var highBits = ~bits;
            var raw = (uint)((quad ? highBits : bits) >> (laneInHalf * 32));
            if (negate) raw = unchecked(0U - raw);
            var expected = unsigned ? (float)raw : unchecked((int)raw);
            object input = bits;
            if (structure)
            {
                input = Activator.CreateInstance(run.GetParameters()[0].ParameterType)!;
                input.GetType().GetField("First")!.SetValue(input, (uint)bits);
                input.GetType().GetField("Second")!.SetValue(input, unchecked((int)(bits >> 32)));
            }
            var actual = (float)run.Invoke(null, [input, highBits])!;
            Assert.That(BitConverter.SingleToInt32Bits(actual), Is.EqualTo(BitConverter.SingleToInt32Bits(expected)), $"bits={bits:X16}");
        }
    }

    [TestCase(0x0E61D800U)] [TestCase(0x4E61D800U)] [TestCase(0x0F21E400U)]
    [TestCase(0x2E20B800U)] [TestCase(0x2E60B800U)] [TestCase(0x6EE0B800U)]
    public void OtherWidthsAndScaledConversionsDoNotUseWordSemantics(uint word)
    {
        var method = _app.AllTypes.First(t => t.Methods.Count > 0).Methods[0];
        Assert.That(Arm64VectorWordLifter.TryLift(word, 0, method, (_, _, _) => throw new Exception("unexpected emission")), Is.False);
    }
}
