using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class IntegerWordFloatFieldsTests
{
    [TestCase(0, false)] [TestCase(4, false)] [TestCase(0, true)] [TestCase(4, true)]
    public void WordProjectionOfCapturedFloatFieldsPreservesAllBits(int offset, bool nested)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var pairDefinition = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "FloatPair" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        pairDefinition.InjectFieldContext("first", t.SystemSingleType, FieldAttributes.Public);
        pairDefinition.InjectFieldContext("second", t.SystemSingleType, FieldAttributes.Public);
        TypeAnalysisContext pair = new GenericInstanceTypeAnalysisContext(pairDefinition, []);
        if (nested)
        {
            var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Nested" + Guid.NewGuid().ToString("N"),
                t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            owner.InjectFieldContext("inner", pair, FieldAttributes.Public); pair = new GenericInstanceTypeAnalysisContext(owner, []);
        }
        var method = pairDefinition.InjectMethodContext("Run", t.SystemUInt32Type, MethodAttributes.Public | MethodAttributes.Static, pair);
        var captured = new LocalVariable(method.Parameters[0].ParameterName, new(null, "CAPTURED"), pair);
        var word = new LocalVariable("word", new(null, "WORD"), t.SystemUInt32Type);
        method.ControlFlowGraph = new([new(0, OpCode.ExtractIntegerWord, word, t.SystemUInt32Type, captured, new Immediate(offset)), new(1, OpCode.Return, word)]);
        method.Locals = [captured, word]; method.ParameterLocals = [captured]; method.AnalysisWarnings = [];
        Assert.That(IntegerWordExtractionRecovery.Run(method), Is.True);
        Assert.That(method.ControlFlowGraph.Instructions.Count(i => i.OpCode == OpCode.BitCast), Is.EqualTo(1));
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        var random = new Random(2117);
        uint[] edges = [0, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc12345, 0x7f812345, 1, 0xffffffff];
        for (var trial = 0; trial < 256; trial++)
        {
            var first = trial < edges.Length ? edges[trial] : (uint)random.NextInt64(0, 1L << 32);
            var second = trial < edges.Length ? edges[edges.Length - trial - 1] : (uint)random.NextInt64(0, 1L << 32);
            var index = 0;
            var value = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType,
                [BitConverter.Int32BitsToSingle(unchecked((int)first)), BitConverter.Int32BitsToSingle(unchecked((int)second))], ref index);
            Assert.That(run.Invoke(null, [value]), Is.EqualTo(offset == 0 ? first : second));
        }
    }
}
