using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class IntegerWordWideningEmissionTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private (MethodAnalysisContext Method, LocalVariable Input, LocalVariable Result) Method(bool unsignedSource, bool unsignedResult, bool parameter)
    {
        var t = _app.SystemTypes;
        var source = unsignedSource ? t.SystemUInt32Type : t.SystemInt32Type;
        var target = unsignedResult ? t.SystemUInt64Type : t.SystemInt64Type;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "WordWiden" + Guid.NewGuid().ToString("N"),
            t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", target, MethodAttributes.Public | MethodAttributes.Static,
            parameter ? [source] : []);
        var input = new LocalVariable(parameter ? method.Parameters[0].ParameterName : "literal", new(null, "INPUT"), source);
        var result = new LocalVariable("result", new(null, "RESULT"), target);
        method.ParameterLocals = parameter ? [input] : []; method.Locals = [input, result]; method.AnalysisWarnings = [];
        return (method, input, result);
    }

    [Test, Combinatorial]
    public void SourceSignednessDeterminesWideningIndependentOfDestination(
        [Values] bool unsignedSource, [Values] bool unsignedResult, [Values] bool explicitSource)
    {
        var (method, input, result) = Method(unsignedSource, unsignedResult, true);
        var convert = explicitSource
            ? new Instruction(0, OpCode.Convert, result, result.Type!, input, input.Type!)
            : new Instruction(0, OpCode.Convert, result, result.Type!, input);
        method.ControlFlowGraph = new([convert, new(1, OpCode.Return, result)]);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var random = new Random(17371);
        uint[] edges = [0, 1, 0x7FFFFFFF, 0x80000000, 0x89ABCDEF, 0xFFFFFFFF];
        for (var i = 0; i < 128; i++)
        {
            var bits = i < edges.Length ? edges[i] : (uint)random.NextInt64(0, 1L << 32);
            object value = unsignedSource ? (object)bits : unchecked((int)bits);
            var sourceValue = unsignedSource ? (long)bits : unchecked((int)bits);
            object expected = unsignedResult ? (object)unchecked((ulong)sourceValue) : sourceValue;
            Assert.That(run.Invoke(null, [value]), Is.EqualTo(expected), $"{unsignedSource}/{unsignedResult}/{explicitSource}/{bits:X8}");
        }
    }

    [Test, Combinatorial]
    public void ExplicitWordSourceTruncatesAnI8LiteralBeforeExtending([Values] bool unsignedSource, [Values] bool unsignedResult)
    {
        ulong[] values = [0, 0xFFFFFFFF, 0x12345678_80000000, 0xFEDCBA98_7FFFFFFF, 0x01234567_89ABCDEF, ulong.MaxValue];
        foreach (var raw in values)
        {
            var (method, input, result) = Method(unsignedSource, unsignedResult, false);
            var convert = new Instruction(0, OpCode.Convert, result, result.Type!, new Immediate(unchecked((long)raw)), input.Type!);
            method.ControlFlowGraph = new([convert, new(1, OpCode.Return, result)]);
            var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
            var word = unchecked((uint)raw);
            var sourceValue = unsignedSource ? (long)word : unchecked((int)word);
            object expected = unsignedResult ? (object)unchecked((ulong)sourceValue) : sourceValue;
            Assert.That(run.Invoke(null, []), Is.EqualTo(expected), $"{unsignedSource}/{unsignedResult}/{raw:X16}");
        }
    }
}
