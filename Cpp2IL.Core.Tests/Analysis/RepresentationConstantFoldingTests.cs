using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class RepresentationConstantFoldingTests
{
    [Test]
    public void NestedIntegerExpressionUsesCapturedDefinitionsAndRestoresMatchPosition()
    {
        var (method, result) = Method(_app.SystemTypes.SystemUInt64Type);
        var input = new LocalVariable("input", new Register(null, "INPUT"), _app.SystemTypes.SystemUInt64Type);
        var snapshot = new LocalVariable("snapshot", new Register(null, "SNAPSHOT"), _app.SystemTypes.SystemUInt64Type);
        var inner = new LocalVariable("inner", new Register(null, "INNER"), _app.SystemTypes.SystemUInt64Type);
        method.Locals.AddRange([input, snapshot, inner]);
        var read = new Instruction(5, OpCode.Return, result);
        method.ControlFlowGraph = new([
            new(0, OpCode.Move, input, new Immediate(0x1234)),
            new(1, OpCode.Move, snapshot, input),
            new(2, OpCode.Move, input, new Immediate(0x5678)),
            new(3, OpCode.ShiftLeft, inner, snapshot, new Immediate(32)),
            new(4, OpCode.Or, result, inner, input), read]);
        var context = new Cpp2IL.Core.Analysis.Patterns.MatchContext(method) { Current = read };
        Assert.That(ConstantFolder.IntegerAt(result, read, context)?.Value, Is.EqualTo(0x123400005678L));
        Assert.That(context.Current, Is.SameAs(read));
        Assert.That(method.ControlFlowGraph.Instructions.Count(), Is.EqualTo(6));
    }

    [Test]
    public void IntegerExpressionDoesNotReadThroughMemory()
    {
        var (method, result) = Method(_app.SystemTypes.SystemUInt64Type);
        var load = new Instruction(0, OpCode.Move, result, new Immediate(7)) { MemoryAccessSize = 8 };
        var read = new Instruction(1, OpCode.Return, result);
        method.ControlFlowGraph = new([load, read]);
        Assert.That(ConstantFolder.IntegerAt(result, read, new(method)), Is.Null);
    }

    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private (MethodAnalysisContext Method, LocalVariable Result) Method(TypeAnalysisContext type)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Unrelated", "Fold" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static);
        var result = new LocalVariable("result", new Register(null, "RESULT"), type);
        method.ParameterLocals = [];method.Locals = [result];method.AnalysisWarnings = [];
        return (method, result);
    }

    [Test, Combinatorial]
    public void LiteralNarrowingWithoutSourceHintMatchesUnfoldedCil([Values("SByte", "Byte", "Int16", "UInt16", "Char", "Int32", "UInt32")] string targetName)
    {
        var target = _app.AllTypes.Single(x => x.FullName == "System." + targetName);
        long[] inputs = [0, -1, long.MinValue, long.MaxValue, int.MinValue, int.MaxValue, 0xffffffffL, 0x100000000L, 0x80, 0x8000, 0x437F0000];
        foreach (var input in inputs)
        {
            object? baseline = null;
            foreach (var fold in new[] { false, true })
            {
                var (method, result) = Method(target);
                var convert = new Instruction(0, OpCode.Convert, result, target, new Immediate(input));
                method.ControlFlowGraph = new([convert, new(1, OpCode.Return, result)]);
                if (fold) Assert.That(ConstantFolder.Run(method), Is.True);
                var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
                var actual = run.Invoke(null, []);
                if (fold) Assert.That(actual, Is.EqualTo(baseline), $"{targetName}/{input:X}");
                else baseline = actual;
            }
        }
    }

    [Test, Combinatorial]
    public void IntegerConstantConversionsMatchUncheckedClrValues([Values("Int32", "Int64", "UInt32")] string sourceName,
        [Values("SByte", "Byte", "Int16", "UInt16", "Char", "Int32", "UInt32", "Int64", "UInt64")] string targetName)
    {
        var t = _app.SystemTypes;var source = sourceName == "Int64" ? t.SystemInt64Type : sourceName == "UInt32" ? t.SystemUInt32Type : t.SystemInt32Type;
        var target = _app.AllTypes.Single(x => x.FullName == "System." + targetName);
        var random = new Random(383);var bytes = new byte[8];
        long[] edges = [0, -1, long.MinValue, long.MaxValue, int.MinValue, int.MaxValue, 0xffffffffL, 0x100000000L, 0x80, 0x8000];
        for (var trial = 0; trial < 24; trial++)
        {
            random.NextBytes(bytes);var raw = trial < edges.Length ? edges[trial] : BitConverter.ToInt64(bytes);
            var input = sourceName == "Int64" ? raw : sourceName == "UInt32" ? unchecked((uint)raw) : unchecked((int)raw);
            var (method, result) = Method(target);
            var convert = new Instruction(0, OpCode.Convert, result, target, new Immediate(input), source);
            method.ControlFlowGraph = new ISILControlFlowGraph([convert, new(1, OpCode.Return, result)]);
            Assert.That(ConstantFolder.Run(method), Is.True);
            Assert.That(ConstantFolder.Run(method), Is.False);
            var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
            object expected = targetName switch
            {
                "SByte" => (object)unchecked((sbyte)input), "Byte" => unchecked((byte)input),
                "Int16" => unchecked((short)input), "UInt16" => unchecked((ushort)input), "Char" => unchecked((char)input),
                "Int32" => unchecked((int)input), "UInt32" => unchecked((uint)input),
                "Int64" => input, _ => unchecked((ulong)input),
            };
            Assert.That(run.Invoke(null, []), Is.EqualTo(expected), $"{sourceName}/{targetName}/{raw:X}");
        }
    }

    [Test, Combinatorial]
    public void ConstantRepresentationRoundTripKeepsSignPayloadAndWidth([Values] bool wide, [Values] bool toInteger)
    {
        var t = _app.SystemTypes;var integer = wide ? t.SystemInt64Type : t.SystemInt32Type;
        var floating = wide ? t.SystemDoubleType : t.SystemSingleType;
        ulong[] edges = wide
            ? [0, 1, 0x8000000000000000, 0x8000000000000001, 0x7ff0000000000000, 0xfff0000000000000,
                0x7ff0000000000001, 0xfff0000000000001, 0x7ff8123456789abc, ulong.MaxValue, 0x200000000003]
            : [0, 1, 0x80000000, 0x80000001, 0x7f800000, 0xff800000, 0x7f800001, 0xff800001, 0x7fc01234, uint.MaxValue, 0x3f800000];
        var random = new Random(384);var bytes = new byte[8];
        for (var trial = 0; trial < 24; trial++)
        {
            random.NextBytes(bytes);var raw = trial < edges.Length ? edges[trial] : BitConverter.ToUInt64(bytes);
            var bits = wide ? unchecked((long)raw) : unchecked((int)raw);
            var (method, result) = Method(integer);
            var temp = new LocalVariable("floating", new Register(null, "FLOAT"), floating);method.Locals.Add(temp);
            IOperand literal = toInteger ? wide ? new DoubleLiteral(BitConverter.Int64BitsToDouble(bits))
                : new FloatLiteral(BitConverter.Int32BitsToSingle((int)bits)) : new Immediate(bits);
            var first = toInteger ? new Instruction(0, OpCode.BitCast, result, integer, literal, floating)
                : new Instruction(0, OpCode.BitCast, temp, floating, literal, integer);
            method.ControlFlowGraph = new ISILControlFlowGraph(toInteger ? [first, new(1, OpCode.Return, result)]
                : [first, new(1, OpCode.BitCast, result, integer, temp, floating), new(2, OpCode.Return, result)]);
            var nan = wide ? (raw & 0x7ff0000000000000UL) == 0x7ff0000000000000UL && (raw & 0x000fffffffffffffUL) != 0
                : ((uint)raw & 0x7f800000U) == 0x7f800000U && ((uint)raw & 0x007fffffU) != 0;
            Assert.That(ConstantFolder.Run(method), Is.EqualTo(toInteger || !nan));
            var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
            Assert.That(run.Invoke(null, []), Is.EqualTo(wide ? (object)bits : (int)bits), $"{wide}/{toInteger}/{raw:X}");
        }
    }

    [TestCase("numeric-float")] [TestCase("wrong-float-width")] [TestCase("unsigned-wide-source")]
    [TestCase("missing-source-type")] [TestCase("native-memory")] [TestCase("memory-width")]
    public void UnprovedConstantRepresentationIsNotFolded(string shape)
    {
        var t = _app.SystemTypes;var (method, result) = Method(t.SystemInt32Type);
        var operation = new Instruction(0, OpCode.BitCast, result, t.SystemInt32Type, new FloatLiteral(1), t.SystemSingleType);
        switch (shape)
        {
            case "numeric-float": operation.OpCode = OpCode.Convert;break;
            case "wrong-float-width": operation.SetOperand(3, t.SystemDoubleType);break;
            case "unsigned-wide-source": operation.OpCode = OpCode.Convert;operation.SetOperand(2, new Immediate(-1));operation.SetOperand(3, t.SystemUInt64Type);break;
            case "missing-source-type": operation.RemoveOperandAt(3);break;
            case "native-memory": operation.NativeMemoryAccess = new(4, 32, false, false, false);break;
            case "memory-width": operation.MemoryAccessSize = 4;break;
        }
        method.ControlFlowGraph = new ISILControlFlowGraph([operation, new(1, OpCode.Return, result)]);
        var before = operation.ToString();Assert.That(ConstantFolder.Run(method), Is.False);Assert.That(operation.ToString(), Is.EqualTo(before));
    }
}
