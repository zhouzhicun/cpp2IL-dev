using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ConstantWordExtractionTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private (MethodAnalysisContext Method, LocalVariable Word, LocalVariable Result) Method(bool signed)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "WordFold" + Guid.NewGuid().ToString("N"),
            t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemInt64Type, MethodAttributes.Public | MethodAttributes.Static);
        var word = new LocalVariable("word", new(null, "WORD"), signed ? t.SystemInt32Type : t.SystemUInt32Type);
        var result = new LocalVariable("result", new(null, "RESULT"), t.SystemInt64Type);
        method.ParameterLocals = []; method.Locals = [word, result]; method.AnalysisWarnings = [];
        return (method, word, result);
    }

    [TestCase("integer", 0, false)] [TestCase("integer", 4, false)]
    [TestCase("integer", 0, true)] [TestCase("integer", 4, true)]
    [TestCase("single", 0, false)] [TestCase("single", 0, true)]
    [TestCase("double", 0, false)] [TestCase("double", 4, false)]
    [TestCase("double", 0, true)] [TestCase("double", 4, true)]
    public void ConstantWordsPreserveRawBitsAndSignedWidening(string source, int offset, bool signed)
    {
        ulong[] edges = source == "single"
            ? [0, 1, 0x80000000, 0x3F800000, 0x7F7FFFFF, 0x7F800000, 0xFF800000, 0x7FC12345, 0xFF812345, 0xFFFFFFFF]
            : [0, 1, 0x8000000000000000, 0x0123456789ABCDEF, 0x7FEFFFFFFFFFFFFF, 0x7FF0000000000000,
                0xFFF0000000000000, 0x7FF8123456789ABC, 0xFFF0123456789ABC, 0xFFFFFFFFFFFFFFFF];
        foreach (var bits in edges)
        {
            var (method, word, result) = Method(signed);
            var type = word.Type!;
            IOperand literal = source switch
            {
                "single" => new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)bits))),
                "double" => new DoubleLiteral(BitConverter.Int64BitsToDouble(unchecked((long)bits))),
                _ => new Immediate(unchecked((long)bits))
            };
            var extract = new Instruction(0, OpCode.ExtractIntegerWord, word, type, literal, new Immediate(offset));
            var widen = new Instruction(1, OpCode.Convert, result, _app.SystemTypes.SystemInt64Type, word, type);
            var read = new Instruction(2, OpCode.Return, result);
            method.ControlFlowGraph = new([extract, widen, read]);
            var raw = unchecked((uint)(bits >> (offset * 8)));
            var expected = signed ? unchecked((int)raw) : (long)raw;
            var context = new MatchContext(method) { Current = read };
            Assert.That(ConstantFolder.IntegerAt(result, read, context)?.Value, Is.EqualTo(expected));
            Assert.That(context.Current, Is.SameAs(read));
            Assert.That(extract.OpCode, Is.EqualTo(OpCode.ExtractIntegerWord), "point query must not rewrite the graph");
            word.Type = null; // The explicit result type must survive removing ExtractIntegerWord.
            Assert.That(ConstantFolder.Run(method), Is.True);
            Assert.That(word.Type, Is.SameAs(type));
            Assert.That(extract.Operands[1], Is.EqualTo(new Immediate(expected)));
            Assert.That(ConstantFolder.Run(method), Is.False);
            var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
            Assert.That(run.Invoke(null, []), Is.EqualTo(expected), $"{source}/{offset}/{signed}/{bits:X16}");
        }
    }

    [TestCase(0, false)] [TestCase(4, false)] [TestCase(0, true)] [TestCase(4, true)]
    public void GpLikeExpressionUsesTheWordCapturedBeforeRegisterReuse(int offset, bool narrowWrite)
    {
        var (method, word, result) = Method(false); var t = _app.SystemTypes;
        var input = new LocalVariable("input", new(null, "INPUT"), t.SystemUInt64Type);
        var wide = new LocalVariable("wide", new(null, "WIDE"), t.SystemUInt64Type);
        var shifted = new LocalVariable("shifted", new(null, "SHIFTED"), t.SystemUInt64Type);
        method.Locals.AddRange([input, wide, shifted]);
        var read = new Instruction(6, OpCode.Return, result);
        const ulong bits = 0x89ABCDEF_F1234567;
        method.ControlFlowGraph = new([
            new(0, OpCode.Move, input, new Immediate(unchecked((long)bits))) { IntegerMoveWidth = narrowWrite ? 32 : 64 },
            new(1, OpCode.ExtractIntegerWord, word, t.SystemUInt32Type, input, new Immediate(offset)),
            new(2, OpCode.Move, input, new Immediate(17)),
            new(3, OpCode.Convert, wide, t.SystemUInt64Type, word, t.SystemUInt32Type),
            new(4, OpCode.ShiftLeft, shifted, wide, new Immediate(32)) { IntegerShiftWidth = 64 },
            new(5, OpCode.Or, result, shifted, wide) { IntegerArithmeticWidth = 64 }, read]);
        var expectedWord = narrowWrite && offset == 4 ? 0U : unchecked((uint)(bits >> (offset * 8)));
        var expected = unchecked((long)((ulong)expectedWord << 32 | expectedWord));
        var context = new MatchContext(method) { Current = read };
        Assert.That(ConstantFolder.IntegerAt(result, read, context)?.Value, Is.EqualTo(expected));
        Assert.That(context.Current, Is.SameAs(read));
        Assert.That(method.ControlFlowGraph.Instructions.Count(), Is.EqualTo(7));
    }

    [TestCase(0)] [TestCase(4)]
    public void AllOnesWrittenToWRegisterHasNoHighWord(int offset)
    {
        var (method, word, _) = Method(false); var t = _app.SystemTypes;
        var input = new LocalVariable("input", new(null, "INPUT"), t.SystemUInt64Type);
        var read = new Instruction(2, OpCode.Return, word);
        method.ControlFlowGraph = new([
            new(0, OpCode.Move, input, new Immediate(-1)) { IntegerMoveWidth = 32 },
            new(1, OpCode.ExtractIntegerWord, word, t.SystemUInt32Type, input, new Immediate(offset)), read]);
        Assert.That(ConstantFolder.IntegerAt(word, read, new(method))?.Value, Is.EqualTo(offset == 0 ? uint.MaxValue : 0L));
    }

    [TestCase("implicit-definition")] [TestCase("aggregate-store")] [TestCase("aggregate-definitions")]
    [TestCase("native-call")] [TestCase("managed-call")] [TestCase("call-layout")]
    public void IntegerQueryChecksEveryCopyInsteadOfSkippingItsEffects(string shape)
    {
        var (method, word, _) = Method(false); var t = _app.SystemTypes;
        var input = new LocalVariable("input", new(null, "INPUT"), t.SystemUInt64Type);
        var alias = new LocalVariable("alias", new(null, "ALIAS"), t.SystemUInt64Type);
        var first = new Instruction(0, OpCode.Move, input, new Immediate(-1));
        var copy = new Instruction(1, OpCode.Move, alias, input);
        switch (shape)
        {
            case "implicit-definition": copy.ImplicitDefinition = new(null, "X1"); break;
            case "aggregate-store": copy.AggregateStoreSize = 8; break;
            case "aggregate-definitions": copy.AggregateFrameDefinitions = [new(null, "X1")]; break;
            case "native-call": copy.ResolvedCallName = "unknown_helper"; break;
            case "managed-call": copy.PreResolvedMethod = method; break;
            case "call-layout": copy.CallArgumentLayout = CallArgumentLayout.NativeRegisters; break;
        }
        var extract = new Instruction(2, OpCode.ExtractIntegerWord, word, t.SystemUInt32Type, alias, new Immediate(0));
        var read = new Instruction(3, OpCode.Return, word);
        method.ControlFlowGraph = new([first, copy, extract, read]);
        var context = new MatchContext(method) { Current = extract };
        Assert.That(context.Definition(alias), Is.SameAs(first), "the existing default MatchContext behavior is unchanged");
        Assert.That(context.Definition(alias, followCopies: false), Is.SameAs(copy));
        Assert.That(ConstantFolder.IntegerAt(word, read, context), Is.Null);
        Assert.That(context.Current, Is.SameAs(extract));
    }

    [TestCase("offset-negative")] [TestCase("offset-one")] [TestCase("offset-eight")] [TestCase("offset-variable")]
    [TestCase("single-high")] [TestCase("wide-result")] [TestCase("narrow-result")] [TestCase("unknown-source")]
    [TestCase("memory")] [TestCase("memory-width")] [TestCase("memory-lane")] [TestCase("simd-shape")]
    [TestCase("float-move")] [TestCase("float-bit-move")] [TestCase("simd-move")] [TestCase("integer-move")]
    [TestCase("float-arithmetic")] [TestCase("integer-arithmetic")] [TestCase("shift-width")] [TestCase("comparison-width")]
    [TestCase("implicit-definition")] [TestCase("aggregate-store")] [TestCase("aggregate-definitions")]
    [TestCase("native-call")] [TestCase("managed-call")] [TestCase("call-layout")]
    public void UnprovedWordOrNativeEffectsAreNotFolded(string shape)
    {
        var (method, word, _) = Method(false); var t = _app.SystemTypes;
        var extract = new Instruction(0, OpCode.ExtractIntegerWord, word, t.SystemUInt32Type, new Immediate(-1), new Immediate(0));
        switch (shape)
        {
            case "offset-negative": extract.SetOperand(3, new Immediate(-4)); break;
            case "offset-one": extract.SetOperand(3, new Immediate(1)); break;
            case "offset-eight": extract.SetOperand(3, new Immediate(8)); break;
            case "offset-variable": extract.SetOperand(3, new LocalVariable("offset", new(null, "OFFSET"), t.SystemInt32Type)); break;
            case "single-high": extract.SetOperand(2, new FloatLiteral(1)); extract.SetOperand(3, new Immediate(4)); break;
            case "wide-result": extract.SetOperand(1, t.SystemUInt64Type); break;
            case "narrow-result": extract.SetOperand(1, t.SystemUInt16Type); break;
            case "unknown-source": extract.SetOperand(2, new LocalVariable("unknown", new(null, "UNKNOWN"), t.SystemUInt64Type)); break;
            case "memory": extract.NativeMemoryAccess = new(4, 32, false, false, true); break;
            case "memory-width": extract.MemoryAccessSize = 4; break;
            case "memory-lane": extract.NativeMemoryLane = new(8, 0, 4, false); break;
            case "simd-shape": extract.NativeSimdOperation = new(2, 32, null, null); break;
            case "float-move": extract.FloatingMoveWidth = 32; break;
            case "float-bit-move": extract.IntegerToFloatBitMoveWidth = 32; break;
            case "simd-move": extract.SimdMoveWidth = 64; break;
            case "integer-move": extract.IntegerMoveWidth = 32; break;
            case "float-arithmetic": extract.FloatingArithmeticWidth = 32; break;
            case "integer-arithmetic": extract.IntegerArithmeticWidth = 32; break;
            case "shift-width": extract.IntegerShiftWidth = 32; break;
            case "comparison-width": extract.IntegerComparisonWidth = 32; break;
            case "implicit-definition": extract.ImplicitDefinition = new(null, "X1"); break;
            case "aggregate-store": extract.AggregateStoreSize = 4; break;
            case "aggregate-definitions": extract.AggregateFrameDefinitions = [new(null, "X1")]; break;
            case "native-call": extract.ResolvedCallName = "unknown_helper"; break;
            case "managed-call": extract.PreResolvedMethod = method; break;
            case "call-layout": extract.CallArgumentLayout = CallArgumentLayout.NativeRegisters; break;
        }
        var read = new Instruction(1, OpCode.Return, word);
        method.ControlFlowGraph = new([extract, read]);
        var before = extract.ToString();
        Assert.That(ConstantFolder.IntegerAt(word, read, new(method)), Is.Null);
        Assert.That(ConstantFolder.Run(method), Is.False);
        Assert.That(extract.ToString(), Is.EqualTo(before));
        Assert.That(extract.OpCode, Is.EqualTo(OpCode.ExtractIntegerWord));
    }
}
