using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Idioms;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class ShiftedIntegerRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type ?? _app.SystemTypes.SystemInt64Type);
    private InjectedMethodAnalysisContext Method(TypeAnalysisContext result, TypeAnalysisContext[] args, string[] names) =>
        new(new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Shifted", _app.SystemTypes.SystemObjectType,
            TypeAttributes.Public), "Flow", result, MethodAttributes.Static | MethodAttributes.Public, args, names);
    private (Instruction Left, Instruction Arithmetic, Instruction Right) Expression(List<Instruction> instructions, IOperand input,
        LocalVariable result, int bits, int remaining, int operation, long delta)
    {
        var left = new Instruction(0, OpCode.ShiftLeft, L("shifted"), input, new Immediate(64 - bits)) { IntegerShiftWidth = 64 };
        var offset = new Immediate(unchecked(delta << (64 - bits)));
        var arithmetic = new Instruction(1, operation is 2 or 3 ? OpCode.Subtract : OpCode.Add, L("combined"),
            operation is 1 or 3 ? offset : left.Operands[0], operation is 1 or 3 ? left.Operands[0] : offset) { IntegerArithmeticWidth = 64 };
        var convert = new Instruction(2, OpCode.Convert, L("identity"), _app.SystemTypes.SystemInt64Type, arithmetic.Operands[0]);
        var right = new Instruction(3, OpCode.ShiftRight, result, convert.Operands[0], new Immediate(64 - bits - remaining)) { IntegerShiftWidth = 64 };
        instructions.AddRange([left, arithmetic, convert, right]); return (left, arithmetic, right);
    }
    private void Install(MethodAnalysisContext method, List<Instruction> instructions, params LocalVariable[] parameters)
    {
        method.ControlFlowGraph = new(instructions); method.ParameterLocals = parameters.ToList(); method.AnalysisWarnings = [];
        method.Locals = instructions.SelectMany(i => i.Operands).OfType<LocalVariable>().Concat(parameters).Distinct().ToList();
    }
    private static long Oracle(long input, int bits, int remaining, int operation, long delta)
    {
        // Evaluate the original machine operations, including 64-bit wrap, independently of the rewrite.
        long high = unchecked(input << (64 - bits)); long offset = unchecked(delta << (64 - bits));
        long combined = operation switch { 2 => unchecked(high - offset), 3 => unchecked(offset - high), _ => unchecked(high + offset) };
        return combined >> (64 - bits - remaining);
    }

    [TestCase(0x8B088128U, OpCode.ShiftLeft, 64)] // ADD X8,X9,X8,LSL #32
    [TestCase(0x8B8876C8U, OpCode.ShiftRight, 64)] // ADD X8,X22,X8,ASR #29
    [TestCase(0x0B8816C8U, OpCode.ShiftRight, 32)] // ADD W8,W22,W8,ASR #5
    [TestCase(0x8B4816C8U, OpCode.ShiftRightUnsigned, 64)]
    [TestCase(0x0B4816C8U, OpCode.ShiftRightUnsigned, 32)]
    [TestCase(0x935DFD28U, OpCode.ShiftRight, 64)] // ASR X8,X9,#29
    [TestCase(0x13057D28U, OpCode.ShiftRight, 32)]
    [TestCase(0xD345FD28U, OpCode.ShiftRightUnsigned, 64)]
    [TestCase(0x53057D28U, OpCode.ShiftRightUnsigned, 32)]
    public void NativeRegisterShiftsRetainTheirWidth(uint word, OpCode operation, int width)
    {
        var native = Disassembler.Disassemble(BitConverter.GetBytes(word), 0x8000).Single();
        var method = Method(_app.SystemTypes.SystemInt64Type, [], []); List<Instruction> lifted = [];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native, [native], 0, lifted, [], method);
        Assert.That(lifted.Single(i => i.OpCode == operation).IntegerShiftWidth, Is.EqualTo(width));
    }

    [TestCase(8, 0)] [TestCase(8, 3)] [TestCase(8, 56)]
    [TestCase(16, 0)] [TestCase(16, 3)] [TestCase(16, 48)]
    [TestCase(32, 0)] [TestCase(32, 3)] [TestCase(32, 32)]
    public void ActualGeneratorMatchesNativeModuloArithmeticAndSignExtension(int bits, int remaining)
    {
        for (var operation = 0; operation < 4; operation++)
        foreach (var delta in new long[] { -1, 0, 1, (1L << (bits - 1)) - 1 })
        {
            var input = L("input"); var result = L("result"); var instructions = new List<Instruction>();
            var expression = Expression(instructions, input, result, bits, remaining, operation, delta);
            instructions.Add(new(4, OpCode.Return, result)); var method = Method(result.Type!, [input.Type!], ["input"]); Install(method, instructions, input);
            var rule = new ShiftedIntegerRecovery(); Assert.That(rule.Rewrite(expression.Right, new MatchContext(method)), Is.True);
            Assert.That(rule.Rewrite(expression.Right, new MatchContext(method)), Is.False);
            DeadCodeEliminator.Run(method);
            var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Flow")!;
            var random = new Random(314 + bits + remaining + operation);
            long[] edges = [0, 1, -1, long.MinValue, long.MaxValue, int.MinValue, int.MaxValue, uint.MaxValue,
                0x80, 0xff, 0x8000, 0xffff, 0x100000001, -0x100000001];
            for (var trial = 0; trial < 1000; trial++)
            {
                var value = trial < edges.Length ? edges[trial] : random.NextInt64() ^ (trial % 2 == 0 ? long.MinValue : 0);
                Assert.That(run.Invoke(null, [value]), Is.EqualTo(Oracle(value, bits, remaining, operation, delta)), $"op {operation}, delta {delta}, case {trial}");
            }
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void CaptureStaysAtOriginalEvaluationBeforeLaterWrites(bool field)
    {
        var type = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Storage", _app.SystemTypes.SystemValueTypeType,
            TypeAttributes.Public | TypeAttributes.SequentialLayout);
        var stored = type.InjectFieldContext("Value", _app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
        var input = L("input", field ? new ByRefTypeAnalysisContext(type) : _app.SystemTypes.SystemInt64Type);
        IOperand source = field ? new FieldReference(stored, input, 0) : input;
        var result = L("result"); var instructions = new List<Instruction>();
        var expression = Expression(instructions, source, result, 32, 3, 0, -1);
        instructions.Insert(1, new(5, OpCode.Move, source, new Immediate(777)));
        instructions.Add(new(6, OpCode.Return, result));
        var method = Method(result.Type!, [input.Type!], ["input"]); Install(method, instructions, input);
        Assert.That(new ShiftedIntegerRecovery().Rewrite(expression.Right, new MatchContext(method)), Is.True);
        DeadCodeEliminator.Run(method); var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Flow")!;
        for (var n = 0; n < 1000; n++)
        {
            long value = n % 3 == 0 ? (long)int.MinValue + n : n;
            object argument = value;
            if (field) { argument = Activator.CreateInstance(run.GetParameters()[0].ParameterType.GetElementType()!)!; argument.GetType().GetField("Value")!.SetValue(argument, value); }
            object[] arguments = [argument];
            Assert.That(run.Invoke(null, arguments), Is.EqualTo(Oracle(value, 32, 3, 0, -1)));
            if (field) Assert.That(arguments[0].GetType().GetField("Value")!.GetValue(arguments[0]), Is.EqualTo(777L));
        }
    }

    [Test]
    public void RecoveredArrayStoreWritesLastElementAndRetainsEmptyAndNullBehavior()
    {
        var array = L("array", new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemInt32Type));
        var value = L("value", _app.SystemTypes.SystemInt32Type); var bytes = L("bytes"); var test = L("empty", _app.SystemTypes.SystemBooleanType);
        var done = new Instruction(9, OpCode.Return, new Immediate(0)); var instructions = new List<Instruction>
        { new(0, OpCode.CheckEqual, test, new ArrayLength(array), new Immediate(0)), new(1, OpCode.ConditionalJump, done, test) };
        var expression = Expression(instructions, new ArrayLength(array), bytes, 32, 2, 0, -1);
        var store = new Instruction(8, OpCode.Move, new MemoryOperand(array, bytes, 4 * _app.Binary.PointerSizeBytes), value)
            { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) };
        instructions.AddRange([store, done]); var method = Method(_app.SystemTypes.SystemInt32Type, [array.Type!, value.Type!], ["array", "value"]);
        Install(method, instructions, array, value);
        Assert.That(new ShiftedIntegerRecovery().Rewrite(expression.Right, new MatchContext(method)), Is.True);
        ArrayRecovery.Run(method); Assert.That(store.Operands[0], Is.TypeOf<ArrayAccess>());
        Assert.That(((ArrayAccess)store.Operands[0]).Index, Is.TypeOf<LocalVariable>());
        Assert.That(((LocalVariable)((ArrayAccess)store.Operands[0]).Index).Type!.FullName, Is.EqualTo("System.Int32"));
        DeadCodeEliminator.Run(method); var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Flow")!;
        var random = new Random(314);
        for (var trial = 0; trial < 1000; trial++)
        {
            var actual = Enumerable.Range(0, trial % 73).Select(_ => random.Next()).ToArray(); var expected = actual.ToArray(); var next = random.Next();
            if (expected.Length != 0) expected[^1] = next;
            run.Invoke(null, [actual, next]); Assert.That(actual, Is.EqualTo(expected));
        }
        Assert.That(() => run.Invoke(null, [null, 1]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
    }

    [TestCase("unknown-left-width")] [TestCase("word-left")] [TestCase("unknown-add-width")]
    [TestCase("word-add")] [TestCase("unknown-right-width")] [TestCase("logical-right")]
    [TestCase("inexact-offset")] [TestCase("excess-right")] [TestCase("unsupported-width")]
    [TestCase("truncating-copy")] [TestCase("multi-definition")] [TestCase("escaped-result")]
    public void AmbiguousOrDifferentBitOperationsAreNotRewritten(string shape)
    {
        var input = L("input"); var result = L("result"); var instructions = new List<Instruction>();
        var (left, add, right) = Expression(instructions, input, result, 32, 3, 0, -1);
        if (shape == "unknown-left-width") left.IntegerShiftWidth = 0;
        if (shape == "word-left") left.IntegerShiftWidth = 32;
        if (shape == "unknown-add-width") add.IntegerArithmeticWidth = 0;
        if (shape == "word-add") add.IntegerArithmeticWidth = 32;
        if (shape == "unknown-right-width") right.IntegerShiftWidth = 0;
        if (shape == "logical-right") { right.OpCode = OpCode.ShiftRightUnsigned; right.IntegerShiftWidth = 64; }
        if (shape == "inexact-offset") add.SetOperand(2, new Immediate(-4294967295L));
        if (shape == "excess-right") right.SetOperand(2, new Immediate(33));
        if (shape == "unsupported-width") left.SetOperand(2, new Immediate(31));
        if (shape == "truncating-copy") instructions[2].SetOperand(1, _app.SystemTypes.SystemInt32Type);
        if (shape == "multi-definition") instructions.Insert(2, new(8, OpCode.Move, left.Operands[0], new Immediate(0)));
        if (shape == "escaped-result") instructions.Add(new(9, OpCode.Move, L("address"), new AddressOf(result)));
        instructions.Add(new(10, OpCode.Return, result)); var method = Method(result.Type!, [input.Type!], ["input"]); Install(method, instructions, input);
        var before = method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray(); var locals = method.Locals.ToArray();
        Assert.That(new ShiftedIntegerRecovery().Rewrite(right, new MatchContext(method)), Is.False);
        Assert.That(method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before)); Assert.That(method.Locals, Is.EqualTo(locals));
    }
}
