using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
namespace Cpp2IL.Core.Tests.Analysis;

public class FrameScalarStoreRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private GenericInstanceTypeAnalysisContext Record(params TypeAnalysisContext[] members)
    {
        var type = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Record" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < members.Length; i++) type.InjectFieldContext("Part" + i, members[i], FieldAttributes.Public);
        return new(type, []);
    }

    [Test, Combinatorial]
    public void ExactIntegerConstantsWriteOnlyTheFirstLeaf(
        [Values("System.Int32", "System.UInt32", "System.Int64", "System.UInt64")] string kind,
        [Values] bool nested, [Values(0L, -1L, 0x80000000L, long.MinValue)] long bits)
    {
        var scalar = _app.AllTypes.First(t => t.FullName == kind); var width = kind.EndsWith("64") ? 8 : 4;
        var pair = Record(scalar, scalar); var type = nested ? Record(pair, pair) : Record(scalar, scalar, scalar, scalar);
        var method = ((InjectedTypeAnalysisContext)type.GenericType).InjectMethodContext("Flow", type, MethodAttributes.Static, type);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "ARG0"), type);
        var frame = new LocalVariable("frame", new Register(null, "stack_-40"), type);
        var store = new Instruction(1, OpCode.Move, frame, new Immediate(bits))
            { MemoryAccessSize = width, NativeMemoryAccess = new(width, width * 8, false, false, false) };
        method.ControlFlowGraph = new([new(0, OpCode.Move, frame, input), store, new(2, OpCode.Return, frame)]);
        method.Locals = [input, frame]; method.ParameterLocals = [input]; method.AnalysisWarnings = [];
        FrameScalarStoreRecovery.Run(method);
        // Executing the old whole-struct integer assignment can crash the CLR with invalid IL.
        // Check the managed destination before the independent field/value execution oracle.
        Assert.That(store.Operands[0], Is.TypeOf<FieldReference>());
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Flow")!;
        var random = new Random(398); var bytes = new byte[8];
        object Scalar(long value) => kind switch
        {
            "System.Int32" => unchecked((int)value), "System.UInt32" => unchecked((uint)value),
            "System.Int64" => value, _ => unchecked((ulong)value)
        };
        for (var trial = 0; trial < 500; trial++)
        {
            var values = Enumerable.Range(0, 4).Select(_ => { random.NextBytes(bytes); return Scalar(BitConverter.ToInt64(bytes)); }).ToArray();
            var index = 0; var original = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType, values, ref index);
            var expected = values.ToArray(); expected[0] = Scalar(bits);
            Assert.That(AggregateExecutionHarness.Flatten(run.Invoke(null, [original])!).Select(AggregateExecutionHarness.Bits),
                Is.EqualTo(expected.Select(AggregateExecutionHarness.Bits)));
            Assert.That(AggregateExecutionHarness.Flatten(original).Select(AggregateExecutionHarness.Bits),
                Is.EqualTo(values.Select(AggregateExecutionHarness.Bits)));
        }
    }
    [TestCase("System.Single", false)] [TestCase("System.Double", false)] [TestCase("System.Int32", false)]
    [TestCase("System.Single", true)] [TestCase("System.Double", true)] [TestCase("System.Int32", true)]
    public void ActualGeneratedScalarWritePreservesTheRestOfAnInitializedFrame(string kind, bool nested)
    {
        var scalar = _app.AllTypes.First(t => t.FullName == kind); var width = kind == "System.Double" ? 8 : 4;
        var pair = Record(scalar, scalar); var type = nested ? Record(pair, pair) : Record(scalar, scalar, scalar, scalar);
        var method = ((InjectedTypeAnalysisContext)type.GenericType).InjectMethodContext("Flow", type, MethodAttributes.Static, type, scalar);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "ARG0"), type);
        var scalarInput = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "ARG1"), scalar);
        var frame = new LocalVariable("frame", new Register(null, "stack_-40"), type);
        var store = new Instruction(1, OpCode.Move, frame, scalarInput) { MemoryAccessSize = width,
            NativeMemoryAccess = new(width, width * 8, false, kind != "System.Int32", false) };
        method.ControlFlowGraph = new ISILControlFlowGraph([new(0, OpCode.Move, frame, input), store, new(2, OpCode.Return, frame)]);
        method.Locals = [input, scalarInput, frame]; method.ParameterLocals = [input, scalarInput]; method.AnalysisWarnings = [];
        Assert.That(FrameScalarStoreRecovery.Run(method), Is.True); Assert.That(FrameScalarStoreRecovery.Run(method), Is.False);
        Assert.That(store.Operands[0], Is.TypeOf<FieldReference>());
        Simplifier.Simplify(method);
        var loaded = new AggregateExecutionHarness(_app).Emit(method); var run = loaded.GetMethod("Flow")!;
        var argumentType = run.GetParameters()[0].ParameterType; var random = new Random(237);
        for (var n = 0; n < 3000; n++)
        {
            object Scalar() => kind == "System.Double" ? (object)BitConverter.Int64BitsToDouble(random.NextInt64(long.MinValue, long.MaxValue))
                : kind == "System.Single" ? (object)BitConverter.Int32BitsToSingle(unchecked((int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1)))
                : unchecked((int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1));
            var values = Enumerable.Range(0, 4).Select(_ => Scalar()).ToArray(); var first = Scalar(); var index = 0;
            var original = AggregateExecutionHarness.Make(argumentType, values, ref index); var actual = run.Invoke(null, [original, first])!;
            var expected = values.ToArray(); expected[0] = first;
            Assert.That(AggregateExecutionHarness.Flatten(actual).Select(AggregateExecutionHarness.Bits), Is.EqualTo(expected.Select(AggregateExecutionHarness.Bits)));
            Assert.That(AggregateExecutionHarness.Flatten(original).Select(AggregateExecutionHarness.Bits), Is.EqualTo(values.Select(AggregateExecutionHarness.Bits)));
        }
    }

    [TestCase("unknown_width")] [TestCase("partial")] [TestCase("cross_field")] [TestCase("no_native")]
    [TestCase("ordered")] [TestCase("different_source")] [TestCase("whole_value")] [TestCase("not_frame")]
    [TestCase("explicit_layout")] [TestCase("different_register_kind")]
    public void InsufficientEvidenceKeepsTheOriginalStore(string shape)
    {
        var scalar = _app.SystemTypes.SystemSingleType; var type = Record(scalar, scalar);
        if (shape == "explicit_layout") type.OverrideAttributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout;
        var method = ((InjectedTypeAnalysisContext)type.GenericType).InjectMethodContext("Flow", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var destination = new LocalVariable("slot", new Register(null, shape == "not_frame" ? "X9" : "stack_-40"), type);
        var value = new LocalVariable("value", new Register(null, "V0"), shape == "different_source" ? _app.SystemTypes.SystemDoubleType : shape == "whole_value" ? type : scalar);
        var width = shape == "unknown_width" ? 0 : shape == "partial" ? 2 : shape == "cross_field" ? 8 : 4;
        var store = new Instruction(0, OpCode.Move, destination, value) { MemoryAccessSize = width,
            NativeMemoryAccess = shape == "no_native" ? null : new(width, width * 8, false, shape != "different_register_kind", shape == "ordered") };
        method.ControlFlowGraph = new ISILControlFlowGraph([store, new(1, OpCode.Return)]); method.Locals = [destination, value]; method.ParameterLocals = [];
        Assert.That(FrameScalarStoreRecovery.Run(method), Is.False); Assert.That(store.Operands[0], Is.SameAs(destination));
    }
}
