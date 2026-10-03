using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameScalarLoadRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private GenericInstanceTypeAnalysisContext Record(params TypeAnalysisContext[] members)
    {
        var type = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "ReadRecord" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < members.Length; i++) type.InjectFieldContext("Part" + i, members[i], FieldAttributes.Public);
        return new(type, []);
    }

    [Test, Combinatorial]
    public void PartialFrameReadPreservesNativeExtensionAndDoesNotCopyTheAggregate(
        [Values(1, 2, 4, 8)] int width, [Values(32, 64)] int registerWidth, [Values] bool signed, [Values] bool nested)
    {
        if (width * 8 > registerWidth) return; // No such native scalar transfer.
        var t = _app.SystemTypes;
        var scalar = width switch { 1 => t.SystemByteType, 2 => t.SystemUInt16Type, 4 => t.SystemUInt32Type, _ => t.SystemUInt64Type };
        var pair = Record(scalar, scalar); var aggregate = nested ? Record(pair, pair) : Record(scalar, scalar, scalar, scalar);
        var returned = registerWidth == 32 ? t.SystemUInt32Type : signed ? t.SystemInt64Type : t.SystemUInt64Type;
        var method = ((InjectedTypeAnalysisContext)aggregate.GenericType).InjectMethodContext("Run", returned, MethodAttributes.Static, aggregate);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "ARG0"), aggregate);
        var frame = new LocalVariable("frame", new Register(null, "stack_-40"), aggregate);
        // Deliberately seed the erroneous whole-value type, as late field inference can do.
        var result = new LocalVariable("result", new Register(null, "X0"), aggregate);
        var load = new Instruction(1, OpCode.Move, result, frame) { Address = 0x1234, MemoryAccessSize = width,
            NativeMemoryAccess = new(width, registerWidth, signed, false, false) };
        method.ControlFlowGraph = new([new(0, OpCode.Move, frame, input), load, new(2, OpCode.Return, result)]);
        method.Locals = [input, frame, result]; method.ParameterLocals = [input]; method.AnalysisWarnings = [];
        Assert.That(Cpp2IL.Core.Analysis.Inference.TypeInference.Run(method), Is.True);
        Assert.That(FrameScalarLoadRecovery.Run(method), Is.False);
        Assert.That(result.Type, Is.SameAs(returned));
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var random = new Random(723); var bytes = new byte[8];
        for (var n = 0; n < 500; n++)
        {
            random.NextBytes(bytes); var bits = BitConverter.ToUInt64(bytes);
            if (n < 4) bits = new[] { 0UL, ulong.MaxValue, 1UL << (width * 8 - 1), (1UL << (width * 8 - 1)) - 1 }[n];
            object value = width switch { 1 => (object)(byte)bits, 2 => (ushort)bits, 4 => (uint)bits, _ => bits };
            var index = 0; var argument = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType,
                [value, value, value, value], ref index);
            var mask = width == 8 ? ulong.MaxValue : (1UL << (width * 8)) - 1;
            var raw = bits & mask;
            var extended = signed && (raw & (1UL << (width * 8 - 1))) != 0 ? raw | ~mask : raw;
            object expected = registerWidth == 32 ? (object)(uint)extended : signed ? (long)extended : extended;
            Assert.That(run.Invoke(null, [argument]), Is.EqualTo(expected), $"width={width}, reg={registerWidth}, bits={bits:X}");
        }
    }

    [TestCase(false, false)] [TestCase(false, true)] [TestCase(true, false)] [TestCase(true, true)]
    public void FloatingFrameReadPreservesTheExactLeaf(bool wide, bool nested)
    {
        var scalar = wide ? _app.SystemTypes.SystemDoubleType : _app.SystemTypes.SystemSingleType;
        var pair = Record(scalar, scalar); var aggregate = nested ? Record(pair, pair) : Record(scalar, scalar, scalar, scalar);
        var method = ((InjectedTypeAnalysisContext)aggregate.GenericType).InjectMethodContext("Run", scalar, MethodAttributes.Static, aggregate);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "ARG0"), aggregate);
        var frame = new LocalVariable("frame", new Register(null, "stack_-40"), aggregate);
        var result = new LocalVariable("result", new Register(null, "V0"));
        var load = new Instruction(1, OpCode.Move, result, frame) { MemoryAccessSize = wide ? 8 : 4,
            NativeMemoryAccess = new(wide ? 8 : 4, wide ? 64 : 32, false, true, false) };
        method.ControlFlowGraph = new([new(0, OpCode.Move, frame, input), load, new(2, OpCode.Return, result)]);
        method.Locals = [input, frame, result]; method.ParameterLocals = [input]; method.AnalysisWarnings = [];
        Assert.That(Cpp2IL.Core.Analysis.Inference.TypeInference.Run(method), Is.True);
        Assert.That(load.Operands[1], Is.TypeOf<FieldReference>());
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        foreach (var raw in new[] { 0UL, 0x8000000080000000UL, 0x7FF812347FC12345UL, 0xFFFFFFFFFFFFFFFFUL })
        {
            object value = wide ? (object)BitConverter.UInt64BitsToDouble(raw) : BitConverter.UInt32BitsToSingle((uint)raw);
            var index = 0; var argument = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType,
                [value, value, value, value], ref index);
            Assert.That(AggregateExecutionHarness.Bits(run.Invoke(null, [argument])!), Is.EqualTo(AggregateExecutionHarness.Bits(value)));
        }
    }

    [TestCase("ordered")] [TestCase("missing_native")] [TestCase("whole")] [TestCase("not_frame")]
    [TestCase("cross_field")] [TestCase("floating_mismatch")] [TestCase("missing_width")]
    public void InsufficientEvidenceKeepsTheLoadUnchanged(string shape)
    {
        var t = _app.SystemTypes; var aggregate = Record(t.SystemInt32Type, t.SystemInt32Type, t.SystemInt32Type);
        var method = ((InjectedTypeAnalysisContext)aggregate.GenericType).InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Static);
        var frame = new LocalVariable("frame", new Register(null, shape == "not_frame" ? "X8" : "stack_-40"), aggregate);
        var result = new LocalVariable("result", new Register(null, "X0"));
        var width = shape == "whole" ? 12 : shape == "cross_field" ? 8 : 4;
        var load = new Instruction(0, OpCode.Move, result, frame) { MemoryAccessSize = shape == "missing_width" ? 0 : width,
            NativeMemoryAccess = shape == "missing_native" ? null : new(width, 64, false, shape == "floating_mismatch", shape == "ordered") };
        method.ControlFlowGraph = new([load, new(1, OpCode.Return)]); method.Locals = [frame, result]; method.ParameterLocals = [];
        Assert.That(FrameScalarLoadRecovery.Run(method), Is.False);
        Assert.That(load.Operands[1], Is.SameAs(frame));
    }

    [TestCase(4)] [TestCase(8)]
    public void CompleteIntegralWrapperFieldKeepsItsManagedType(int width)
    {
        var t = _app.SystemTypes; var scalar = width == 4 ? t.SystemInt32Type : t.SystemInt64Type;
        var wrapper = Record(scalar); var aggregate = Record(wrapper, scalar);
        var method = ((InjectedTypeAnalysisContext)aggregate.GenericType).InjectMethodContext("Run", wrapper, MethodAttributes.Static, aggregate);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new(null, "ARG0"), aggregate);
        var frame = new LocalVariable("frame", new(null, "stack_-40"), aggregate);
        var result = new LocalVariable("result", new(null, "X0"));
        var read = new Instruction(1, OpCode.Move, result, frame) { MemoryAccessSize = width,
            NativeMemoryAccess = new(width, width * 8, false, false, false) };
        method.ControlFlowGraph = new([new(0, OpCode.Move, frame, input), read, new(2, OpCode.Return, result)]);
        method.Locals = [input, frame, result]; method.ParameterLocals = [input]; method.AnalysisWarnings = [];
        Assert.That(Cpp2IL.Core.Analysis.Inference.TypeInference.Run(method), Is.True);
        Assert.That(result.Type, Is.SameAs(wrapper));
        Assert.That(read.Operands[1], Is.TypeOf<FieldReference>());
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        foreach (var raw in new[] { 0L, -1L, long.MinValue, int.MinValue, int.MaxValue })
        {
            object value = width == 4 ? (object)(int)raw : raw; var index = 0;
            var argument = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType, [value, value], ref index);
            Assert.That(AggregateExecutionHarness.Flatten(run.Invoke(null, [argument])!), Is.EqualTo(new[] { value }));
        }
    }
}
