using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeFloatBitRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private sealed record Fixture(MethodAnalysisContext Method, Instruction Operation, LocalVariable Float, LocalVariable Integer, LocalVariable Result);
    private Fixture Build(bool wide, OpCode op, bool directJump = false, bool bothFloating = false)
    {
        var t = _app.SystemTypes;
        var integer = wide ? t.SystemInt64Type : t.SystemInt32Type;
        var floating = wide ? t.SystemDoubleType : t.SystemSingleType;
        var comparison = op is >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual;
        var output = comparison ? t.SystemBooleanType : integer;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Unrelated", "Bits" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", output, MethodAttributes.Public | MethodAttributes.Static, floating, bothFloating ? floating : integer);
        var value = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "INPUT_FLOAT"), floating);
        var mask = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "INPUT_INTEGER"), bothFloating ? floating : integer);
        var result = new LocalVariable("result", new Register(null, "RESULT"), output);
        var instruction = new Instruction(-1, op, result, value, mask);
        if (comparison) instruction.IntegerComparisonWidth = wide ? 64 : 32;
        else if (op is OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned) instruction.IntegerShiftWidth = wide ? 64 : 32;
        else instruction.IntegerArithmeticWidth = wide ? 64 : 32;
        Instruction[] body = directJump ? [new(-1, OpCode.Jump, instruction), instruction, new(-1, OpCode.Return, result)] : [instruction, new(-1, OpCode.Return, result)];
        for (var i = 0; i < body.Length; i++) body[i].Index = i;
        method.ControlFlowGraph = new ISILControlFlowGraph(body.ToList());method.ParameterLocals = [value, mask];method.Locals = [value, mask, result];method.AnalysisWarnings = [];
        return new(method, instruction, value, mask, result);
    }

    [TestCase(false, OpCode.And)] [TestCase(true, OpCode.And)]
    [TestCase(false, OpCode.Or)] [TestCase(true, OpCode.Or)]
    [TestCase(false, OpCode.Xor)] [TestCase(true, OpCode.Xor)]
    [TestCase(false, OpCode.Add)] [TestCase(true, OpCode.Add)]
    [TestCase(false, OpCode.Subtract)] [TestCase(true, OpCode.Subtract)]
    [TestCase(false, OpCode.Multiply)] [TestCase(true, OpCode.Multiply)]
    [TestCase(false, OpCode.ShiftLeft)] [TestCase(true, OpCode.ShiftLeft)]
    [TestCase(false, OpCode.ShiftRight)] [TestCase(true, OpCode.ShiftRight)]
    [TestCase(false, OpCode.ShiftRightUnsigned)] [TestCase(true, OpCode.ShiftRightUnsigned)]
    [TestCase(false, OpCode.CheckEqual)] [TestCase(true, OpCode.CheckEqual)]
    [TestCase(false, OpCode.CheckNotEqual)] [TestCase(true, OpCode.CheckNotEqual)]
    [TestCase(false, OpCode.CheckLess)] [TestCase(true, OpCode.CheckLess)]
    [TestCase(false, OpCode.CheckLessUnsigned)] [TestCase(true, OpCode.CheckLessUnsigned)]
    public void GeneratedIntegerConsumerUsesTheExactFloatRepresentation(bool wide, OpCode op)
    {
        var f = Build(wide, op, directJump: true);
        Assert.That(TypeInference.Run(f.Method), Is.True);
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Count(i => i.OpCode == OpCode.BitCast), Is.EqualTo(1));
        Assert.That(NativeFloatBitRecovery.Run(f.Method), Is.False);
        Assert.That(f.Float.Type!.FullName, Is.EqualTo(wide ? "System.Double" : "System.Single"));
        DeadCodeEliminator.Run(f.Method);CopyCoalescer.Run(f.Method);LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        var random = new Random(338);byte[] buffer = new byte[8];
        long[] edges = [0, long.MinValue, long.MaxValue, -1, 0x80000000, 0x7f800000, 0xff800000, 0x7f800001, 0x7fc01234, 0x7ff0000000000000, 0x7ff0000000000001, 0x7ff8123456789abc];
        for (var trial = 0; trial < 3000; trial++)
        {
            random.NextBytes(buffer);var bits = trial < edges.Length ? edges[trial] : BitConverter.ToInt64(buffer);
            random.NextBytes(buffer);var mask = trial % 7 == 0 ? bits : BitConverter.ToInt64(buffer);
            object value = wide ? (object)BitConverter.Int64BitsToDouble(bits) : BitConverter.Int32BitsToSingle((int)bits);
            object integer = wide ? (object)mask : (int)mask;
            var actual = run.Invoke(null, [value, integer]);
            Assert.That(actual, Is.EqualTo(Expected(wide, op, bits, mask)), $"{wide}/{op}/{trial}/{bits:X}");
        }
    }

    private static object Expected(bool wide, OpCode op, long a, long b)
    {
        if (op is >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual)
            return op switch
            {
                OpCode.CheckEqual => wide ? a == b : (int)a == (int)b,
                OpCode.CheckNotEqual => wide ? a != b : (int)a != (int)b,
                OpCode.CheckLess => wide ? a < b : (int)a < (int)b,
                _ => wide ? (ulong)a < (ulong)b : (uint)a < (uint)b,
            };
        var result = op switch
        {
            OpCode.And => a & b, OpCode.Or => a | b, OpCode.Xor => a ^ b,
            OpCode.Add => unchecked(a + b), OpCode.Subtract => unchecked(a - b), OpCode.Multiply => unchecked(a * b),
            OpCode.ShiftLeft => wide ? a << (int)b : (int)a << (int)b,
            OpCode.ShiftRight => wide ? a >> (int)b : (int)a >> (int)b,
            _ => wide ? (long)((ulong)a >> (int)b) : (long)((uint)a >> (int)b),
        };
        return wide ? (object)result : (int)result;
    }

    [TestCase(false)] [TestCase(true)]
    public void BothFloatingOperandsPreserveIndependentRepresentations(bool wide)
    {
        var f = Build(wide, OpCode.Xor, bothFloating: true);TypeInference.Run(f.Method);
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Count(i => i.OpCode == OpCode.BitCast), Is.EqualTo(2));
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        var random = new Random(340);byte[] bytes = new byte[8];
        for (var trial = 0; trial < 3000; trial++)
        {
            random.NextBytes(bytes);var a = BitConverter.ToInt64(bytes);random.NextBytes(bytes);var b = BitConverter.ToInt64(bytes);
            object left = wide ? (object)BitConverter.Int64BitsToDouble(a) : BitConverter.Int32BitsToSingle((int)a);
            object right = wide ? (object)BitConverter.Int64BitsToDouble(b) : BitConverter.Int32BitsToSingle((int)b);
            Assert.That(run.Invoke(null, [left, right]), Is.EqualTo(Expected(wide, OpCode.Xor, a, b)));
        }
    }

    [TestCase(false, "floatBits")] [TestCase(true, "floatBits")]
    [TestCase(false, "FLOAT_BITS_3")] [TestCase(true, "FLOAT_BITS_3")]
    public void TemporaryCannotAliasAParameterThroughItsName(bool wide, string parameterName)
    {
        var f = Build(wide, OpCode.Xor);
        f.Method.Parameters[0].Name = f.Float.Name = parameterName;
        f.Method.Parameters[1].Name = f.Integer.Name = "FLOAT_BITS_4";
        TypeInference.Run(f.Method);
        var cast = f.Method.ControlFlowGraph!.Instructions.Single(i => i.OpCode == OpCode.BitCast);
        var result = (LocalVariable)cast.Destination!;
        Assert.That(f.Method.Parameters.All(p => p.ParameterName != result.Name), Is.True);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;var random = new Random(342);
        for (var trial = 0; trial < 3000; trial++)
        {
            var bits = random.NextInt64(long.MinValue, long.MaxValue);var mask = random.NextInt64(long.MinValue, long.MaxValue);
            object value = wide ? (object)BitConverter.Int64BitsToDouble(bits) : BitConverter.Int32BitsToSingle((int)bits);
            object integer = wide ? (object)mask : (int)mask;
            Assert.That(run.Invoke(null, [value, integer]), Is.EqualTo(Expected(wide, OpCode.Xor, bits, mask)));
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void ExplicitInverseBitCastPreservesIntegerBits(bool wide)
    {
        var t = _app.SystemTypes;var integer = wide ? t.SystemInt64Type : t.SystemInt32Type;var floating = wide ? t.SystemDoubleType : t.SystemSingleType;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Unrelated", "Inverse" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", floating, MethodAttributes.Public | MethodAttributes.Static, integer);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "INPUT"), integer);
        var result = new LocalVariable("value", new Register(null, "RESULT"), floating);
        method.ControlFlowGraph = new ISILControlFlowGraph([new(0, OpCode.BitCast, result, floating, input, integer), new(1, OpCode.Return, result)]);
        method.ParameterLocals = [input];method.Locals = [input, result];method.AnalysisWarnings = [];
        DeadCodeEliminator.Run(method);LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;var random = new Random(341);byte[] bytes = new byte[8];
        for (var trial = 0; trial < 3000; trial++)
        {
            random.NextBytes(bytes);var bits = BitConverter.ToInt64(bytes);object value = wide ? (object)bits : (int)bits;
            var actual = run.Invoke(null, [value])!;
            Assert.That(wide ? BitConverter.DoubleToInt64Bits((double)actual) : BitConverter.SingleToInt32Bits((float)actual), Is.EqualTo(wide ? bits : (int)bits));
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void NativeMaskKeepsIntegerBitsAndFloatOnlyOperationsStayNumeric(bool wide)
    {
        var f = Build(wide, OpCode.And);long mask = wide ? long.MaxValue : int.MaxValue;
        f.Operation.SetOperand(2, new Immediate(mask));
        TypeInference.Run(f.Method);
        Assert.That(f.Operation.Operands[2], Is.TypeOf<Immediate>());
        Assert.That(((Immediate)f.Operation.Operands[2]).Value, Is.EqualTo(mask));
        // An earlier inference round may already have made the mask a NaN literal. Recover its exact bits too.
        f = Build(wide, OpCode.And);
        f.Operation.SetOperand(2, wide ? new DoubleLiteral(BitConverter.Int64BitsToDouble(mask)) : new FloatLiteral(BitConverter.Int32BitsToSingle((int)mask)));
        Assert.That(NativeFloatBitRecovery.Run(f.Method), Is.True);
        Assert.That(((Immediate)f.Operation.Operands[2]).Value, Is.EqualTo(mask));
        f = Build(wide, OpCode.Add);f.Operation.IntegerArithmeticWidth = 0;f.Operation.SetOperand(2, new Immediate(0));
        TypeInference.Run(f.Method);
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Any(i => i.OpCode == OpCode.BitCast), Is.False);
        Assert.That(f.Operation.Operands[2], wide ? Is.TypeOf<DoubleLiteral>() : Is.TypeOf<FloatLiteral>());
    }

    [TestCase(false)] [TestCase(true)]
    public void DecodedFloatMoveAndMaskSurviveSsaInferenceAndCleanup(bool wide)
    {
        var f = Build(wide, OpCode.And);var method = f.Method;
        // Synthetic FMOV W1,S0 / X1,D0; AND W2,W1,#0x7fffffff / X2,X1,#0x7fffffffffffffff.
        var native = Disassembler.Disassemble(new[] { wide ? 0x9e660001U : 0x1e260001U, wide ? 0x9240f822U : 0x12007822U }
            .SelectMany(BitConverter.GetBytes).ToArray(), 0x9000).ToList();
        Assert.That(native.Select(i => i.Mnemonic), Is.EqualTo(new[] { Arm64Mnemonic.FMOV, Arm64Mnemonic.AND }));
        var body = new System.Collections.Generic.List<Instruction>();var lifter = new NewArmV8InstructionSet();
        for (var i = 0; i < native.Count; i++) lifter.ConvertInstructionStatement(native[i], native, i, body, [], method);
        body.Add(new(body.Count, OpCode.Return, new Register(null, "X2")));
        method.ParameterOperands = [new Register(null, "V0"), new Register(null, "X3")];
        method.ControlFlowGraph = new ISILControlFlowGraph(body);method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method);LocalVariables.CreateAll(method);LocalVariables.ResolveTypesAndFields(method);
        for (var i = 0; i < 3; i++) { ConstantFolder.Run(method);SsaSimplifier.Run(method);LocalVariables.PropagateTypes(method); }
        DeadCodeEliminator.Run(method);SsaForm.Remove(method);CopyCoalescer.Run(method);Simplifier.Simplify(method);LocalVariables.RemoveUnused(method);
        Assert.That(method.ControlFlowGraph.Instructions.Count(i => i.OpCode == OpCode.BitCast), Is.EqualTo(1));
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;var random = new Random(339);byte[] bytes = new byte[8];
        for (var trial = 0; trial < 6000; trial++)
        {
            random.NextBytes(bytes);var bits = BitConverter.ToInt64(bytes);
            object value = wide ? (object)BitConverter.Int64BitsToDouble(bits) : BitConverter.Int32BitsToSingle((int)bits);
            object unused = wide ? (object)0L : 0;
            object expected = wide ? (object)(bits & long.MaxValue) : (int)bits & int.MaxValue;
            Assert.That(run.Invoke(null, [value, unused]), Is.EqualTo(expected));
        }
    }

    [TestCase("unknown-width")] [TestCase("wrong-width")] [TestCase("unknown-source")] [TestCase("pointer-source")]
    [TestCase("mixed-float-width")] [TestCase("float-shift-count")] [TestCase("address-result")]
    [TestCase("parameter-result")] [TestCase("multiple-definitions")] [TestCase("memory-source")]
    public void UnprovedRepresentationsAreLeftAlone(string shape)
    {
        var f = Build(false, shape == "float-shift-count" ? OpCode.ShiftLeft : OpCode.And);
        switch (shape)
        {
            case "unknown-width": f.Operation.IntegerArithmeticWidth = 0;break;
            case "wrong-width": f.Operation.IntegerArithmeticWidth = 64;break;
            case "unknown-source": f.Integer.Type = null;break;
            case "pointer-source": f.Integer.Type = _app.SystemTypes.SystemIntPtrType;break;
            case "mixed-float-width": f.Integer.Type = _app.SystemTypes.SystemDoubleType;break;
            case "float-shift-count": f.Operation.SetOperand(2, f.Float);break;
            case "address-result": f.Method.ControlFlowGraph!.Blocks.First(b => b.Instructions.Contains(f.Operation)).Instructions.Add(new(-1, OpCode.Move, new MemoryOperand(f.Result), new Immediate(1)));break;
            case "parameter-result": f.Operation.SetOperand(0, f.Integer);break;
            case "multiple-definitions": f.Method.ControlFlowGraph!.Blocks.First(b => b.Instructions.Contains(f.Operation)).Instructions.Insert(0, new(-1, OpCode.Move, f.Result, new Immediate(0)));break;
            case "memory-source": f.Operation.SetOperand(2, new MemoryOperand(f.Integer));break;
        }
        var before = string.Join("\n", f.Method.ControlFlowGraph!.Instructions);var locals = f.Method.Locals.ToArray();
        Assert.That(NativeFloatBitRecovery.Run(f.Method), Is.False);
        Assert.That(string.Join("\n", f.Method.ControlFlowGraph.Instructions), Is.EqualTo(before));
        Assert.That(f.Method.Locals, Is.EqualTo(locals));
    }
}
