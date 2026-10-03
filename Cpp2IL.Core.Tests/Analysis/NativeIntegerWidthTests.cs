using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeIntegerWidthTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static Register R(string name) => new(null, name);
    private InjectedMethodAnalysisContext Method(TypeAnalysisContext result, params TypeAnalysisContext[] arguments) =>
        new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "IntegerWidths", _app.SystemTypes.SystemObjectType,
            TypeAttributes.Public).InjectMethodContext("Flow", result, MethodAttributes.Public | MethodAttributes.Static, arguments);
    private Type Emit(MethodAnalysisContext method, bool recoverPacked = false, bool recoverFlags = false)
    {
        method.DominatorInfo = new(method.ControlFlowGraph!); SsaForm.Build(method); LocalVariables.CreateAll(method);
        LocalVariables.ResolveTypesAndFields(method);
        if (recoverFlags) FlagConditionRecovery.Run(method);
        if (recoverPacked) { IdiomRecovery.Run(method); LocalVariables.PropagateTypes(method); }
        for (var i = 0; i < 4; i++) { ConstantFolder.Run(method); SsaSimplifier.Run(method); LocalVariables.PropagateTypes(method); }
        DeadCodeEliminator.Run(method); SsaForm.Remove(method); CopyCoalescer.Run(method); Simplifier.Simplify(method);
        LocalVariables.RemoveUnused(method); return new AggregateExecutionHarness(_app).Emit(method);
    }

    [TestCase(32)] [TestCase(64)]
    public void SignedDivisionRetainsNativeOperandWidth(int width)
    {
        var scalar = width == 32 ? _app.SystemTypes.SystemInt32Type : _app.SystemTypes.SystemInt64Type;
        var method = Method(scalar, scalar, scalar); method.ParameterOperands = [R("X0"), R("X1")];
        // SDIV W2,W0,W1 / SDIV X2,X0,X1.
        var native = Disassembler.Disassemble(BitConverter.GetBytes(width == 32 ? 0x1AC10C02U : 0x9AC10C02U), 0x9000).ToList();
        var body = new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        Assert.That(body.Single(i => i.OpCode == OpCode.Divide).IntegerArithmeticWidth, Is.EqualTo(width));
        body.Add(new(1, OpCode.Return, R("X2"))); method.ControlFlowGraph = new(body);
        var run = Emit(method).GetMethod("Flow")!;
        foreach (var a in new[] { -42, -1, 0, 42 }) foreach (var b in new[] { -3, -1, 1, 3 })
        {
            object x = width == 32 ? (object)a : (long)a; object y = width == 32 ? (object)b : (long)b;
            Assert.That(Convert.ToInt64(run.Invoke(null, [x, y])), Is.EqualTo((long)(a / b)));
        }
    }

    [TestCase(32, false)] [TestCase(32, true)] [TestCase(64, false)] [TestCase(64, true)]
    public void SignedNativeComparisonReadsItsOwnWidthFromAWideLocal(int width, bool recoverFlags)
    {
        var method = Method(_app.SystemTypes.SystemBooleanType, _app.SystemTypes.SystemInt64Type);
        method.ParameterOperands = [R("X0")];
        // CMP W0/X0, #21, followed by the LE condition !(N==V) || Z.
        var native = Disassembler.Disassemble(BitConverter.GetBytes(width == 32 ? 0x7100541fU : 0xF100541fU), 0x9000).ToList();
        var body = new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        body.Add(new(-1, OpCode.CheckEqual, R("nv"), R("N"), R("V")));
        body.Add(new(-1, OpCode.Not, R("less"), R("nv")));
        body.Add(new(-1, OpCode.Or, R("le"), R("less"), R("Z")));
        var yes = new Instruction(-1, OpCode.Move, R("result"), new Immediate(1));
        body.Add(new(-1, OpCode.ConditionalJump, yes, R("le")));
        body.Add(new(-1, OpCode.Move, R("result"), new Immediate(0)));
        body.Add(new(-1, OpCode.Return, R("result"))); body.Add(yes);
        body.Add(new(-1, OpCode.Return, R("result")));
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ControlFlowGraph = new(body);
        var run = Emit(method, recoverFlags: recoverFlags).GetMethod("Flow")!;
        long[] edges = [long.MinValue, long.MaxValue, int.MinValue, int.MaxValue, -1, 0, 20, 21, 22,
            uint.MaxValue, 0x100000000L, 0x180000000L, unchecked((long)0xFFFFFFFF00000015UL)];
        var random = new Random(471);
        for (var trial = 0; trial < 2000; trial++)
        {
            var value = trial < edges.Length ? edges[trial] : random.NextInt64(long.MinValue, long.MaxValue);
            var expected = width == 32 ? unchecked((int)value) <= 21 : value <= 21;
            Assert.That(run.Invoke(null, [value]), Is.EqualTo(expected), $"width={width} value=0x{value:X}");
        }
    }

    [Test]
    public void ExecutedSignedWordLoadExtendsBeforeWideAddition()
    {
        var method = Method(_app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt32Type);
        method.ParameterOperands = [R("input")];
        var load = new Instruction(0, OpCode.Move, R("loaded"), R("input")) { NativeMemoryAccess = new(4, 64, true, false, false), MemoryAccessSize = 4 };
        method.ControlFlowGraph = new ISILControlFlowGraph([load,
            new(1, OpCode.Add, R("sum"), R("loaded"), new Immediate(4)) { IntegerArithmeticWidth = 64 }, new(2, OpCode.Return, R("sum"))]);
        var generated = Emit(method).GetMethod("Flow")!;
        var random = new Random(300); int[] edges = [int.MinValue, int.MaxValue, -1, 0, 1];
        for (var trial = 0; trial < 6000; trial++)
        {
            var input = trial < edges.Length ? edges[trial] : unchecked((int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1));
            Assert.That(generated.Invoke(null, [input]), Is.EqualTo((long)input + 4));
        }
    }

    [TestCase("Byte", 1)] [TestCase("UInt16", 2)] [TestCase("UInt32", 4)]
    public void UnsignedStorageIsFirstReinterpretedAtItsSignedTransferWidth(string name, int size)
    {
        var type = _app.AllTypes.First(t => t.FullName == "System." + name);
        var method = Method(_app.SystemTypes.SystemInt64Type, type);
        var source = new LocalVariable("input", R("input"), type); var result = new LocalVariable("result", R("result"), type);
        var load = new Instruction(0, OpCode.Move, result, source) { NativeMemoryAccess = new(size, 64, true, false, false), MemoryAccessSize = size };
        method.Locals = [source, result]; method.ParameterLocals = [source]; method.ControlFlowGraph = new ISILControlFlowGraph([load, new(1, OpCode.Return, result)]);
        Assert.That(NativeIntegerLoadRecovery.Run(method), Is.True);
        Assert.That(method.ControlFlowGraph.Instructions.Count(i => i.OpCode == OpCode.Convert), Is.EqualTo(2));
        Assert.That(((TypeAnalysisContext)load.Operands[1]).FullName, Is.EqualTo(size == 1 ? "System.SByte" : size == 2 ? "System.Int16" : "System.Int32"));
        Assert.That(result.Type, Is.SameAs(_app.SystemTypes.SystemInt64Type));
        Assert.That(NativeIntegerLoadRecovery.Run(method), Is.False);
    }

    [TestCase("Byte", 1, 32)] [TestCase("Byte", 1, 64)]
    [TestCase("UInt16", 2, 32)] [TestCase("UInt16", 2, 64)]
    [TestCase("UInt32", 4, 32)] [TestCase("UInt32", 4, 64)]
    public void ExecutedLoadExtensionDistinguishesSignedXFromZeroExtendedW(string name, int size, int registerWidth)
    {
        var type = _app.AllTypes.First(t => t.FullName == "System." + name);
        var method = Method(_app.SystemTypes.SystemInt64Type, type); method.ParameterOperands = [R("input")];
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, OpCode.Move, R("loaded"), R("input")) { NativeMemoryAccess = new(size, registerWidth, true, false, false), MemoryAccessSize = size },
            new(1, OpCode.Add, R("result"), R("loaded"), new Immediate(4)) { IntegerArithmeticWidth = 64 }, new(2, OpCode.Return, R("result"))]);
        var run = Emit(method).GetMethod("Flow")!; var random = new Random(304);
        uint[] edges = [0, 1, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff, 0x7fffffff, 0x80000000, uint.MaxValue];
        for (var trial = 0; trial < 3000; trial++)
        {
            var value = trial < edges.Length ? edges[trial] : (uint)random.NextInt64(0, (long)uint.MaxValue + 1);
            object input = size == 1 ? (object)(byte)value : size == 2 ? (object)(ushort)value : value;
            long extended = size == 1 ? unchecked((sbyte)value) : size == 2 ? unchecked((short)value) : unchecked((int)value);
            if (registerWidth == 32) extended = unchecked((uint)extended);
            Assert.That(run.Invoke(null, [input]), Is.EqualTo(extended + 4));
        }
    }

    [TestCase(OpCode.CheckEqual, 1)] [TestCase(OpCode.CheckNotEqual, 0)]
    public void WordEqualityFoldsAfterTruncatingBothConstants(OpCode op, int expected)
    {
        var compare = new Instruction(0, op, R("result"), new Immediate(-1), new Immediate(uint.MaxValue)) { IntegerComparisonWidth = 32 };
        Assert.That(ConstantFolder.Run(new ISILControlFlowGraph([compare])), Is.True);
        Assert.That(((Immediate)compare.Operands[1]).Value, Is.EqualTo(expected));
    }

    [TestCase("partial")] [TestCase("ordered")] [TestCase("float")] [TestCase("unknown")] [TestCase("pointer")]
    public void LoadExtensionNeedsACompleteKnownIntegerRead(string kind)
    {
        var source = new LocalVariable("input", R("input"), kind == "float" ? _app.SystemTypes.SystemSingleType
            : kind == "unknown" ? null : kind == "pointer" ? new ByRefTypeAnalysisContext(_app.SystemTypes.SystemInt32Type) : _app.SystemTypes.SystemInt32Type);
        var result = new LocalVariable("result", R("result")); var method = Method(_app.SystemTypes.SystemInt64Type);
        var load = new Instruction(0, OpCode.Move, result, source) { NativeMemoryAccess = new(kind == "partial" ? 2 : 4, 64, true, false, kind == "ordered") };
        method.ControlFlowGraph = new ISILControlFlowGraph([load]); method.Locals = [source, result];
        Assert.That(NativeIntegerLoadRecovery.Run(method), Is.False); Assert.That(load.OpCode, Is.EqualTo(OpCode.Move));
    }

    [TestCase(32, "BFI")] [TestCase(64, "BFI")] [TestCase(32, "BFXIL")] [TestCase(64, "BFXIL")]
    [TestCase(32, "UBFX")] [TestCase(64, "UBFX")] [TestCase(32, "SBFX")] [TestCase(64, "SBFX")]
    [TestCase(32, "UBFIZ")] [TestCase(64, "UBFIZ")] [TestCase(32, "SBFIZ")] [TestCase(64, "SBFIZ")]
    public void ExecutedNativeBitFieldsKeepFullWidthAndUntouchedBits(int bits, string kind)
    {
        var random = new Random(301 + bits);
        foreach (var (lsb, width) in new[] { (1, 1), (8, 8), (bits / 2, bits / 2), (bits - 1, 1), (0, bits) })
        {
            var insertion = kind is "BFI" or "UBFIZ" or "SBFIZ";
            var baseCode = kind is "BFI" or "BFXIL" ? 0x33000000U : kind.StartsWith("S") ? 0x13000000U : 0x53000000U;
            if (bits == 64) baseCode |= 0x80400000U;
            var immr = insertion ? (bits - lsb) % bits : lsb;
            var imms = insertion ? width - 1 : lsb + width - 1;
            var word = baseCode | ((uint)immr << 16) | ((uint)imms << 10) | (1U << 5);
            var native = Disassembler.Disassemble(BitConverter.GetBytes(word), 0x9000).ToList();
            var type = bits == 32 ? _app.SystemTypes.SystemInt32Type : _app.SystemTypes.SystemInt64Type;
            var method = Method(type, type, type); method.ParameterOperands = [R("X0"), R("X1")];
            var body = new List<Instruction>(); new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
            body.Add(new(body.Count, OpCode.Return, R("X0"))); method.ControlFlowGraph = new ISILControlFlowGraph(body);
            var run = Emit(method).GetMethod("Flow")!;
            for (var trial = 0; trial < 1000; trial++)
            {
                ulong Next() => unchecked((ulong)random.NextInt64()) | (trial % 2 == 0 ? 1UL << 63 : 0);
                var old = Next(); var source = Next(); var sourceStart = insertion ? 0 : lsb; var destStart = insertion ? lsb : 0;
                var result = kind is "BFI" or "BFXIL" ? old : 0UL;
                for (var bit = 0; bit < width; bit++)
                {
                    var mask = 1UL << (destStart + bit); result &= ~mask;
                    if (((source >> (sourceStart + bit)) & 1) != 0) result |= mask;
                }
                if (kind is "SBFX" or "SBFIZ" && ((source >> (sourceStart + width - 1)) & 1) != 0)
                    for (var bit = destStart + width; bit < bits; bit++) result |= 1UL << bit;
                object a = bits == 32 ? (object)unchecked((int)old) : unchecked((long)old);
                object b = bits == 32 ? (object)unchecked((int)source) : unchecked((long)source);
                var actual = run.Invoke(null, [a, b]);
                Assert.That(bits == 32 ? unchecked((uint)(int)actual!) : unchecked((ulong)(long)actual!),
                    Is.EqualTo(bits == 32 ? (uint)result : result), $"{kind} {bits} lsb={lsb} width={width}");
            }
        }
    }

    [TestCase(OpCode.Add)] [TestCase(OpCode.Subtract)] [TestCase(OpCode.Or)] [TestCase(OpCode.Xor)] [TestCase(OpCode.Multiply)]
    public void IdentityFoldCannotDiscardNativeRegisterExtension(OpCode op)
    {
        var source = new LocalVariable("source", R("source"), _app.SystemTypes.SystemInt32Type);
        var result = new LocalVariable("result", R("result"), _app.SystemTypes.SystemInt64Type);
        var instruction = new Instruction(0, op, result, source, new Immediate(op == OpCode.Multiply ? 1 : 0)) { IntegerArithmeticWidth = 64 };
        Assert.That(ConstantFolder.Run(new ISILControlFlowGraph([instruction])), Is.False);
    }

    [TestCase(8, 8)] [TestCase(16, 8)] [TestCase(24, 8)] [TestCase(6, 26)] [TestCase(1, 31)]
    public void ExecutedUnsignedBitFieldReadsPackedMetadataFields(int shift, int width)
    {
        var color = _app.AllTypes.First(t => t.FullName == "UnityEngine.Color32");
        var method = Method(_app.SystemTypes.SystemInt32Type, color); method.ParameterOperands = [R("X0")];
        var word = 0x53000001U | ((uint)shift << 16) | ((uint)(shift + width - 1) << 10);
        var native = Disassembler.Disassemble(BitConverter.GetBytes(word), 0x9000).ToList();
        var body = new List<Instruction>(); new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        body.Add(new(body.Count, OpCode.Return, R("X1"))); method.ControlFlowGraph = new ISILControlFlowGraph(body);
        var run = Emit(method, recoverPacked: true).GetMethod("Flow")!;
        var inputType = run.GetParameters()[0].ParameterType; var random = new Random(305);
        for (var trial = 0; trial < 3000; trial++)
        {
            var bits = (uint)random.NextInt64(0, (long)uint.MaxValue + 1);
            var input = Activator.CreateInstance(inputType)!;
            inputType.GetField("rgba")!.SetValue(input, unchecked((int)bits));
            foreach (var (name, offset) in new[] { ("r", 0), ("g", 8), ("b", 16), ("a", 24) })
                inputType.GetField(name)!.SetValue(input, (byte)(bits >> offset));
            Assert.That(run.Invoke(null, [input]), Is.EqualTo((int)((bits >> shift) & ((1U << width) - 1))));
        }
    }
}
