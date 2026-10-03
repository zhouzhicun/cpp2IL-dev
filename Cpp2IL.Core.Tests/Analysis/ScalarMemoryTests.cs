using System;
using System.Linq;
using System.Reflection;
using System.Reflection.Emit;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using OpCode = Cpp2IL.Core.ISIL.OpCode;

namespace Cpp2IL.Core.Tests.Analysis;

public class ScalarMemoryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name)) { Type = type };

    [TestCase(0x39400008U, 1, 32, false, false, false)] // LDRB W8,[X0]
    [TestCase(0x79400008U, 2, 32, false, false, false)]
    [TestCase(0xB9400008U, 4, 32, false, false, false)]
    [TestCase(0xF9400008U, 8, 64, false, false, false)]
    [TestCase(0x39C00008U, 1, 32, true, false, false)]
    [TestCase(0x39800008U, 1, 64, true, false, false)]
    [TestCase(0x79C00008U, 2, 32, true, false, false)]
    [TestCase(0x79800008U, 2, 64, true, false, false)]
    [TestCase(0xB9800008U, 4, 64, true, false, false)]
    [TestCase(0xB8400008U, 4, 32, false, false, false)] // LDUR W8,[X0]
    [TestCase(0xB8800008U, 4, 64, true, false, false)]
    [TestCase(0x88DFFC08U, 4, 32, false, false, true)] // LDAR
    [TestCase(0xBD400008U, 4, 32, false, true, false)]
    [TestCase(0xFD400008U, 8, 64, false, true, false)]
    [TestCase(0x39000008U, 1, 32, false, false, false)] // STRB
    [TestCase(0x79000008U, 2, 32, false, false, false)]
    [TestCase(0xB9000008U, 4, 32, false, false, false)]
    [TestCase(0xF9000008U, 8, 64, false, false, false)]
    [TestCase(0x889FFC08U, 4, 32, false, false, true)] // STLR
    [TestCase(0xBD000008U, 4, 32, false, true, false)]
    public void NativeDecoderRetainsRepresentationAndOrdering(uint code, int bytes, int width, bool signed, bool floating, bool ordered)
    {
        var native = Disassembler.Disassemble(BitConverter.GetBytes(code), 0x8000).Single();
        var expected = new NativeMemoryAccess(bytes, width, signed, floating, ordered);
        Assert.That(Arm64MemoryAccessWidth.Describe(native), Is.EqualTo(expected));
        var method = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Scalar", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, []);
        System.Collections.Generic.List<Instruction> lifted = [];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native, [native], 0, lifted, [], method);
        Assert.That(lifted.Single(i => i.Operands.Any(o => o is MemoryOperand)).NativeMemoryAccess, Is.EqualTo(expected));
    }

    [TestCase(0)] [TestCase(1)]
    public void LdpswReadsAdjacentSignedWordsIntoFullWidthDestinations(int lane)
    {
        var native = Disassembler.Disassemble(BitConverter.GetBytes(0x69400500U), 0).Single(); // LDPSW X0,X1,[X8]
        Assert.That(native.Mnemonic, Is.EqualTo(Arm64Mnemonic.LDPSW));
        var method = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Pair", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, []);
        System.Collections.Generic.List<Instruction> lifted = [];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native, [native], 0, lifted, [], method);
        var read = lifted.Where(i => i.Operands.Count == 2 && i.Operands[1] is MemoryOperand).ElementAt(lane);
        var address = (MemoryOperand)read.Operands[1];
        Assert.That(address.Addend, Is.EqualTo(lane * 4));
        var pointer = L("p", new ByRefTypeAnalysisContext(_app.SystemTypes.SystemByteType));
        var result = L("r");
        read.SetOperands(result, new MemoryOperand(pointer, addend: address.Addend));
        Assert.That(ScalarMemoryRecovery.TryLift(read, 8), Is.True);
        var executable = new DynamicMethod("ldpsw", typeof(long), [typeof(byte[]), typeof(int)]);
        var body = Body();
        ScalarMemoryEmission.Emit(read, body.Instructions, (_, _) => {
            body.Instructions.Add(CilOpCodes.Ldarg_0); body.Instructions.Add(CilOpCodes.Ldarg_1);
            body.Instructions.Add(CilOpCodes.Ldelema, new ModuleDefinition("test").CorLibTypeFactory.Byte.Type);
        }, (_, _) => { });
        body.Instructions.Add(CilOpCodes.Ret); Compile(body, executable);
        var run = executable.CreateDelegate<Func<byte[], int, long>>();
        var rng = new Random(100103); var data = new byte[16];
        for (var n = 0; n < 1000; n++)
        {
            rng.NextBytes(data);
            Assert.That(run(data, 1), Is.EqualTo((long)BitConverter.ToInt32(data, 1 + lane * 4)));
        }
    }

    [TestCase(1, 32, false)]
    [TestCase(2, 32, false)]
    [TestCase(4, 32, false)]
    [TestCase(8, 64, false)]
    [TestCase(1, 32, true)]
    [TestCase(1, 64, true)]
    [TestCase(2, 32, true)]
    [TestCase(2, 64, true)]
    [TestCase(4, 64, true)]
    public void EmittedReadUsesActualBytesAndNativeExtension(int bytes, int width, bool signed)
    {
        var pointer = L("p", new ByRefTypeAnalysisContext(_app.SystemTypes.SystemByteType));
        var result = L("r");
        var instruction = new Instruction(0, OpCode.Move, result, new MemoryOperand(pointer, addend: 2))
            { NativeMemoryAccess = new(bytes, width, signed, false, false), MemoryAccessSize = bytes };
        Assert.That(ScalarMemoryRecovery.TryLift(instruction, 8), Is.True);
        Assert.That(instruction.Destination, Is.SameAs(result));
        Assert.That(instruction.Sources.Count, Is.EqualTo(1));
        var method = new DynamicMethod("read", typeof(ulong), [typeof(byte[]), typeof(int)]);
        var body = Body();
        ScalarMemoryEmission.Emit(instruction, body.Instructions,
            (_, _) => Address(body),
            (_, _) =>
            {
                if (width == 32) body.Instructions.Add(CilOpCodes.Conv_U4);
                body.Instructions.Add(CilOpCodes.Conv_U8);
            });
        body.Instructions.Add(CilOpCodes.Ret);
        Compile(body, method);
        var read = method.CreateDelegate<Func<byte[], int, ulong>>();
        var rng = new Random(9781 + bytes + width);
        byte[] data = new byte[32];
        for (var n = 0; n < 3000; n++)
        {
            rng.NextBytes(data);
            if (n < 3) Array.Fill(data, (byte)(n == 0 ? 0 : n == 1 ? 0xFF : 0x80));
            ulong expected = 0;
            for (var b = 0; b < bytes; b++) expected |= (ulong)data[3 + b] << (8 * b);
            if (signed && bytes < 8 && (expected & (1UL << (bytes * 8 - 1))) != 0)
                expected |= ulong.MaxValue << (bytes * 8);
            if (width == 32) expected &= uint.MaxValue;
            Assert.That(read(data, 1), Is.EqualTo(expected), $"case {n}");
        }
    }

    [TestCase(1)] [TestCase(2)] [TestCase(4)] [TestCase(8)]
    public void EmittedStoreWritesOnlyNativeWidthAndKeepsAdjacentBytes(int bytes)
    {
        var pointer = L("p", new PointerTypeAnalysisContext(_app.SystemTypes.SystemByteType));
        var value = L("v", _app.SystemTypes.SystemUInt64Type);
        var instruction = new Instruction(0, OpCode.Move, new MemoryOperand(pointer, addend: 2), value)
            { NativeMemoryAccess = new(bytes, bytes == 8 ? 64 : 32, false, false, false) };
        Assert.That(ScalarMemoryRecovery.TryLift(instruction, 8), Is.True);
        Assert.That(instruction.Destination, Is.Null);
        Assert.That(instruction.Sources.Count, Is.EqualTo(2));
        var method = new DynamicMethod("write", typeof(void), [typeof(byte[]), typeof(int), typeof(ulong)]);
        var body = Body();
        ScalarMemoryEmission.Emit(instruction, body.Instructions,
            (operand, _) => { if (ReferenceEquals(operand, pointer)) Address(body); else body.Instructions.Add(CilOpCodes.Ldarg_2); },
            (_, _) => Assert.Fail("a memory write must not define its address"));
        body.Instructions.Add(CilOpCodes.Ret);
        Compile(body, method);
        var write = method.CreateDelegate<Action<byte[], int, ulong>>();
        var rng = new Random(7719 + bytes);
        byte[] data = new byte[32];
        for (var n = 0; n < 3000; n++)
        {
            rng.NextBytes(data);
            var expected = data.ToArray();
            var valueBits = n == 0 ? ulong.MaxValue : BitConverter.ToUInt64(data);
            for (var b = 0; b < bytes; b++) expected[3 + b] = (byte)(valueBits >> (b * 8));
            write(data, 1, valueBits);
            Assert.That(data, Is.EqualTo(expected), $"case {n}");
        }
    }

    [TestCase("class")] [TestCase("aggregate")] [TestCase("unknown")] [TestCase("index")] [TestCase("no_native")]
    public void IncompleteOrNonScalarAddressEvidenceIsNotLifted(string shape)
    {
        var type = shape == "class" ? _app.SystemTypes.SystemObjectType
            : shape == "aggregate" ? _app.SystemTypes.SystemValueTypeType : _app.SystemTypes.SystemByteType;
        var pointer = L("p", shape == "unknown" ? null : new ByRefTypeAnalysisContext(type));
        var instruction = new Instruction(0, OpCode.Move, L("r"), new MemoryOperand(pointer, shape == "index" ? L("i") : null))
            { NativeMemoryAccess = shape == "no_native" ? null : new(4, 32, false, false, false) };
        Assert.That(ScalarMemoryRecovery.TryLift(instruction, 8), Is.False);
        Assert.That(instruction.OpCode, Is.EqualTo(OpCode.Move));
    }

    [TestCase(4)] [TestCase(8)]
    public void FloatingMemoryTransfersPreserveBitsWithoutNumericIntegerConversion(int bytes)
    {
        var type = bytes == 4 ? _app.SystemTypes.SystemSingleType : _app.SystemTypes.SystemDoubleType;
        var pointer = L("p", new ByRefTypeAnalysisContext(_app.SystemTypes.SystemByteType));
        var value = L("v");
        var read = new Instruction(0, OpCode.Move, value, new MemoryOperand(pointer)) { NativeMemoryAccess = new(bytes, bytes * 8, false, true, false) };
        Assert.That(ScalarMemoryRecovery.TryLift(read, 8), Is.True);
        Assert.That(value.Type, Is.SameAs(type));
        var write = new Instruction(1, OpCode.Move, new MemoryOperand(pointer), value) { NativeMemoryAccess = read.NativeMemoryAccess };
        Assert.That(ScalarMemoryRecovery.TryLift(write, 8), Is.True);
        var clrType = bytes == 4 ? typeof(float) : typeof(double);
        var reader = new DynamicMethod("fpRead", clrType, [typeof(byte[]), typeof(int)]);
        var writer = new DynamicMethod("fpWrite", typeof(void), [typeof(byte[]), typeof(int), clrType]);
        var readBody = Body(); var writeBody = Body();
        ScalarMemoryEmission.Emit(read, readBody.Instructions, (_, _) => Address(readBody), (_, _) => { });
        ScalarMemoryEmission.Emit(write, writeBody.Instructions,
            (operand, _) => { if (ReferenceEquals(operand, pointer)) Address(writeBody); else writeBody.Instructions.Add(CilOpCodes.Ldarg_2); }, (_, _) => Assert.Fail());
        readBody.Instructions.Add(CilOpCodes.Ret); writeBody.Instructions.Add(CilOpCodes.Ret);
        Compile(readBody, reader); Compile(writeBody, writer);
        var rng = new Random(312 + bytes);
        byte[] data = new byte[16]; byte[] copied = new byte[16];
        for (var n = 0; n < 3000; n++)
        {
            rng.NextBytes(data); Array.Fill(copied, (byte)0xCE);
            if (bytes == 4)
            {
                var got = reader.CreateDelegate<Func<byte[], int, float>>()(data, 1);
                Assert.That(BitConverter.SingleToInt32Bits(got), Is.EqualTo(BitConverter.ToInt32(data, 1)));
                writer.CreateDelegate<Action<byte[], int, float>>()(copied, 1, got);
            }
            else
            {
                var got = reader.CreateDelegate<Func<byte[], int, double>>()(data, 1);
                Assert.That(BitConverter.DoubleToInt64Bits(got), Is.EqualTo(BitConverter.ToInt64(data, 1)));
                writer.CreateDelegate<Action<byte[], int, double>>()(copied, 1, got);
            }
            for (var b = 0; b < copied.Length; b++) Assert.That(copied[b], Is.EqualTo(b >= 1 && b <= bytes ? data[b] : 0xCE));
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void OrderedAccessRetainsVolatilePrefixAndEvidenceResetsOnRewrite(bool store)
    {
        var pointer = L("p", new ByRefTypeAnalysisContext(_app.SystemTypes.SystemInt32Type));
        var value = L("v", _app.SystemTypes.SystemInt32Type);
        var instruction = new Instruction(0, OpCode.Move, store ? [new MemoryOperand(pointer), value] : [value, new MemoryOperand(pointer)])
            { NativeMemoryAccess = new(4, 32, false, false, true) };
        Assert.That(ScalarMemoryRecovery.TryLift(instruction, 8), Is.True);
        if (!store) Assert.That(value.Type, Is.SameAs(_app.SystemTypes.SystemUInt32Type), "W loads zero-extend even through a signed managed pointee");
        var body = Body();
        ScalarMemoryEmission.Emit(instruction, body.Instructions, (_, _) => { }, (_, _) => { });
        Assert.That(body.Instructions.Any(i => i.OpCode == CilOpCodes.Volatile), Is.True);
        instruction.OpCode = OpCode.Nop;
        Assert.That(instruction.NativeMemoryAccess, Is.Null);
        Assert.That(instruction.MemoryAccessSize, Is.Zero);
    }

    [Test]
    public void NarrowLoadDoesNotTruncateAnotherReachingRegisterValue()
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "MemoryMerge" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemUInt32Type, MethodAttributes.Public | MethodAttributes.Static,
            new SzArrayTypeAnalysisContext(t.SystemByteType), t.SystemBooleanType, t.SystemUInt32Type);
        var p = method.Parameters.Select((a, i) => new LocalVariable(a.ParameterName, new(null, "P" + i), a.ParameterType) { ParameterIndex = i }).ToArray();
        var result = L("result", t.SystemUInt32Type);
        var pointer = L("pointer", new ByRefTypeAnalysisContext(t.SystemByteType));
        var read = new Instruction(-1, OpCode.Move, result, new MemoryOperand(pointer))
            { MemoryAccessSize = 1, NativeMemoryAccess = new(1, 32, false, false, false) };
        var start = new Block(); var load = new Block(); var end = new Block();
        start.Instructions = [new(-1, OpCode.Move, result, p[2]), new(-1, OpCode.ConditionalJump, load, p[1])];
        load.Instructions = [new(-1, OpCode.Move, pointer, new AddressOf(new ArrayAccess(p[0], new Immediate(0)))), read, new(-1, OpCode.Jump, end)];
        end.Instructions = [new(-1, OpCode.Return, result)];
        var cfg = method.ControlFlowGraph = new([]);
        cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, start, load, end, cfg.ExitBlock];
        void Link(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        Link(cfg.EntryBlock, start); Link(start, end); Link(start, load); Link(load, end); Link(end, cfg.ExitBlock);
        for (var i = 0; i < cfg.Blocks.Count; i++) { cfg.Blocks[i].ID = i; cfg.Blocks[i].CalculateBlockType(); }
        method.ParameterLocals = [.. p]; method.Locals = [.. p, result, pointer]; method.AnalysisWarnings = [];
        Assert.That(ScalarMemoryRecovery.TryLift(read, 8), Is.True);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        foreach (var value in new uint[] { 0, 255, 256, 858, 65536, uint.MaxValue })
        {
            Assert.That(run.Invoke(null, [new byte[] { 201 }, false, value]), Is.EqualTo(value));
            Assert.That(run.Invoke(null, [new byte[] { 201 }, true, value]), Is.EqualTo(201U));
        }
    }

    [Test]
    public void FieldResolutionCannotTurnWideBytePointerReadIntoPrimitiveInternalField()
    {
        var types = _app.SystemTypes;
        var method = new InjectedMethodAnalysisContext(types.SystemObjectType, "ReadWord", types.SystemUInt32Type, MethodAttributes.Static, []);
        var pointer = L("p", new ByRefTypeAnalysisContext(types.SystemByteType));
        var result = L("r");
        var read = new Instruction(0, OpCode.Move, result, new MemoryOperand(pointer)) { NativeMemoryAccess = new(4, 32, false, false, false), MemoryAccessSize = 4 };
        method.ControlFlowGraph = new ISILControlFlowGraph([read, new(1, OpCode.Return, result)]);
        Assert.That(MetadataResolver.ResolveFieldOffsets(method), Is.True);
        Assert.That(result.Type, Is.SameAs(types.SystemUInt32Type));
        Assert.That(read.OpCode, Is.EqualTo(OpCode.ReadMemory));
        Assert.That(read.Operands[2], Is.TypeOf<MemoryOperand>());
        Assert.That(MetadataResolver.ResolveFieldOffsets(method), Is.False);
        Assert.That(ScalarMemoryRecovery.TryLift(read, 8), Is.False);
    }

    private static CilMethodBody Body() => new();
    private static void Address(CilMethodBody body)
    {
        body.Instructions.Add(CilOpCodes.Ldarg_0);
        body.Instructions.Add(CilOpCodes.Ldarg_1);
        body.Instructions.Add(CilOpCodes.Ldelema, new ModuleDefinition("test").CorLibTypeFactory.Byte.Type);
    }

    // Execute the production emitter's actual CIL with the CLR; no simulated loads or extension rules.
    private static void Compile(CilMethodBody body, DynamicMethod method)
    {
        var opcodes = typeof(OpCodes).GetFields().Where(f => f.FieldType == typeof(System.Reflection.Emit.OpCode))
            .Select(f => (System.Reflection.Emit.OpCode)f.GetValue(null)!).ToDictionary(op => op.Name!);
        var il = method.GetILGenerator();
        foreach (var instruction in body.Instructions)
        {
            var opcode = opcodes[instruction.OpCode.Mnemonic];
            if (instruction.OpCode == CilOpCodes.Ldelema) il.Emit(opcode, typeof(byte));
            else if (instruction.OpCode == CilOpCodes.Unaligned) il.Emit(opcode, Convert.ToByte(instruction.Operand));
            else if (instruction.Operand is byte b) il.Emit(opcode, b);
            else if (instruction.Operand is long l) il.Emit(opcode, l);
            else if (instruction.Operand is int n) il.Emit(opcode, n);
            else if (instruction.Operand == null) il.Emit(opcode);
            else throw new NotSupportedException(instruction.ToString());
        }
    }
}
