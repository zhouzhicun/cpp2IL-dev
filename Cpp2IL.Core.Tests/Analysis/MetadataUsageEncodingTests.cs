using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using LibCpp2IL;

namespace Cpp2IL.Core.Tests.Analysis;

public class MetadataUsageEncodingTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2022Game();
    private sealed class BytesBinary(byte[] bytes, bool word) : Il2CppBinary(new MemoryStream(bytes))
    {
        public void Setup(Il2CppBinary source)
        {
            is32Bit = word;
            typeof(Il2CppBinary).GetField("_types", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(this, source.AllTypes);
        }
        public override long RawLength => bytes.Length;
        public override byte GetByteAtRawAddress(ulong address) => bytes[(int)address];
        public override long MapVirtualAddressToRaw(ulong address, bool throwOnError = true) => address <= (ulong)bytes.Length ? (long)address : -1;
        public override ulong MapRawAddressToVirtual(uint offset, bool throwOnError = true) => offset;
        public override ulong GetRva(ulong pointer) => pointer;
        public override ReadOnlySpan<byte> GetRawBinaryContent() => bytes;
        public override ulong GetVirtualAddressOfExportedFunctionByName(string name) => 0;
        public override ReadOnlySpan<byte> GetEntirePrimaryExecutableSection() => [];
        public override ulong GetVirtualAddressOfPrimaryExecutableSection() => 0;
    }
    private void WithBytes(byte[] bytes, bool word, Action test)
    {
        var context = _app.LibCpp2IlContext; var original = context.Binary;
        var binary = new BytesBinary(bytes, word); binary.Setup(original);
        var property = typeof(LibCpp2IlContext).GetProperty(nameof(LibCpp2IlContext.Binary))!;
        property.SetValue(context, binary);
        try { test(); } finally { property.SetValue(context, original); }
    }
    private static ulong Token(int kind) => ((ulong)kind << 29) | 1;

    [TestCase(false, false)] [TestCase(false, true)] [TestCase(true, false)] [TestCase(true, true)]
    public void SlotAddressRemainsAnAddressAcrossResolutionRounds(bool got, bool dereference)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Address" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Read", _app.SystemTypes.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static);
        var address = new LocalVariable("address", new Register(null, "X1"));
        var result = new LocalVariable("result", new Register(null, "X0"));
        var take = new Instruction(0, OpCode.Move, address, got ? new MemoryOperand(addend: 8) : new Immediate(16));
        var load = new Instruction(1, OpCode.Move, result, new MemoryOperand(address));
        method.ControlFlowGraph = new(dereference ? [take, load, new(2, OpCode.Return, result)] : [take, new(1, OpCode.Return, address)]);
        method.Locals = [address, result]; method.ParameterLocals = []; method.AnalysisWarnings = [];
        var bytes = new byte[32]; BitConverter.GetBytes(16UL).CopyTo(bytes, 8); BitConverter.GetBytes(Token(5)).CopyTo(bytes, 16);
        WithBytes(bytes, false, () =>
        {
            for (var round = 0; round < 4; round++)
            {
                MetadataResolver.ResolveAll(method);
                Assert.That(take.Operands[1], Is.EqualTo(new Immediate(16)), "ADR/GOT takes the address, including on subsequent rounds");
                if (dereference) Assert.That(load.Operands[1], Is.TypeOf<StringLiteral>(), "Only the LDR reads the literal value");
            }
        });
    }

    [Test, Combinatorial]
    public void UpperNativeWordBitsCannotBeSilentlyDiscarded(
        [Values(1, 2, 3, 4, 5, 6)] int kind, [Values(1U, 0x80000000U, uint.MaxValue)] uint high)
    {
        Assert.That(MetadataUsage.DecodeMetadataUsage(Token(kind), 0, _app.LibCpp2IlContext)?.IsValid, Is.True);
        Assert.That(MetadataUsage.DecodeMetadataUsage(((ulong)high << 32) | Token(kind), 0, _app.LibCpp2IlContext), Is.Null);
    }

    [Test, Combinatorial]
    public void SlotTagIsRequiredWhileUntaggedTableIndicesStillDecode(
        [Values(1, 2, 3, 4, 5, 6)] int kind, [Values(false, true)] bool word)
    {
        var bytes = new byte[32]; BitConverter.GetBytes(Token(kind)).CopyTo(bytes, 8);
        BitConverter.GetBytes(Token(kind) & ~1UL).CopyTo(bytes, 16);
        WithBytes(bytes, word, () =>
        {
            var context = _app.LibCpp2IlContext;
            var tagged = context.CheckForPost27GlobalAt(8);
            Assert.That(tagged?.IsValid, Is.True); Assert.That(tagged!.RawValue, Is.Zero);
            Assert.That((int)tagged.Type, Is.EqualTo(kind));
            Assert.That(context.CheckForPost27GlobalAt(16), Is.Null);
            // Vtable entries use the common decoder and do not carry a mutable slot's initialization state.
            Assert.That(MetadataUsage.DecodeMetadataUsage(Token(kind) & ~1UL, 0, context)?.IsValid, Is.True);
        });
    }

    [Test, Combinatorial]
    public void GlobalLookupRejectsWideNonTokens([Values(1, 2, 3, 4, 5, 6)] int kind)
    {
        var bytes = new byte[32]; BitConverter.GetBytes(0x1234567800000000UL | Token(kind)).CopyTo(bytes, 8);
        WithBytes(bytes, false, () => Assert.That(_app.LibCpp2IlContext.CheckForPost27GlobalAt(8), Is.Null));
    }

    [Test, Combinatorial]
    public void EntirePointerSlotMustBeBackedByFileBytes(
        [Values(false, true)] bool word, [Values(0, 1, 2, 3, 100)] int remaining)
    {
        var bytes = new byte[32];
        WithBytes(bytes, word, () =>
            Assert.That(_app.LibCpp2IlContext.CheckForPost27GlobalAt(remaining == 100 ? ulong.MaxValue : (ulong)(bytes.Length - remaining)), Is.Null));
    }

    [Test, Combinatorial]
    public void DecodedNativeNumericValuesSurviveCoincidentalMetadataBits(
        [Values(1, 2, 3, 4, 5, 6)] int kind, [Values(32, 64)] int width, [Values(0x51, 0xA8)] int number)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "TokenBits" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", _app.SystemTypes.SystemInt64Type, MethodAttributes.Public | MethodAttributes.Static);
        var opcode = (width == 32 ? 0x52800000U : 0xD2800000U) | ((uint)number << 5);
        var native = Disassembler.Disassemble(BitConverter.GetBytes(opcode), 0).ToList();
        Assert.That(native.Single().Op1Imm, Is.EqualTo(number));
        List<Instruction> body = [];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        var move = body.Single(); var local = new LocalVariable("number", new Register(null, "X0"));
        move.SetOperand(0, local); body.Add(new(1, OpCode.Return, local));
        method.ControlFlowGraph = new(body); method.Locals = [local]; method.ParameterLocals = []; method.AnalysisWarnings = [];
        var bytes = new byte[512]; BitConverter.GetBytes(0x9876543200000000UL | Token(kind)).CopyTo(bytes, number);
        WithBytes(bytes, false, () => MetadataResolver.ResolveAll(method));
        Assert.That(move.Operands[1], Is.TypeOf<Immediate>(), "file bytes at the numeric value are not a metadata token");
        LocalVariables.PropagateTypes(method); ConstantFolder.Run(method); DeadCodeEliminator.Run(method);
        Simplifier.Simplify(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        for (var i = 0; i < 1000; i++) Assert.That(run.Invoke(null, null), Is.EqualTo((long)number));
    }
}
