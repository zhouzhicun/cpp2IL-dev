using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public partial class InlinedConstructorRecoveryTests
{
    private static List<Instruction> LiftWord(MethodAnalysisContext method, uint word)
    {
        var bytes = BitConverter.GetBytes(word);
        method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
        List<Instruction> result = [];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, result, [], method);
        return result;
    }

    [TestCase(0x4EA01C08U, 128)] // MOV V8.16B,V0.16B
    [TestCase(0x0EA01C08U, 64)]  // MOV V8.8B,V0.8B
    [TestCase(0x1E204008U, 32)]  // FMOV S8,S0
    [TestCase(0x1E604008U, 64)]  // FMOV D8,D0
    public void NativeFloatCopyWidthIsEvidenceForConstructorArguments(uint word, int width)
    {
        var f = Build();
        var copy = LiftWord(f.Ctor, word).Single(i => i.Destination is Register { Name: "V8" });
        Assert.That(Math.Max(copy.SimdMoveWidth, copy.FloatingMoveWidth), Is.EqualTo(width));
        Assert.That(copy.IntegerMoveWidth, Is.Zero);
    }

    [TestCase(0x52800128U, 32, 9L)] // MOV W8,#9
    [TestCase(0xD2800128U, 64, 9L)] // MOV X8,#9
    public void NativeImmediateCopiesRetainTheirIntegerWidth(uint word, int width, long value)
    {
        var copy = LiftWord(Build().Ctor, word).Single(i => i.Destination is Register { Name: "X8" });
        Assert.That(copy.IntegerMoveWidth, Is.EqualTo(width));
        Assert.That(copy.Operands[1], Is.TypeOf<Immediate>().With.Property(nameof(Immediate.Value)).EqualTo(value));
    }

    private Fixture FloatFixture(bool wide, uint encoding)
    {
        var t = _app.SystemTypes;
        var f = Build(fieldTypes: [wide ? t.SystemDoubleType : t.SystemSingleType, t.SystemInt64Type, t.SystemObjectType]);
        f.NativeParameters[1] = R("V0");
        var old = f.Native.Single(i => i.Destination is Register { Name: "X19" } && i.MemoryAccessSize == 0);
        var at = f.Native.IndexOf(old);
        f.Native.RemoveAt(at);
        f.Native.InsertRange(at, LiftWord(f.Ctor, encoding));
        var store = f.Native.First(i => i.Destination is MemoryOperand);
        store.SetOperand(1, R("V8"));
        store.MemoryAccessSize = wide ? 8 : 4;
        store.NativeMemoryAccess = new(wide ? 8 : 4, wide ? 64 : 32, Signed: false, Floating: true, Ordered: false);
        var callerStore = f.Body.First(i => i.Operands.FirstOrDefault() is FieldReference);
        callerStore.MemoryAccessSize = store.MemoryAccessSize;
        callerStore.NativeMemoryAccess = store.NativeMemoryAccess;
        return f;
    }

    [TestCase(false, 0x4EA01C08U)] [TestCase(true, 0x4EA01C08U)]
    [TestCase(false, 0x1E204008U)] [TestCase(true, 0x1E604008U)]
    public void FloatArgumentsSurviveBaseCallAndConstructExactlyOnce(bool wide, uint encoding)
    {
        var f = FloatFixture(wide, encoding); var summary = Summary(f);
        Assert.That(summary, Is.Not.Null);
        Assert.That(ObjectConstructionRecovery.Run(f.Caller, m => ReferenceEquals(m, f.Ctor) ? summary : null), Is.True);
        var harness = new AggregateExecutionHarness(_app); var ctor = harness.Constructor(f.Ctor);
        for (var i = 0; i < f.Fields.Length; i++)
        {
            ctor.CilMethodBody!.Instructions.Add(CilOpCodes.Ldarg_0);
            ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, ctor.Parameters[i]);
            ctor.CilMethodBody.Instructions.Add(CilOpCodes.Stfld, ctor.DeclaringType!.Fields.Single(x => x.Name == f.Fields[i].Name));
        }
        ctor.CilMethodBody!.Instructions.Add(CilOpCodes.Ldarg_0);
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Call, ctor.DeclaringModule!.DefaultImporter.ImportMethod(typeof(InlineConstructorObserver).GetMethod("Record")!));
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Caller).GetMethod("Run")!;
        long[] bits = wide ? [0, long.MinValue, 0x7FF0000000000000, 0x7FF8123456789ABC, 0x3FF4000000000000]
            : [0, int.MinValue, 0x7F800000, 0x7FC12345, 0x3FA00000];
        foreach (var b in bits)
        {
            object value = wide ? (object)BitConverter.Int64BitsToDouble(b) : BitConverter.Int32BitsToSingle((int)b);
            InlineConstructorObserver.Calls = 0; InlineConstructorObserver.Failure = null;
            var marker = new object(); var result = run.Invoke(null, [value, 123L, marker])!;
            var actual = result.GetType().GetField("Field0")!.GetValue(result)!;
            Assert.That(wide ? BitConverter.DoubleToInt64Bits((double)actual) : BitConverter.SingleToInt32Bits((float)actual), Is.EqualTo(b));
            Assert.That(result.GetType().GetField("Field2")!.GetValue(result), Is.SameAs(marker));
            Assert.That(InlineConstructorObserver.Calls, Is.EqualTo(1));
        }
    }

    [Test]
    public void ScalarCopyCannotPreserveAnEntireDoubleParameter()
        => Assert.That(Summary(FloatFixture(true, 0x1E204008U)), Is.Null);

    [TestCase(false)] [TestCase(true)]
    public void InlinedGpStoreBindsExactFloatBitsIncludingNegativeZero(bool wide)
    {
        var f = FloatFixture(wide, 0x4EA01C08U); var summary = Summary(f)!;
        var store = f.Body.First(i => i.Operands.FirstOrDefault() is FieldReference);
        store.NativeMemoryAccess = store.NativeMemoryAccess! with { Floating = false };
        store.SetOperand(1, new Immediate(wide ? long.MinValue : int.MinValue));
        var match = InlinedConstructorRecovery.Find(f.Caller, f.Owner, f.Call, _ => summary);
        Assert.That(match, Is.Not.Null);
        Assert.That(wide ? BitConverter.DoubleToInt64Bits(((DoubleLiteral)match!.Arguments[0]).Value)
            : BitConverter.SingleToInt32Bits(((FloatLiteral)match!.Arguments[0]).Value), Is.EqualTo(wide ? long.MinValue : int.MinValue));
        store.NativeMemoryAccess = store.NativeMemoryAccess with { Ordered = true };
        Assert.That(InlinedConstructorRecovery.Find(f.Caller, f.Owner, f.Call, _ => summary), Is.Null);
    }

    [TestCase(false)] [TestCase(true)]
    public void ObjectRelativeWritebackMustStillMatchEveryMetadataField(bool wrongOffset)
    {
        var f = Build(); var stores = f.Native.Where(i => i.Destination is MemoryOperand).ToArray();
        f.Native.Insert(f.Native.IndexOf(stores[0]), new(-1, OpCode.Add, R("X22"), R("X22"), new Immediate(wrongOffset ? 17 : 16)) { IntegerArithmeticWidth = 64 });
        foreach (var store in stores)
        {
            var address = (MemoryOperand)store.Operands[0]; address.Addend -= 16; store.SetOperand(0, address);
        }
        var summary = Summary(f);
        if (wrongOffset) { Assert.That(summary, Is.Null); return; }
        Assert.That(summary, Is.Not.Null);
        Assert.That(summary!.Stores.Select(s => s.Offset), Is.EqualTo(new[] { 16, 24, 32 }));
        Assert.That(ObjectConstructionRecovery.Run(f.Caller, _ => summary), Is.True);
    }

    [Test]
    public void StringLiteralArgumentsAreBoundOnlyToStringParameters()
    {
        var t = _app.SystemTypes;
        var f = Build(fieldTypes: [t.SystemInt32Type, t.SystemInt64Type, t.SystemStringType]);
        var store = f.Body.Last(i => i.Operands.FirstOrDefault() is FieldReference);
        var value = new StringLiteral("generic constructor evidence"); store.SetOperand(1, value);
        var summary = Summary(f)!;
        Assert.That(InlinedConstructorRecovery.Find(f.Caller, f.Owner, f.Call, _ => summary)!.Arguments[2], Is.EqualTo(value));
        var other = Build(); other.Body.Last(i => i.Operands.FirstOrDefault() is FieldReference).SetOperand(1, value);
        Assert.That(InlinedConstructorRecovery.Find(other.Caller, other.Owner, other.Call, _ => Summary(other)), Is.Null);
    }

    [Test]
    public void ErasedRuntimeBookkeepingStillClobbersVolatileRegisters()
    {
        var f = Build(); var store = f.Native.First(i => i.Destination is MemoryOperand); var at = f.Native.IndexOf(store);
        f.Native.Insert(at, Copy(R("X8"), R("X19"), 32));
        f.Native.Insert(at + 1, new(-1, OpCode.Nop) { ResolvedCallName = "il2cpp_codegen_gc_bookkeeping" });
        store.SetOperand(1, R("X8"));
        Assert.That(Summary(f), Is.Null);
    }
}
