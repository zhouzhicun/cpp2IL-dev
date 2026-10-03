using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

[TestFixture(false)] [TestFixture(true)]
public class NullablePackedFieldRecoveryTests(bool modern)
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = modern ? TestGameLoader.LoadSimple2022Game() : TestGameLoader.LoadSimple2019Game();

    private (MethodAnalysisContext Method, LocalVariable Input, Instruction Select) Build(string name, bool high)
    {
        var element = _app.AllTypes.Single(t => t.FullName == "System." + name);
        var nullable = new GenericInstanceTypeAnalysisContext(_app.AllTypes.Single(t => t.FullName == "System.Nullable`1"), [element]);
        var low = GenericInstanceFieldLayout.Layout(nullable, 8).Single(p => p.Offset == 0);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "PackedNullable" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Read", _app.SystemTypes.SystemUInt64Type, MethodAttributes.Static | MethodAttributes.Public, nullable);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "ARG"), nullable) { ParameterIndex = 0 };
        var word = new LocalVariable("word", new Register(null, "WORD"), _app.SystemTypes.SystemUInt64Type);
        var result = new LocalVariable("result", new Register(null, "RESULT"));
        var select = high
            ? new Instruction(1, OpCode.ShiftRightUnsigned, result, word, new Immediate(32)) { IntegerShiftWidth = 64, Address = 0x2004 }
            : new Instruction(1, OpCode.And, result, input,
                new Immediate((1L << (int)(TypeSizes.UnboxedSize(low.Type, 8) * 8)) - 1)) { IntegerArithmeticWidth = 64, Address = 0x2004 };
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, OpCode.Convert, word, _app.SystemTypes.SystemUInt64Type, input) { Address = 0x2000 }, select, new(2, OpCode.Return, result)]);
        method.ParameterLocals = [input]; method.Locals = [input, word, result]; method.AnalysisWarnings = [];
        return (method, input, select);
    }

    [TestCase("Int32", false)] [TestCase("UInt32", false)] [TestCase("Int16", false)] [TestCase("Byte", false)]
    [TestCase("Int32", true)] [TestCase("UInt32", true)] [TestCase("DayOfWeek", false)] [TestCase("DayOfWeek", true)]
    public void ExactFieldSelectionsUseClrReadersWithoutReadingPadding(string name, bool high)
    {
        var f = Build(name, high);
        var layout = GenericInstanceFieldLayout.Layout(f.Input.Type!, 8).ToArray();
        var field = layout.Single(p => p.Offset == (high ? 4 : 0));
        if (high && TypeSizes.UnboxedSize(field.Type, 8) != 4)
        {
            // The older Mono layout puts Boolean at +4 followed by tail padding.
            // A bare LSR #32 must not fabricate those padding bits from HasValue.
            Assert.That(NullableSemanticRecovery.Run(f.Method), Is.False);
            return;
        }
        Assert.That(NullableSemanticRecovery.Run(f.Method), Is.True,
            string.Join(", ", layout.Select(p => p.Field.Name + "@" + p.Offset)));
        Assert.That(NullableSemanticRecovery.Run(f.Method), Is.False);
        Assert.That(f.Select.Address, Is.EqualTo(0x2004));
        DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Read")!;
        var runtimeValueType = Nullable.GetUnderlyingType(run.GetParameters()[0].ParameterType)!;
        var random = new Random(453);
        for (var i = 0; i < 500; i++)
        {
            var bits = i < 4 ? new uint[] { 0, uint.MaxValue, 0x80000000, 1 }[i] : (uint)random.NextInt64(0, 1L << 32);
            object value = name switch { "Int32" => (object)unchecked((int)bits), "UInt32" => bits,
                "DayOfWeek" => Enum.ToObject(runtimeValueType, unchecked((int)bits)),
                "Int16" => unchecked((short)bits), _ => unchecked((byte)bits) };
            object? input = i % 5 == 0 ? null : value;
            var expected = input == null ? 0UL : field.Type.FullName == "System.Boolean" ? 1UL
                : name == "Int16" ? (ushort)bits : name == "Byte" ? (byte)bits : bits;
            Assert.That(run.Invoke(null, [input]), Is.EqualTo(expected));
        }
    }

    [TestCase("wrong_mask")] [TestCase("unknown_width")] [TestCase("partial_load")]
    [TestCase("w_move")] [TestCase("wrong_register_width")] [TestCase("raw_address")]
    [TestCase("reassigned")] [TestCase("address_escape")] [TestCase("signed_shift")]
    [TestCase("padding_selection")] [TestCase("undefined_value")]
    public void IncompleteAndMutableRegisterValuesRemainUnchanged(string kind)
    {
        var f = Build("Int32", kind is "partial_load" or "w_move" or "wrong_register_width" or "signed_shift" or "padding_selection");
        var block = f.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(f.Select));
        if (kind == "wrong_mask") f.Select.SetOperand(2, new Immediate(0x7F));
        if (kind == "unknown_width") f.Select.IntegerArithmeticWidth = 0;
        if (kind == "signed_shift") { f.Select.OpCode = OpCode.ShiftRight; f.Select.IntegerShiftWidth = 64; }
        if (kind == "padding_selection") f.Select.SetOperand(2, new Immediate(8));
        if (kind == "undefined_value") f.Method.ParameterLocals = [];
        if (kind is "partial_load" or "w_move" or "wrong_register_width" or "raw_address")
        {
            var captured = new LocalVariable("captured", new Register(null, "CAPTURED"), f.Input.Type);
            f.Method.Locals.Add(captured);
            var copy = new Instruction(-1, OpCode.Move, captured, kind == "raw_address" ? new MemoryOperand(f.Input) : f.Input)
                { IntegerMoveWidth = kind == "w_move" ? 32 : 64 };
            if (kind == "partial_load") { copy.MemoryAccessSize = 4; copy.NativeMemoryAccess = new(4, 32, false, false, false); }
            if (kind == "wrong_register_width") { copy.MemoryAccessSize = 8; copy.NativeMemoryAccess = new(8, 32, false, false, false); }
            block.Instructions.Insert(0, copy);
            foreach (var instruction in block.Instructions.Skip(1))
                for (var n = 1; n < instruction.Operands.Count; n++)
                    if (ReferenceEquals(instruction.Operands[n], f.Input)) instruction.SetOperand(n, captured);
        }
        if (kind == "reassigned") block.Instructions.Insert(0, new(-1, OpCode.Move, f.Input, new Immediate(0)));
        if (kind == "address_escape") block.Instructions.Insert(0, new(-1, OpCode.Move,
            new LocalVariable("escaped", new Register(null, "ESCAPED")), new AddressOf(f.Input)));
        var before = block.Instructions.Select(i => i.ToString()).ToArray(); var locals = f.Method.Locals.Count;
        Assert.That(NullableSemanticRecovery.Run(f.Method), Is.False);
        Assert.That(block.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
        Assert.That(f.Method.Locals.Count, Is.EqualTo(locals));
    }
}
