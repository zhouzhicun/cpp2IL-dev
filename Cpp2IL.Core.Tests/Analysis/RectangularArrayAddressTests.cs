using System.Collections.Generic;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class RectangularArrayAddressTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase(32, 64, true)] [TestCase(63, 64, true)]
    [TestCase(31, 64, false)] [TestCase(64, 64, false)]
    [TestCase(32, 0, false)] [TestCase(32, 32, false)]
    public void HighWordIndexNeedsAProvedNativeRange(int shift, int width, bool expected)
    {
        foreach (var opcode in new[] { OpCode.ShiftRight, OpCode.ShiftRightUnsigned })
        {
            var input = new LocalVariable("packed", new(null, "X0"), _app.SystemTypes.SystemUInt64Type);
            var index = new LocalVariable("index", new(null, "X1"), _app.SystemTypes.SystemInt64Type);
            var defs = new Dictionary<LocalVariable, Instruction?> {
                [index] = new(0, opcode, index, input, new Immediate(shift)) { IntegerShiftWidth = width }
            };
            Assert.That(RectangularArrayAddress.Index32(index, defs) != null, Is.EqualTo(expected));
            Assert.That(index.Type, Is.SameAs(_app.SystemTypes.SystemInt64Type), "Do not change other consumers of this value.");
            defs[index] = null;
            Assert.That(RectangularArrayAddress.Index32(index, defs), Is.Null, "Multiple definitions are not a range proof.");
        }
    }

    [TestCase(0xFFFFFFFFL, true)] [TestCase(0x7FFFFFFFL, true)]
    [TestCase(0x1FFFFFFFFL, false)] [TestCase(-1L, false)]
    public void MaskedIndexMustNotRetainHighBits(long mask, bool expected)
    {
        var input = new LocalVariable("bits", new(null, "X0"), _app.SystemTypes.SystemUInt64Type);
        var index = new LocalVariable("index", new(null, "X1"), _app.SystemTypes.SystemInt64Type);
        var defs = new Dictionary<LocalVariable, Instruction?> {
            [index] = new(0, OpCode.And, index, input, new Immediate(mask)) { IntegerArithmeticWidth = 64 }
        };
        Assert.That(RectangularArrayAddress.Index32(index, defs) != null, Is.EqualTo(expected));
    }

    [TestCase(14, true)]
    [TestCase(13, false)]
    public void LogicalRightShiftRequiresExactDivisibility(int factor, bool expected)
    {
        var array = new LocalVariable("array", new Register(null, "array"), new ArrayTypeAnalysisContext(_app.SystemTypes.SystemStringType, 2));
        LocalVariable Local(string name) => new(name, new Register(null, name), _app.SystemTypes.SystemInt64Type);
        var length = Local("length"); var product = Local("product"); var half = Local("half");
        var defs = new Dictionary<LocalVariable, Instruction?> {
            [product] = new(0, OpCode.Multiply, product, length, new Immediate(factor)),
            [half] = new(1, OpCode.ShiftRightUnsigned, half, product, new Immediate(1))
        };
        var lengths = new Dictionary<LocalVariable, (LocalVariable Array, int Dimension)> { [length] = (array, 1) };
        var decoded = RectangularConstantRow.Decode(half, array, defs, lengths);
        Assert.That(decoded.HasValue, Is.EqualTo(expected));
        if (expected) Assert.That(decoded!.Value.LengthFactor, Is.EqualTo(7));
    }

    [TestCase(false, false, true)]
    [TestCase(true, false, true)]
    [TestCase(false, true, false)]
    public void ByteArrayUsesUnscaledRowStrideAndColumnInEitherOrder(bool swapped, bool wrongArray, bool expected)
    {
        var array = new LocalVariable("array", new Register(null, "array"), new ArrayTypeAnalysisContext(_app.SystemTypes.SystemBooleanType, 2));
        var other = new LocalVariable("other", new Register(null, "other"), array.Type);
        LocalVariable Word(string name) => new(name, new Register(null, name), _app.SystemTypes.SystemInt32Type);
        var row = Word("row"); var column = Word("column"); var length = Word("length");
        var product = Word("product"); var flat = Word("flat"); var address = new LocalVariable("address", new Register(null,"address"));
        var defs = new Dictionary<LocalVariable, Instruction?> {
            [product] = new(0, OpCode.Multiply, product, row, length),
            [flat] = new(1, OpCode.Add, flat, swapped ? column : product, swapped ? product : column),
            [address] = new(2, OpCode.Add, address, array, flat)
        };
        var lengths = new Dictionary<LocalVariable, (LocalVariable Array, int Dimension)> { [length] = (wrongArray ? other : array, 1) };
        var element = RectangularArrayAddress.ElementOf(new MemoryOperand(address, addend: 32), defs, lengths, 8, 32);
        Assert.That(element.HasValue, Is.EqualTo(expected));
        if (!expected) return;
        Assert.That(element!.Value.First, Is.SameAs(row));
        Assert.That(element.Value.Second, Is.SameAs(column));
    }

    [TestCase(4, 8, 64, true)]
    [TestCase(5, 24, 64, true)]
    [TestCase(6, 32, 64, true)]
    [TestCase(4, 16, 64, false)]
    [TestCase(4, 8, 32, false)]
    public void BitInsertionRequiresProvablyDisjointBits(int shift, int columnBits, int width, bool expected)
    {
        LocalVariable Local(string name) => new(name, new Register(null, name), _app.SystemTypes.SystemInt64Type);
        var array = new LocalVariable("array", new Register(null, "array"), new ArrayTypeAnalysisContext(_app.SystemTypes.SystemStringType, 2));
        var length = Local("length"); var masked = Local("masked"); var scaled = Local("scaled"); var offset = Local("offset");
        var shiftInstruction = new Instruction(1, OpCode.ShiftLeft, scaled, masked, new Immediate(shift)) { IntegerShiftWidth = width };
        var defs = new Dictionary<LocalVariable, Instruction?> {
            [masked] = new(0, OpCode.And, masked, length, new Immediate(-1)),
            [scaled] = shiftInstruction,
            [offset] = new(2, OpCode.Or, offset, new Immediate(columnBits), scaled)
        };
        var lengths = new Dictionary<LocalVariable, (LocalVariable Array, int Dimension)> { [length] = (array, 1) };
        var result = RectangularConstantRow.Decode(offset, array, defs, lengths);
        Assert.That(result.HasValue, Is.EqualTo(expected));
        if (!expected) return;
        Assert.That(result!.Value.LengthFactor, Is.EqualTo(1L << shift));
        Assert.That(result.Value.Constant, Is.EqualTo(columnBits));
        foreach (var n in new long[] { 0, 1, 5, 10000, int.MaxValue })
            Assert.That(result.Value.LengthFactor * n + result.Value.Constant, Is.EqualTo((n << shift) | columnBits));
    }

    [TestCase(0, 0)]
    [TestCase(0, 4)]
    [TestCase(1, 0)]
    [TestCase(1, 3)]
    [TestCase(7, 2)]
    public void DecodesConstantRowsIncludingUnmultipliedLength(int row, int column)
    {
        LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
        var array = Local("array", new ArrayTypeAnalysisContext(_app.SystemTypes.SystemStringType, 2));
        var length = Local("length", _app.SystemTypes.SystemInt32Type);
        var scaled = Local("scaled"); var address = Local("address"); var product = Local("product");
        var defs = new Dictionary<LocalVariable, Instruction?>();
        var lengths = new Dictionary<LocalVariable, (LocalVariable Array, int Dimension)> { [length] = (array, 1) };
        MemoryOperand memory;
        if (row == 0) memory = new(array, addend: 32 + column * 8);
        else
        {
            defs[product] = new(0, OpCode.Multiply, product, length, new Immediate(row));
            defs[scaled] = new(1, OpCode.ShiftLeft, scaled, row == 1 ? length : product, new Immediate(3));
            defs[address] = new(2, OpCode.Add, address, array, scaled);
            memory = new(address, addend: 32 + column * 8);
        }
        var result = RectangularArrayAddress.ElementOf(memory, defs, lengths, 8, 32);
        Assert.That(result.HasValue, Is.True);
        Assert.That(result!.Value.Array, Is.SameAs(array));
        Assert.That(((Immediate)result.Value.First).Value, Is.EqualTo(row));
        Assert.That(((Immediate)result.Value.Second).Value, Is.EqualTo(column));
    }

    [TestCase(false, false, true)]
    [TestCase(true, false, false)]
    [TestCase(false, true, false)]
    public void DynamicIndicesRequireSameArrayLengthAndProvenWordExtension(bool wrongArray, bool unprovenWide, bool expected)
    {
        LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
        var array = Local("array", new ArrayTypeAnalysisContext(_app.SystemTypes.SystemStringType, 2));
        var other = Local("other", array.Type);
        var row = Local("row", _app.SystemTypes.SystemInt32Type); var col = Local("col", row.Type);
        var wideRow = Local("wideRow", _app.SystemTypes.SystemInt64Type); var wideCol = Local("wideCol", wideRow.Type);
        var length = Local("length", row.Type); var product = Local("product"); var flat = Local("flat");
        var shifted = Local("shifted"); var address = Local("address");
        var defs = new Dictionary<LocalVariable, Instruction?> {
            [wideRow] = unprovenWide ? null : new(0, OpCode.Convert, wideRow, _app.SystemTypes.SystemInt64Type, row),
            [wideCol] = new(1, OpCode.Convert, wideCol, _app.SystemTypes.SystemInt64Type, col),
            [product] = new(2, OpCode.Multiply, product, length, wideRow),
            [flat] = new(3, OpCode.Add, flat, wideCol, product),
            [shifted] = new(4, OpCode.ShiftLeft, shifted, flat, new Immediate(3)),
            [address] = new(5, OpCode.Add, address, array, shifted)
        };
        var lengths = new Dictionary<LocalVariable, (LocalVariable Array, int Dimension)> { [length] = (wrongArray ? other : array, 1) };
        var result = RectangularArrayAddress.ElementOf(new MemoryOperand(address, addend: 32), defs, lengths, 8, 32);
        Assert.That(result.HasValue, Is.EqualTo(expected));
        if (!expected) return;
        Assert.That(result!.Value.First, Is.SameAs(row)); Assert.That(result.Value.Second, Is.SameAs(col));
    }

    [Test]
    public void DynamicIndicesAcceptProvenZeroExtendedWords()
    {
        LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
        var t = _app.SystemTypes;
        var array = Local("array", new ArrayTypeAnalysisContext(t.SystemStringType, 2));
        var row = Local("row", t.SystemUInt32Type); var col = Local("col", t.SystemUInt32Type);
        var wideRow = Local("wideRow", t.SystemUInt64Type); var wideCol = Local("wideCol", t.SystemUInt64Type);
        var length = Local("length", t.SystemInt32Type); var product = Local("product"); var flat = Local("flat");
        var shifted = Local("shifted"); var address = Local("address");
        var defs = new Dictionary<LocalVariable, Instruction?> {
            [wideRow] = new(0, OpCode.Convert, wideRow, t.SystemUInt64Type, row),
            [wideCol] = new(1, OpCode.Convert, wideCol, t.SystemUInt64Type, col),
            [product] = new(2, OpCode.Multiply, product, length, wideRow),
            [flat] = new(3, OpCode.Add, flat, wideCol, product),
            [shifted] = new(4, OpCode.ShiftLeft, shifted, flat, new Immediate(3)),
            [address] = new(5, OpCode.Add, address, array, shifted)
        };
        var lengths = new Dictionary<LocalVariable, (LocalVariable Array, int Dimension)> { [length] = (array, 1) };
        var result = RectangularArrayAddress.ElementOf(new MemoryOperand(address, addend: 32), defs, lengths, 8, 32);
        Assert.That(result.HasValue, Is.True);
        Assert.That(result!.Value.First, Is.SameAs(row)); Assert.That(result.Value.Second, Is.SameAs(col));
    }
}
