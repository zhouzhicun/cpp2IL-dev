using System.Collections.Generic;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class RankThreeArrayAddressTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Load() => app = TestGameLoader.LoadSimple2019Game();

    [TestCase(false,false,true),TestCase(true,false,true),TestCase(false,true,false),TestCase(true,true,false)]
    public void ExplicitSourceSignednessPreservesTheIndex(bool unsigned,bool mismatch,bool expected)
    {
        var t=app.SystemTypes;
        var sourceType=unsigned?t.SystemUInt32Type:t.SystemInt32Type;
        var word=new LocalVariable("word",new Register(null,"W"),sourceType);
        var wideType=unsigned?t.SystemUInt64Type:t.SystemInt64Type;
        var wide=new LocalVariable("wide",new Register(null,"X"),wideType);
        var definition=new Instruction(0,OpCode.Convert,wide,wideType,word,mismatch?t.SystemSingleType:sourceType);
        var result=RectangularArrayAddress.Index32(wide,new(){{wide,definition}});
        if(expected)Assert.That(result,Is.SameAs(word));else Assert.That(result,Is.Null);
    }

    [TestCase(false, false, false, 32L, true)]
    [TestCase(true, false, false, 32L, true)]
    [TestCase(false, true, false, 32L, false)]
    [TestCase(false, false, true, 32L, false)]
    [TestCase(false, false, false, 40L, true)]
    [TestCase(false, false, false, 48L, true)]
    [TestCase(false, false, false, 33L, false)]
    [TestCase(false, false, false, 24L, false)]
    [TestCase(false, false, false, 17179869216L, false)]
    [TestCase(true, false, false, 40L, false)]
    public void RankThreeIndicesRequireBothSameArrayLengthsAndWideArithmetic(bool dynamicLast, bool otherArray, bool narrowArithmetic, long displacement, bool expected)
    {
        var array = new LocalVariable("array", new Register(null, "array"), new ArrayTypeAnalysisContext(app.SystemTypes.SystemObjectType, 3));
        var other = new LocalVariable("other", new Register(null, "other"), array.Type);
        LocalVariable Word(string name) => new(name, new Register(null, name), app.SystemTypes.SystemInt32Type);
        LocalVariable Wide(string name) => new(name, new Register(null, name), app.SystemTypes.SystemInt64Type);
        var i = Word("i"); var j = Word("j"); var k = Word("k"); var length1 = Word("length1"); var length2 = Word("length2");
        var p1 = Wide("p1"); var firstTwo = Wide("firstTwo"); var p2 = Wide("p2"); var flat = Wide("flat"); var scaled = Wide("scaled");
        var address = new LocalVariable("address", new Register(null,"address"));
        var defs = new Dictionary<LocalVariable, Instruction?> {
            [p1] = new(0, OpCode.Multiply, p1, i, length1) { IntegerArithmeticWidth = 64 },
            [firstTwo] = new(1, OpCode.Add, firstTwo, j, p1) { IntegerArithmeticWidth = narrowArithmetic ? 32 : 64 },
            [p2] = new(2, OpCode.Multiply, p2, length2, firstTwo) { IntegerArithmeticWidth = 64 },
            [flat] = new(3, OpCode.Add, flat, p2, k) { IntegerArithmeticWidth = 64 },
            [scaled] = new(4, OpCode.ShiftLeft, scaled, dynamicLast ? flat : p2, new Immediate(3)) { IntegerShiftWidth = 64 },
            [address] = new(5, OpCode.Add, address, array, scaled)
        };
        var lengths = new Dictionary<LocalVariable, (LocalVariable Array, int Dimension)> {
            [length1] = (array, 1), [length2] = (otherArray ? other : array, 2)
        };
        var result = RankThreeArrayAddress.ElementOf(new MemoryOperand(address, addend: displacement), defs, lengths, 8, 32);
        Assert.That(result.HasValue, Is.EqualTo(expected));
        if (!expected) return;
        Assert.That(result!.Value.Array, Is.SameAs(array));
        Assert.That(result.Value.Indices[0], Is.SameAs(i));
        Assert.That(result.Value.Indices[1], Is.SameAs(j));
        if (dynamicLast) Assert.That(result.Value.Indices[2], Is.SameAs(k));
        else Assert.That(((Immediate)result.Value.Indices[2]).Value, Is.EqualTo((displacement - 32) / 8));
    }
}
