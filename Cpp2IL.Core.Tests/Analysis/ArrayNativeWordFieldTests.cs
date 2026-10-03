using System;
using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Tests.Analysis;

public partial class ArrayScalarElementTests
{
    [Test, Combinatorial]
    public void NativeWordFieldReadKeepsZeroExtensionForWideConsumers(
        [Values("int", "uint")] string fieldKind, [Values(false, true)] bool nested,
        [Values(0, 4)] int offset, [Values(false, true)] bool unsigned,
        [Values(false, true)] bool early)
    {
        var f = Build(fieldKind, nested, false);
        var result = (LocalVariable)f.Read.Operands[0];
        var wide = unsigned ? _app.SystemTypes.SystemUInt64Type : _app.SystemTypes.SystemInt64Type;
        f.Method.ReturnType = result.Type = wide;
        var memory = (MemoryOperand)f.Read.Operands[1];
        f.Read.SetOperand(1, new MemoryOperand(memory.Base, memory.Index, memory.Addend + offset, memory.Scale));
        f.Method.ControlFlowGraph = new([f.Read, new(1, OpCode.Return, result)]);
        if (early) Assert.That(ArrayFieldStoreRecovery.RecoverScalarElements(f.Method), Is.True);
        else ArrayRecovery.Run(f.Method);
        Assert.That(f.Read.Operands[1], Is.TypeOf<FieldReference>());
        Assert.That(f.Read.IntegerMoveWidth, Is.EqualTo(32));
        Assert.That(result.Type, Is.SameAs(wide));
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        var random = new Random(519);
        for (var i = 0; i < 128; i++)
        {
            var bits = i switch { 0 => 0U, 1 => uint.MaxValue, 2 => 0x80000000U, 3 => 0x7FFFFFFFU, _ => (uint)random.NextInt64() };
            object scalar = fieldKind == "int" ? (object)unchecked((int)bits) : bits;
            var values = new object?[] { offset == 0 ? scalar : fieldKind == "int" ? (object)17 : 17U,
                offset == 4 ? scalar : fieldKind == "int" ? (object)31 : 31U, "unchanged" };
            var at = 0; var array = Array.CreateInstance(element, 2);
            array.SetValue(Make(element, values, ref at), 1);
            var actual = run.Invoke(null, [array, 1, scalar]);
            Assert.That(actual, Is.EqualTo(unsigned ? (object)(ulong)bits : (long)bits));
            Assert.That(Flatten(array.GetValue(1)).ToArray(), Is.EqualTo(values));
        }
        Assert.That(() => run.Invoke(null, [null, 0, fieldKind == "int" ? (object)0 : 0U]),
            Throws.TypeOf<System.Reflection.TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
    }

    [Test]
    public void UntypedWordReadRetainsZeroExtensionWhenLaterConsumerWidens()
    {
        var f = Build("int", true, false);
        var result = (LocalVariable)f.Read.Operands[0];
        result.Type = null;
        f.Method.ControlFlowGraph = new([f.Read, new(1, OpCode.Return, result)]);
        Assert.That(ArrayFieldStoreRecovery.RecoverScalarElements(f.Method), Is.True);
        Assert.That(f.Read.IntegerMoveWidth, Is.EqualTo(32));
        result.Type = f.Method.ReturnType = _app.SystemTypes.SystemInt64Type;
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        var values = new object?[] { -1, 31, "unchanged" };
        var at = 0;
        var array = Array.CreateInstance(element, 1);
        array.SetValue(Make(element, values, ref at), 0);
        Assert.That(run.Invoke(null, [array, 0, 0]), Is.EqualTo((long)uint.MaxValue));
        Assert.That(Flatten(array.GetValue(0)).ToArray(), Is.EqualTo(values));
    }

    [TestCase("signed")] [TestCase("ordered")] [TestCase("float")]
    [TestCase("width")] [TestCase("descriptor")] [TestCase("register")] [TestCase("reference")]
    public void WiderDestinationDoesNotAuthorizeUnprovedWordReads(string reason)
    {
        var f = Build("int", true, false); var result = (LocalVariable)f.Read.Operands[0];
        result.Type = _app.SystemTypes.SystemInt64Type;
        f.Method.ControlFlowGraph = new([f.Read, new(1, OpCode.Return, result)]);
        switch (reason)
        {
            case "signed": f.Read.NativeMemoryAccess = new(4, 32, true, false, false); break;
            case "ordered": f.Read.NativeMemoryAccess = new(4, 32, false, false, true); break;
            case "float": f.Read.NativeMemoryAccess = new(4, 32, false, true, false); break;
            case "width": f.Read.MemoryAccessSize = 8; break;
            case "descriptor": f.Read.NativeMemoryAccess = null; break;
            case "register": f.Read.NativeMemoryAccess = new(4, 64, false, false, false); break;
            case "reference": result.Type = _app.SystemTypes.SystemObjectType; break;
        }
        Assert.That(ArrayFieldStoreRecovery.RecoverScalarElements(f.Method), Is.False);
        Assert.That(f.Read.Operands[1], Is.TypeOf<MemoryOperand>());
    }
}
