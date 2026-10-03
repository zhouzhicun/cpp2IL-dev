using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class EscapedFrameCoalescingTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase(1, "float", false)] [TestCase(2, "float", false)] [TestCase(8, "float", false)]
    [TestCase(4, "float", true)] [TestCase(1, "byte", true)] [TestCase(4, "long", false)]
    [TestCase(8, "long", true)]
    public void UnknownFrameVersionsCannotBorrowIncompatibleScalarWidths(int width, string kind, bool merge)
    {
        var type = kind == "float" ? _app.SystemTypes.SystemSingleType
            : kind == "byte" ? _app.SystemTypes.SystemByteType : _app.SystemTypes.SystemInt64Type;
        var register = new Register(null, "stack_-80");
        var unknown = new LocalVariable("unknown", register.Copy(1));
        var typed = new LocalVariable("typed", register.Copy(2), type);
        var source = new LocalVariable("source", new Register(null, "X8"));
        var write = new Instruction(0, OpCode.Move, unknown, source)
            { MemoryAccessSize = width, NativeMemoryAccess = new(width, width <= 4 ? 32 : 64, false, false, false) };
        var firstUse = new Instruction(1, OpCode.Box, new LocalVariable("first", new Register(null, "OUT1")), type, new AddressOf(unknown));
        var secondUse = new Instruction(3, OpCode.Box, new LocalVariable("second", new Register(null, "OUT2")), type, new AddressOf(typed));
        var cfg = new ISILControlFlowGraph([write, firstUse, new(2, OpCode.Move, typed, new Immediate(0)), secondUse, new(4, OpCode.Return)]);
        CopyCoalescer.Run(cfg);
        var first = ((AddressOf)firstUse.Operands[2]).Target;
        var second = ((AddressOf)secondUse.Operands[2]).Target;
        Assert.That(ReferenceEquals(first, second), Is.EqualTo(merge));
        if (!merge) Assert.That(unknown.Type, Is.Null);
        Assert.That(write.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(write.MemoryAccessSize, Is.EqualTo(width));
    }

    [Test]
    public void CalleeAssignedUntypedVersionStillRejoinsItsTypedFrameValue()
    {
        var type = _app.SystemTypes.SystemSingleType;
        var frame = new Register(null, "stack_-44");
        var typed = new LocalVariable("typed", frame.Copy(1), type);
        var writtenByCall = new LocalVariable("writtenByCall", frame.Copy(2));
        var call = new Instruction(1, OpCode.CallVoid, new Immediate(0x10000), new AddressOf(typed));
        var read = new Instruction(2, OpCode.Move, new LocalVariable("read", new Register(null, "V0"), type), writtenByCall);
        var cfg = new ISILControlFlowGraph([new(0, OpCode.Move, typed, new FloatLiteral(0)), call, read, new(3, OpCode.Return)]);
        CopyCoalescer.Run(cfg);
        Assert.That(read.Operands[1], Is.SameAs(((AddressOf)call.Operands[1]).Target));
    }

    [Test]
    public void UnknownIntermediateVersionDoesNotEraseByteWidthEvidence()
    {
        var frame = new Register(null, "stack_-80");
        var first = new LocalVariable("first", frame.Copy(1));
        var intermediate = new LocalVariable("intermediate", frame.Copy(2));
        var typed = new LocalVariable("typed", frame.Copy(3), _app.SystemTypes.SystemSingleType);
        var use = new Instruction(2, OpCode.CallVoid, new Immediate(0x10000), new AddressOf(intermediate), new AddressOf(typed));
        var cfg = new ISILControlFlowGraph([
            new(0, OpCode.Move, first, new Immediate(7)) { MemoryAccessSize = 1, NativeMemoryAccess = new(1, 32, false, false, false) },
            new(1, OpCode.Move, intermediate, first), use, new(3, OpCode.Return)]);
        CopyCoalescer.Run(cfg);
        Assert.That(((AddressOf)use.Operands[1]).Target, Is.Not.SameAs(((AddressOf)use.Operands[2]).Target));
    }
}
