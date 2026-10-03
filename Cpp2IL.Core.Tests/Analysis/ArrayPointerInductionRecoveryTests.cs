using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ArrayPointerInductionRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp]
    public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase(false, false, false)]
    [TestCase(true, false, false)]
    [TestCase(false, true, false)]
    [TestCase(false, false, true)]
    public void RecoversBytePointerLoopOnlyWithExactHeaderAndNoEscape(bool reversed, bool escape, bool wrongHeader)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "PointerLoop", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", _app.SystemTypes.SystemByteType, MethodAttributes.Static);
        LocalVariable Local(string name) => new(name, new Register(null, name));
        var array = Local("array"); array.Type = new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemByteType);
        var index = Local("index"); index.Type = _app.SystemTypes.SystemInt32Type;
        var beforeHeader = Local("beforeHeader"); var initial = Local("initial");
        var pointer = Local("pointer"); var next = Local("next"); var value = Local("value");
        var phi = new Instruction(-1, OpCode.Phi, pointer, reversed ? next : initial, reversed ? initial : next);
        var load = new Instruction(-1, OpCode.Move, value, new MemoryOperand(pointer)) { MemoryAccessSize = 1 };
        var increment = new Instruction(-1, OpCode.Add, next, pointer, new Immediate(1));
        var cfg = new ISILControlFlowGraph([]);
        var preheader = new Block { ID = 2, Instructions = [
            new(-1, OpCode.Add, beforeHeader, array, index),
            new(-1, OpCode.Add, initial, beforeHeader, new Immediate(4 * _app.Binary.PointerSizeBytes + (wrongHeader ? 1 : 0)))] };
        var header = new Block { ID = 3, Instructions = [phi, load] };
        var body = new Block { ID = 4, Instructions = [increment] };
        cfg.EntryBlock.Successors.Add(preheader); preheader.Predecessors.Add(cfg.EntryBlock);
        preheader.Successors.Add(header); header.Successors.Add(body); body.Predecessors.Add(header); body.Successors.Add(header);
        foreach (var pred in reversed ? new[] { body, preheader } : new[] { preheader, body }) header.Predecessors.Add(pred);
        preheader.Instructions.Add(new(-1, OpCode.Jump, header));
        header.Instructions.Add(new(-1, OpCode.Jump, body));
        body.Instructions.Add(escape ? new(-1, OpCode.Return, pointer) : new(-1, OpCode.Jump, header));
        cfg.Blocks.AddRange([preheader, header, body]); method.ControlFlowGraph = cfg;
        var before = string.Join("\n", cfg.Instructions);
        var changed = ArrayPointerInductionRecovery.Run(method);
        Assert.That(changed, Is.EqualTo(!escape && !wrongHeader));
        if (!changed) { Assert.That(string.Join("\n", cfg.Instructions), Is.EqualTo(before)); return; }
        var access = (ArrayAccess)load.Operands[1];
        Assert.That(access.Array, Is.SameAs(array)); Assert.That(access.Index, Is.SameAs(pointer));
        Assert.That(phi.Operands[reversed ? 2 : 1], Is.SameAs(index));
        Assert.That(phi.Operands[reversed ? 1 : 2], Is.SameAs(next));
        Assert.That(pointer.Type, Is.SameAs(_app.SystemTypes.SystemInt32Type));
        Assert.That(ArrayPointerInductionRecovery.Run(method), Is.False);
    }

    [TestCase("valid", true)]
    [TestCase("word_extension", true)]
    [TestCase("wrong_stride", false)]
    [TestCase("wrong_guard", false)]
    [TestCase("wrong_field", false)]
    [TestCase("pointer_escape", false)]
    public void RecoversCheckedStructArrayFieldLoopOnlyWithMatchingIndexPhi(string variant, bool expected)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "FourBytes",
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        foreach (var name in new[] { "x1", "y1", "x2", "y2" })
            owner.InjectFieldContext(name, _app.SystemTypes.SystemByteType, FieldAttributes.Public);
        var element = new GenericInstanceTypeAnalysisContext(owner, []);
        var arrayType = new SzArrayTypeAnalysisContext(element);
        var method = owner.InjectMethodContext("Read", _app.SystemTypes.SystemByteType, MethodAttributes.Static, arrayType);
        LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
        var array = L("array", arrayType); var start = L("start", variant == "word_extension"
            ? _app.SystemTypes.SystemUInt32Type : _app.SystemTypes.SystemInt32Type);
        var length = L("length", _app.SystemTypes.SystemInt32Type); var condition = L("condition", _app.SystemTypes.SystemBooleanType);
        var scaled = L("scaled", _app.SystemTypes.SystemInt64Type); var baseAddress = L("baseAddress");
        var narrow = L("narrow", _app.SystemTypes.SystemInt32Type); var wide = L("wide", _app.SystemTypes.SystemInt64Type);
        var pointerStart = L("pointerStart"); var pointer = L("pointer"); var pointerNext = L("pointerNext");
        var index = L("index", _app.SystemTypes.SystemInt32Type); var indexNext = L("indexNext", index.Type);
        var value = L("value", _app.SystemTypes.SystemByteType);
        var pointerPhi = new Instruction(-1, OpCode.Phi, pointer, pointerStart, pointerNext);
        var indexPhi = new Instruction(-1, OpCode.Phi, index, start, indexNext);
        var memory = new MemoryOperand(pointer, addend: variant == "wrong_field" ? 2 : -2);
        var load = new Instruction(1, OpCode.Move, value, memory)
        { MemoryAccessSize = 1, NativeMemoryAccess = new NativeMemoryAccess(1, 32, false, false, false) };
        var compare = new Instruction(2, OpCode.CheckLessUnsigned, condition,
            variant == "wrong_guard" ? start : index, length) { IntegerComparisonWidth = 32 };
        var pre = new Block { Instructions = [
            new(-1, OpCode.ShiftLeft, scaled, variant == "word_extension" ? wide : start, new Immediate(2)),
            new(-1, OpCode.Add, baseAddress, array, new Immediate(34)),
            new(-1, OpCode.Add, pointerStart, baseAddress, scaled)] };
        if (variant == "word_extension")
        {
            pre.Instructions.Insert(0, new(-1, OpCode.Convert, narrow, narrow.Type!, start));
            pre.Instructions.Insert(1, new(-1, OpCode.Convert, wide, wide.Type!, narrow, narrow.Type!));
        }
        var header = new Block { Instructions = [indexPhi, pointerPhi] };
        var guard = new Block { Instructions = [new(-1, OpCode.Move, length, new ArrayLength(array)), compare] };
        var success = new Block { Instructions = [load] };
        var failure = new Block { Instructions = [new(-1, OpCode.Return, new Immediate(0))] };
        var body = new Block { Instructions = [
            new(-1, OpCode.Add, indexNext, index, new Immediate(1)),
            new(-1, OpCode.Add, pointerNext, pointer, new Immediate(variant == "wrong_stride" ? 8 : 4))] };
        if (variant == "pointer_escape") success.Instructions.Add(new(-1, OpCode.Return, pointer));
        var cfg = new ISILControlFlowGraph([]);
        cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, pre, header, guard, success, failure, body, cfg.ExitBlock];
        for (var n = 0; n < cfg.Blocks.Count; n++) cfg.Blocks[n].ID = n;
        void Link(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }
        Link(cfg.EntryBlock, pre); Link(pre, header); Link(header, guard); Link(guard, success);
        Link(guard, failure); Link(success, body); Link(body, header);
        pre.Instructions.Add(new(-1, OpCode.Jump, header));
        header.Instructions.Add(new(-1, OpCode.Jump, guard));
        guard.Instructions.Add(new(-1, OpCode.ConditionalJump, success, condition));
        success.Instructions.Add(new(-1, OpCode.Jump, body));
        body.Instructions.Add(new(-1, OpCode.Jump, header));
        method.ControlFlowGraph = cfg;
        Assert.That(ArrayPointerInductionRecovery.Run(method), Is.EqualTo(expected));
        if (!expected) { Assert.That(load.Operands[1], Is.TypeOf<MemoryOperand>()); return; }
        Assert.That(load.Operands[1], Is.TypeOf<FieldReference>());
        var recovered = (FieldReference)load.Operands[1];
        Assert.That(recovered.Field.Name, Is.EqualTo("x1"));
        Assert.That(recovered.Offset, Is.EqualTo(0));
        Assert.That(ArrayPointerInductionRecovery.Run(method), Is.False);
    }
}
