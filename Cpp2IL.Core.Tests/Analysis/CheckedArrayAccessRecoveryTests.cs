using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class CheckedArrayAccessRecoveryTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Load() => app = TestGameLoader.LoadSimple2019Game();
    private sealed record Flow(MethodAnalysisContext Method, Instruction Access, Instruction Index, Instruction Compare, Block Guard, Block Body, LocalVariable Array, LocalVariable Raw);

    private Flow Build(bool wide, bool store = false, string fault = "")
    {
        var t = app.SystemTypes; var element = wide ? t.SystemInt64Type : t.SystemInt32Type; var size = wide ? 8 : 4;
        var arrayType = new SzArrayTypeAnalysisContext(element);
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "CheckedAddress" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", element, MethodAttributes.Public | MethodAttributes.Static, arrayType, t.SystemUInt64Type, arrayType);
        var array = new LocalVariable(method.Parameters[0].ParameterName, new(null, "X0"), arrayType) { ParameterIndex = 0 };
        var raw = new LocalVariable(method.Parameters[1].ParameterName, new(null, "X1"), t.SystemUInt64Type) { ParameterIndex = 1 };
        var other = new LocalVariable(method.Parameters[2].ParameterName, new(null, "X2"), arrayType) { ParameterIndex = 2 };
        method.ParameterLocals = [array, raw, other]; method.Locals = [array, raw, other]; method.AnalysisWarnings = [];
        LocalVariable L(string name, TypeAnalysisContext type) { var local = new LocalVariable(name, new(null, name), type); method.Locals.Add(local); return local; }
        var length = L("length", t.SystemInt32Type); var index = L("index", t.SystemUInt64Type);
        var condition = L("condition", t.SystemBooleanType); var result = L("result", element);
        var guard = new Block(); var body = new Block(); var fail = new Block();
        var compute = new Instruction(-1, OpCode.Subtract, index, raw, new Immediate(32 / size)) { IntegerArithmeticWidth = fault == "narrow" ? 32 : 64 };
        var compare = new Instruction(-1, OpCode.CheckGreaterOrEqualUnsigned, condition, index, length) { IntegerComparisonWidth = fault == "word_guard" ? 32 : 64 };
        guard.Instructions = [compute, new(-1, OpCode.Move, length, new ArrayLength(fault == "wrong_array" ? other : array)), compare,
            new(-1, OpCode.ConditionalJump, fail, condition)];
        var memory = new MemoryOperand(array, raw, fault == "cross_element" ? 1 : 0, fault == "wrong_scale" ? size * 2 : size);
        var access = store ? new Instruction(-1, OpCode.Move, memory, new Immediate(123)) : new Instruction(-1, OpCode.Move, result, memory);
        access.MemoryAccessSize = size; access.NativeMemoryAccess = new(size, size * 8, false, false, fault == "ordered"); access.Address = 0x1008;
        body.Instructions = [access, new(-1, OpCode.Return, store ? new Immediate(123) : result)];
        if (fault == "escaped") guard.Instructions.Insert(0, new(-1, OpCode.Move, L("escaped", new ByRefTypeAnalysisContext(raw.Type!)), new AddressOf(raw)));
        if (fault == "overwritten") body.Instructions.Insert(0, new(-1, OpCode.Move, raw, new Immediate(8)));
        if (fault == "signed") compare.OpCode = OpCode.CheckGreaterOrEqual;
        fail.Instructions = [new(-1, OpCode.Return, new Immediate(-1))];
        var cfg = method.ControlFlowGraph = new ISILControlFlowGraph([]);
        cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, guard, body, fail, cfg.ExitBlock];
        void Link(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        Link(cfg.EntryBlock, guard); Link(guard, body); Link(guard, fail); Link(body, cfg.ExitBlock); Link(fail, cfg.ExitBlock);
        if (fault == "bypass") Link(cfg.EntryBlock, body);
        for (var i = 0; i < cfg.Blocks.Count; i++) { cfg.Blocks[i].ID = i; cfg.Blocks[i].CalculateBlockType(); }
        return new(method, access, compute, compare, guard, body, array, raw);
    }

    [TestCase(false, false)] [TestCase(true, false)] [TestCase(false, true)] [TestCase(true, true)]
    public void FoldedHeaderUsesTheExistingCheckedIndexAndExecutesBoundsCorrectly(bool wide, bool store)
    {
        var f = Build(wide, store); var instructions = f.Method.ControlFlowGraph!.Instructions.ToArray();
        var guard = f.Compare.Operands.ToArray();
        Assert.That(CheckedArrayAccessRecovery.Run(f.Method), Is.True);
        Assert.That(CheckedArrayAccessRecovery.Run(f.Method), Is.False);
        Assert.That(f.Access.Address, Is.EqualTo(0x1008));
        Assert.That(instructions.All(f.Method.ControlFlowGraph.Instructions.Contains), Is.True);
        Assert.That(f.Compare.Operands, Is.EqualTo(guard));
        var canonical = (MemoryOperand)f.Access.Operands[store ? 0 : 1];
        Assert.That(canonical.Index, Is.SameAs(f.Index.Destination));
        Assert.That(canonical.Addend, Is.EqualTo(32));
        ArrayRecovery.Run(f.Method);
        Assert.That(f.Access.Operands[store ? 0 : 1], Is.TypeOf<ArrayAccess>());
        DeadCodeEliminator.Run(f.Method); SsaForm.Remove(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(app).Emit(f.Method).GetMethod("Run")!;
        var bias = wide ? 4UL : 8UL;
        foreach (var length in new[] { 0, 1, 4, 33 })
        foreach (var position in new[] { -1L, 0, 1, length - 1, length, 0x100000000L, long.MaxValue })
        {
            var values = wide ? (Array)Enumerable.Range(0, length).Select(i => (long)(i * 17 - 21)).ToArray()
                : Enumerable.Range(0, length).Select(i => i * 17 - 21).ToArray();
            var original = (Array)values.Clone(); var inRange = position >= 0 && position < length;
            var expected = inRange ? store ? 123L : Convert.ToInt64(values.GetValue((int)position)) : -1L;
            var actual = run.Invoke(null, [values, unchecked((ulong)position + bias), null]);
            Assert.That(Convert.ToInt64(actual), Is.EqualTo(expected));
            for (var i = 0; i < length; i++) Assert.That(Convert.ToInt64(values.GetValue(i)), Is.EqualTo(store && i == position ? 123L : Convert.ToInt64(original.GetValue(i))));
        }
        Assert.That(Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [null, bias, null]))!.InnerException, Is.TypeOf<NullReferenceException>());
    }

    [TestCase("narrow")] [TestCase("wrong_array")] [TestCase("word_guard")] [TestCase("signed")]
    [TestCase("wrong_scale")] [TestCase("cross_element")] [TestCase("ordered")]
    [TestCase("escaped")] [TestCase("overwritten")] [TestCase("bypass")]
    public void MissingAddressOrBoundsProofKeepsTheNativeAccess(string fault)
    {
        var f = Build(true, fault: fault); var memory = f.Access.Operands[1];
        Assert.That(CheckedArrayAccessRecovery.Run(f.Method), Is.False);
        Assert.That(f.Access.Operands[1], Is.SameAs(memory));
    }

    [TestCase(false), TestCase(true)]
    public void RecognizablePointerIsCanonicalizedBeforeCounterCoalescing(bool headerFirst)
    {
        var f = Build(true, store: true); var t = app.SystemTypes;
        f.Index.SetOperand(2, new Immediate(0));
        var index = (LocalVariable)f.Index.Destination!;
        var bytes = new LocalVariable("bytes", new(null, "BYTES"), t.SystemUInt64Type);
        var basis = new LocalVariable("basis", new(null, "BASIS"));
        var pointer = new LocalVariable("pointer", new(null, "POINTER"));
        var next = new LocalVariable("next", new(null, "NEXT"), t.SystemUInt64Type);
        f.Method.Locals.AddRange([bytes, basis, pointer, next]);
        var shift = new Instruction(-1, OpCode.ShiftLeft, bytes, index, new Immediate(3)) { IntegerShiftWidth = 64 };
        var address = new Instruction(-1, OpCode.Add, pointer, headerFirst ? basis : f.Array, bytes) { IntegerArithmeticWidth = 64 };
        f.Body.Instructions.InsertRange(0, [shift,
            new(-1, OpCode.Add, basis, f.Array, new Immediate(32)) { IntegerArithmeticWidth = 64 }, address,
            new(-1, OpCode.Add, next, index, new Immediate(1)) { IntegerArithmeticWidth = 64 }]);
        f.Access.SetOperand(0, new MemoryOperand(pointer, addend: headerFirst ? 0 : 32));
        f.Body.Instructions[^1].SetOperand(0, next);
        // This was skipped merely because the general detector could recognize it.
        Assert.That(new ArrayAddressDetector(f.Method.ControlFlowGraph!, 8).Probe((MemoryOperand)f.Access.Operands[0], f.Access), Is.Not.Null);
        Assert.That(CheckedArrayAccessRecovery.Run(f.Method), Is.True);
        Assert.That(((MemoryOperand)f.Access.Operands[0]).Index, Is.SameAs(index));
        Assert.That(CheckedArrayAccessRecovery.Run(f.Method), Is.False);
        SsaForm.Remove(f.Method); ArrayRecovery.Run(f.Method); TypeInference.Run(f.Method);
        DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(app).Emit(f.Method).GetMethod("Run")!;
        for (var n = 0; n < 8; n++)
        {
            var values = Enumerable.Range(0, 8).Select(i => (long)i * 19).ToArray();
            Assert.That(run.Invoke(null, [values, (ulong)n, null]), Is.EqualTo((long)n + 1));
            for (var i = 0; i < 8; i++) Assert.That(values[i], Is.EqualTo(i == n ? 123 : i * 19));
        }
    }
}
