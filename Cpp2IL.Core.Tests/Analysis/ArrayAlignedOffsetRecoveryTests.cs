using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ArrayAlignedOffsetRecoveryTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Load() => app = TestGameLoader.LoadSimple2019Game();
    private sealed record Flow(MethodAnalysisContext Method, Instruction Phi, Instruction Step, Instruction Load, Instruction Condition);

    private Flow Build(bool packed, int initial = 0, int stepOverride = 0, int nativeWidth = 64)
    {
        var t = app.SystemTypes;
        var arrayType = new SzArrayTypeAnalysisContext(t.SystemInt16Type);
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "Offsets" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Sum", t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, arrayType);
        var array = new LocalVariable(method.Parameters[0].ParameterName, new(null, "X0"), arrayType) { ParameterIndex = 0 };
        method.ParameterLocals = [array]; method.Locals = [array]; method.AnalysisWarnings = [];
        LocalVariable L(string name, TypeAnalysisContext? type)
        { var value = new LocalVariable(name, new(null, name), type); method.Locals.Add(value); return value; }
        var offset = L("offset", t.SystemInt32Type); var next = L("next", t.SystemInt32Type);
        var sum = L("sum", t.SystemInt32Type); var added = L("added", t.SystemInt32Type);
        var length = L("length", t.SystemInt32Type); var limit = L("limit", t.SystemUInt64Type);
        var stop = L("stop", t.SystemBooleanType); var read = L("read", t.SystemInt32Type);
        var bytes = packed ? L("bytes", t.SystemInt64Type) : offset;
        var start = new Block(); var header = new Block(); var body = new Block(); var end = new Block();
        var phi = new Instruction(-1, OpCode.Phi, offset, new Immediate(initial), next);
        var total = new Instruction(-1, OpCode.Phi, sum, new Immediate(0), added);
        var step = new Instruction(-1, OpCode.Add, next, offset, new Immediate(stepOverride != 0 ? stepOverride : packed ? 1L << 32 : 2)) { IntegerArithmeticWidth = nativeWidth };
        var load = new Instruction(-1, OpCode.Move, read, new MemoryOperand(array, bytes, 32, 1))
            { Address = 0x1000, MemoryAccessSize = 2, NativeMemoryAccess = new(2, 32, true, false, false) };
        var condition = new Instruction(-1, OpCode.CheckGreaterOrEqualUnsigned, stop, offset, limit) { IntegerComparisonWidth = 64 };
        start.Instructions = [new(-1, OpCode.Move, length, new ArrayLength(array)),
            new(-1, OpCode.ShiftLeft, limit, length, new Immediate(packed ? 32 : 1)) { IntegerShiftWidth = 64 }, new(-1, OpCode.Jump, header)];
        header.Instructions = [phi, total, condition, new(-1, OpCode.ConditionalJump, end, stop)];
        if (packed) body.Instructions.Add(new(-1, OpCode.ShiftRight, bytes, offset, new Immediate(31)) { IntegerShiftWidth = 64 });
        body.Instructions.AddRange([load, new(-1, OpCode.Add, added, sum, read) { IntegerArithmeticWidth = 32 }, step, new(-1, OpCode.Jump, header)]);
        end.Instructions = [new(-1, OpCode.Return, sum)];
        var cfg = method.ControlFlowGraph = new ISILControlFlowGraph([]);
        cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, start, header, body, end, cfg.ExitBlock];
        void Link(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        Link(cfg.EntryBlock, start); Link(start, header); Link(header, body); Link(header, end); Link(body, header); Link(end, cfg.ExitBlock);
        for (var i = 0; i < cfg.Blocks.Count; i++) { cfg.Blocks[i].ID = i; cfg.Blocks[i].CalculateBlockType(); }
        return new(method, phi, step, load, condition);
    }

    [TestCase(false)] [TestCase(true)]
    public void ExecutesByteRecurrenceAndSignExtendedPackedRecurrence(bool packed)
    {
        var f = Build(packed);
        var oldInstructions = f.Method.ControlFlowGraph!.Instructions.ToArray();
        var condition = f.Condition.Operands.ToArray();
        Assert.That(ArrayAlignedOffsetRecovery.Run(f.Method), Is.True);
        Assert.That(ArrayAlignedOffsetRecovery.Run(f.Method), Is.False);
        Assert.That(oldInstructions.All(i => f.Method.ControlFlowGraph.Instructions.Contains(i)), Is.True);
        Assert.That(f.Condition.Operands, Is.EqualTo(condition));
        Assert.That(f.Load.Address, Is.EqualTo(0x1000));
        Assert.That(((LocalVariable)f.Phi.Destination!).Type!.FullName, Is.EqualTo("System.UInt64"));
        ArrayRecovery.Run(f.Method);
        Assert.That(f.Load.Operands[1], Is.TypeOf<ArrayAccess>());
        DeadCodeEliminator.Run(f.Method); SsaForm.Remove(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(app).Emit(f.Method).GetMethod("Sum")!;
        foreach (var values in new short[][] { [], [1], [1, 2, 3], [-1, short.MinValue, short.MaxValue, 7], Enumerable.Range(0, 100).Select(i => (short)i).ToArray() })
            Assert.That(run.Invoke(null, [values]), Is.EqualTo(values.Sum(v => v)));
        Assert.That(Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [null]))!.InnerException, Is.TypeOf<NullReferenceException>());
    }

    [TestCase(1, 2, 64)] [TestCase(0, 1, 64)] [TestCase(0, 2, 32)]
    public void UnprovedAlignmentOrNarrowRecurrenceLeavesEvidenceUnchanged(int initial, int step, int width)
    {
        var f = Build(false, initial, step, width);
        var original = f.Load.Operands[1]; var type = ((LocalVariable)f.Phi.Destination!).Type;
        Assert.That(ArrayAlignedOffsetRecovery.Run(f.Method), Is.False);
        Assert.That(f.Load.Operands[1], Is.SameAs(original));
        Assert.That(((LocalVariable)f.Phi.Destination!).Type, Is.SameAs(type));
    }

    [Test]
    public void AnExistingAffineIndexKeepsItsOriginalBoundsIdentity()
    {
        var f = Build(false);
        var block = f.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(f.Load));
        var scaled = new LocalVariable("scaled", new(null, "SCALED"), app.SystemTypes.SystemUInt64Type);
        var offset = (LocalVariable)f.Phi.Destination!;
        block.Instructions.Insert(0, new(-1, OpCode.ShiftLeft, scaled, offset, new Immediate(1)) { IntegerShiftWidth = 64 });
        var original = (MemoryOperand)f.Load.Operands[1];
        f.Load.SetOperand(1, new MemoryOperand(original.Base, scaled, 32, 1)); f.Method.Locals.Add(scaled);
        Assert.That(ArrayAlignedOffsetRecovery.Run(f.Method), Is.False);
        Assert.That(((MemoryOperand)f.Load.Operands[1]).Index, Is.SameAs(scaled));
    }

    [Test]
    public void MultipleDefinitionsAndAddressEscapesCannotSupplyAnIndexProof()
    {
        foreach (var escape in new[] { false, true })
        {
            var f = Build(false); var offset = (LocalVariable)f.Phi.Destination!;
            var block = f.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(f.Step));
            block.Instructions.Insert(0, escape ? new(-1, OpCode.Move, new LocalVariable("escape", new(null,"ESCAPE")), new AddressOf(offset))
                : new(-1, OpCode.Move, offset, new Immediate(1)));
            Assert.That(ArrayAlignedOffsetRecovery.Run(f.Method), Is.False);
        }
    }
}
