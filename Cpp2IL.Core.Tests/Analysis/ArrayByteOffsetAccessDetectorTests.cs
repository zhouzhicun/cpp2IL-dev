using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public partial class ArrayInductionAddressRecoveryTests
{
    private Flow ByteOffsetConditionFlow(int directScale)
    {
        var flow = ByteOffsetFlow();
        var offset = (LocalVariable)flow.PointerPhi.Operands[0];
        var next = (LocalVariable)flow.PointerStep.Operands[0];
        offset.Type = next.Type = _app.SystemTypes.SystemInt64Type;
        flow.Initial.SetOperand(1, new Immediate(43)); // header + field bias 11
        foreach (var store in new[] { flow.Zero, flow.Store })
        {
            var memory = (MemoryOperand)store.Operands[0];
            store.SetOperand(0, new MemoryOperand(memory.Base, null, memory.Addend - 11));
        }
        if (directScale >= 0)
            flow.Zero.SetOperand(0, new MemoryOperand(flow.Array, offset, -3, directScale));
        var limit = new LocalVariable("atLimit", new Register(null, "AT_LIMIT"), _app.SystemTypes.SystemBooleanType);
        flow.Method.Locals.Add(limit);
        var exit = flow.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Any(i => i.OpCode == OpCode.Return));
        flow.Body.Instructions.Insert(flow.Body.Instructions.Count - 1,
            new(-1, OpCode.CheckGreaterOrEqualUnsigned, limit, next, new Immediate(79)) { IntegerComparisonWidth = 64 });
        flow.Body.Instructions[^1] = new(-1, OpCode.ConditionalJump, exit, limit);
        flow.Body.Successors.Add(exit); exit.Predecessors.Add(flow.Body);
        return flow;
    }

    [TestCase(-1)] [TestCase(0)] [TestCase(1)]
    public void ByteOffsetLoopConditionSurvivesRecoveryAndControlsExecution(int directScale)
    {
        var flow = ByteOffsetConditionFlow(directScale);
        var condition = flow.Body.Instructions[^2];
        var conditionOperands = condition.Operands.ToArray();
        var instructions = flow.Method.ControlFlowGraph!.Instructions.ToArray();
        Assert.That(ArrayByteOffsetInductionRecovery.Run(flow.Method), Is.True);
        Assert.That(condition.Operands, Is.EqualTo(conditionOperands));
        Assert.That(flow.Method.ControlFlowGraph.Instructions, Is.EqualTo(instructions));
        Assert.That(((MemoryOperand)flow.Zero.Operands[0]).Index, Is.SameAs(flow.Index));
        Assert.That(((MemoryOperand)flow.Zero.Operands[0]).Addend, Is.EqualTo(40));
        Assert.That(ArrayByteOffsetInductionRecovery.Run(flow.Method), Is.False);
        Assert.That(ArrayFieldStoreRecovery.Run(flow.Method), Is.True);
        ArrayRecovery.Run(flow.Method);
        SsaForm.Remove(flow.Method); CopyCoalescer.Run(flow.Method); Simplifier.Simplify(flow.Method);
        DeadCodeEliminator.Run(flow.Method); LocalVariables.RemoveUnused(flow.Method);
        var run = new AggregateExecutionHarness(_app).Emit(flow.Method).GetMethod("Copy")!;
        var destinationType = run.GetParameters()[0].ParameterType.GetElementType()!;
        var sourceType = run.GetParameters()[1].ParameterType.GetElementType()!;
        for (var length = 0; length < 8; length++)
        for (var count = 0; count < 9; count++)
        {
            var destination = Array.CreateInstance(destinationType, length);
            var source = Array.CreateInstance(sourceType, length);
            for (var i = 0; i < length; i++)
            {
                var n = 0; source.SetValue(AggregateExecutionHarness.Make(sourceType, [i + 1f, i + 7f], ref n), i);
            }
            run.Invoke(null, [destination, source, count, Activator.CreateInstance(sourceType)]);
            for (var i = 0; i < length; i++)
                Assert.That(AggregateExecutionHarness.Flatten(destination.GetValue(i)!),
                    Is.EqualTo(i < Math.Min(count, 3) ? new object[] { i + 1f, i + 7f, 0f } : new object[] { 0f, 0f, 0f }));
        }
    }

    [TestCase("stride")] [TestCase("scale")] [TestCase("ordered")]
    [TestCase("wrong_array")] [TestCase("overrun")] [TestCase("narrow_step")]
    public void ByteOffsetDirectAccessNeedsLayoutAndGuardEvidence(string mutation)
    {
        var flow = ByteOffsetConditionFlow(1);
        var memory = (MemoryOperand)flow.Zero.Operands[0];
        switch (mutation)
        {
            case "stride": flow.PointerStep.SetOperand(2, new Immediate(16)); break;
            case "scale": memory.Scale = 2; flow.Zero.SetOperand(0, memory); break;
            case "ordered": flow.Zero.NativeMemoryAccess = new(4, 32, false, false, true); break;
            case "wrong_array":
                var other = new LocalVariable("unguarded", new Register(null, "OTHER"), flow.Array.Type);
                flow.Method.Locals.Add(other); memory.Base = other; flow.Zero.SetOperand(0, memory); break;
            case "overrun": flow.Zero.MemoryAccessSize = 8; break;
            case "narrow_step": flow.PointerStep.IntegerArithmeticWidth = 32; break;
        }
        var before = flow.Method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(ArrayByteOffsetInductionRecovery.Run(flow.Method), Is.False);
        Assert.That(flow.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }

    [TestCase("valid", true)] [TestCase("word_only", false)]
    [TestCase("other_index", false)] [TestCase("signed_full", false)]
    [TestCase("unchecked_snapshot", false)]
    public void EarlierFullWidthBoundAllowsLaterWordGuardForTheSameIndex(string mutation, bool expected)
    {
        var flow = ByteOffsetConditionFlow(1);
        flow.Index.Type = _app.SystemTypes.SystemInt64Type;
        // Check against source.Length at X width, then against destination.Length at W width.
        flow.Guard.Instructions[0].SetOperand(1, new ArrayLength(flow.Method.ParameterLocals[1]));
        var second = flow.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Any(i => i.Index == 12));
        second.Instructions[0].SetOperand(1, new ArrayLength(flow.Array));
        second.Instructions.Single(i => i.Index == 12).IntegerComparisonWidth = 32;
        if (mutation == "word_only") flow.Compare.IntegerComparisonWidth = 32;
        if (mutation == "other_index") flow.Compare.SetOperand(1, flow.Method.ParameterLocals[2]);
        if (mutation == "signed_full") flow.Compare.OpCode = OpCode.CheckGreaterOrEqual;
        if (mutation == "unchecked_snapshot") second.Instructions[0].SetOperand(1, new ArrayLength(flow.Method.ParameterLocals[1]));
        var before = flow.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(ArrayByteOffsetInductionRecovery.Run(flow.Method), Is.EqualTo(expected));
        if (!expected) Assert.That(flow.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }

    [TestCase(false, false)] [TestCase(true, false)] [TestCase(false, true)]
    public void ByteOffsetElementReceiverRequiresExactMetadataReferent(bool biased, bool wrongType)
    {
        var flow = ByteOffsetFlow();
        var element = ((SzArrayTypeAnalysisContext)flow.Array.Type!).ElementType;
        var add = flow.Body.Instructions.Single(i => i.OpCode == OpCode.Add && ReferenceEquals(i.Operands[1], flow.Array));
        var pointer = (LocalVariable)add.Operands[0];
        flow.Body.Instructions.Remove(flow.Zero); flow.Body.Instructions.Remove(flow.Store);
        var producer = add;
        if (biased)
        {
            flow.Initial.SetOperand(1, new Immediate(43));
            var corrected = new LocalVariable("elementStart", new Register(null, "ELEMENT_START"));
            flow.Method.Locals.Add(corrected);
            producer = new(-1, OpCode.Subtract, corrected, pointer, new Immediate(11)) { IntegerArithmeticWidth = 64 };
            flow.Body.Instructions.Insert(flow.Body.Instructions.IndexOf(add) + 1, producer);
            pointer = corrected;
        }
        var callee = ((InjectedTypeAnalysisContext)flow.Method.DeclaringType!).InjectMethodContext("UseElement",
            _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static,
            new ByRefTypeAnalysisContext(wrongType ? _app.SystemTypes.SystemInt32Type : element));
        var call = new Instruction(-1, OpCode.CallVoid, callee, pointer) { CallArgumentLayout = CallArgumentLayout.Signature };
        flow.Body.Instructions.Insert(flow.Body.Instructions.IndexOf(producer) + 1, call);
        Assert.That(ArrayByteOffsetInductionRecovery.Run(flow.Method), Is.EqualTo(!wrongType));
        if (wrongType) { Assert.That(producer.OpCode, Is.EqualTo(OpCode.Add)); return; }
        Assert.That(producer.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(producer.Operands[1], Is.TypeOf<AddressOf>());
        Assert.That(pointer.Type, Is.TypeOf<ByRefTypeAnalysisContext>());
        Assert.That(((ByRefTypeAnalysisContext)pointer.Type!).ElementType, Is.SameAs(element));
        Assert.That(call.Operands[1], Is.SameAs(pointer));
        Assert.That(ArrayByteOffsetInductionRecovery.Run(flow.Method), Is.False);
    }
}
