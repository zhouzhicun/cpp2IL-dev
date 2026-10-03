using System;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public partial class ArrayInductionAddressRecoveryTests
{
    private Flow WordReferenceFlow()
    {
        var f = ReferenceByteOffsetFlow(false);
        f.IndexStep.IntegerArithmeticWidth = 32;
        // Deliberately retain wide inferred types: the native definition, not
        // an optimistic managed type guess, must prove zero-extension.
        f.Index.Type = ((LocalVariable)f.IndexStep.Destination!).Type = _app.SystemTypes.SystemUInt64Type;
        f.Compare.IntegerComparisonWidth = 32;
        f.Method.ControlFlowGraph!.Instructions.Single(i => i.Index == 12).IntegerComparisonWidth = 32;
        return f;
    }

    [Test]
    public void BoundedWordCounterAndWideByteOffsetKeepEveryReferenceIdentity()
    {
        var f = WordReferenceFlow();
        Assert.That(ArrayByteOffsetInductionRecovery.Run(f.Method), Is.True);
        Assert.That(f.IndexStep.IntegerArithmeticWidth, Is.EqualTo(32));
        Assert.That(ArrayByteOffsetInductionRecovery.Run(f.Method), Is.False);
        ArrayRecovery.Run(f.Method);
        SsaForm.Remove(f.Method); CopyCoalescer.Run(f.Method); Simplifier.Simplify(f.Method);
        DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Copy")!;
        CheckClearedReferences(run);
    }

    [TestCase("before_bound")] [TestCase("unchecked_backedge")] [TestCase("decrement")]
    [TestCase("oversized_initial")] [TestCase("wide_backedge")] [TestCase("biased_word")]
    public void WordCounterNeedsAnExactNonWrappingRecurrence(string fault)
    {
        var f = WordReferenceFlow();
        switch (fault)
        {
            case "before_bound": f.Body.Instructions.Remove(f.IndexStep); f.Header.Instructions.Insert(3, f.IndexStep); break;
            case "unchecked_backedge": f.Header.Successors.Add(f.Body); f.Body.Predecessors.Add(f.Header); break;
            case "decrement": f.IndexStep.SetOperand(2, new Immediate(-1)); f.PointerStep.SetOperand(2, new Immediate(-8)); break;
            case "oversized_initial": f.IndexPhi.SetOperand(1, new Immediate(uint.MaxValue)); break;
            case "wide_backedge": f.IndexStep.IntegerArithmeticWidth = 64; break;
            case "biased_word":
                f = ReferenceByteOffsetFlow(true); f.IndexStep.IntegerArithmeticWidth = 32; break;
        }
        var before = f.Method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(ArrayByteOffsetInductionRecovery.Run(f.Method), Is.False);
        Assert.That(f.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }

    [TestCase(false)] [TestCase(true)]
    public void CheckedArraySlotCanBePassedByReferenceForReferenceElements(bool wrongReferent)
    {
        var f = WordReferenceFlow();
        f.Body.Instructions.Remove(f.Store);
        var add = f.Body.Instructions.Single(i => i.OpCode == OpCode.Add && ReferenceEquals(i.Operands[1], f.Array));
        var pointer = (LocalVariable)add.Destination!;
        var referent = wrongReferent ? _app.SystemTypes.SystemStringType : _app.SystemTypes.SystemObjectType;
        var callee = ((InjectedTypeAnalysisContext)f.Method.DeclaringType!).InjectMethodContext("ClearSlot", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, new ByRefTypeAnalysisContext(referent));
        var call = new Instruction(-1, OpCode.CallVoid, callee, pointer) { CallArgumentLayout = CallArgumentLayout.Signature };
        f.Body.Instructions.Insert(f.Body.Instructions.IndexOf(add) + 1, call);
        Assert.That(ArrayByteOffsetInductionRecovery.Run(f.Method), Is.EqualTo(!wrongReferent));
        if (wrongReferent) return;
        Assert.That(add.Operands[1], Is.TypeOf<AddressOf>());
        Assert.That(pointer.Type, Is.TypeOf<ByRefTypeAnalysisContext>());
        ArrayRecovery.Run(f.Method);
        SsaForm.Remove(f.Method); CopyCoalescer.Run(f.Method); Simplifier.Simplify(f.Method);
        DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        var harness = new AggregateExecutionHarness(_app);
        var method = harness.Method(callee); method.CilMethodBody = new CilMethodBody();
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ldnull);
        method.CilMethodBody.Instructions.Add(CilOpCodes.Stind_Ref);
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        CheckClearedReferences(harness.Emit(f.Method).GetMethod("Copy")!);
    }

    private static void CheckClearedReferences(MethodInfo run)
    {
        var sourceType = run.GetParameters()[1].ParameterType.GetElementType()!;
        for (var length = 0; length < 12; length++)
        for (var count = -1; count <= length + 2; count++)
        {
            var values = Enumerable.Range(0, length).Select(_ => new object()).ToArray();
            var before = values.ToArray(); var source = Array.CreateInstance(sourceType, length);
            run.Invoke(null, [values, source, count, Activator.CreateInstance(sourceType)]);
            for (var i = 0; i < length; i++) Assert.That(values[i], Is.SameAs(i < count ? null : before[i]));
        }
    }
}
