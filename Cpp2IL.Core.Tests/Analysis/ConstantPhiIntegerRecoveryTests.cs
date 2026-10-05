using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ConstantPhiIntegerRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private (MethodAnalysisContext Method, Instruction Phi) Create(long left, long right, int width = 32)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "IntegerJoin" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemUInt32Type, MethodAttributes.Public | MethodAttributes.Static, t.SystemBooleanType);
        var choose = new Register(null, "X0"); var value = new Register(null, "X8"); var flag = new Register(null, "FLAG");
        var alternative = new Instruction(3, OpCode.Move, value, new Immediate(right));
        var compare = new Instruction(4, OpCode.CheckLessUnsigned, flag, value, new Immediate(100)) { IntegerComparisonWidth = width };
        var ret = new Instruction(6, OpCode.Return, value);
        method.ControlFlowGraph = new([
            new(0, OpCode.ConditionalJump, alternative, choose), new(1, OpCode.Move, value, new Immediate(left)),
            new(2, OpCode.Jump, compare), alternative, compare, new(5, OpCode.ConditionalJump, ret, flag), ret]);
        method.ParameterOperands = [choose]; method.AnalysisWarnings = [];
        method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method);
        var phi = method.ControlFlowGraph.Instructions.Single(i => i.OpCode == OpCode.Phi);
        ((LocalVariable)phi.Destination!).Type = t.SystemObjectType; // A provisional backward consumer guess.
        return (method, phi);
    }

    [TestCase(0L, 3L)]
    [TestCase(3L, 60L)]
    [TestCase(0x80000000L, 0xffffffffL)]
    public void ConstantWordJoinOverridesConsumerGuessAndExecutes(long left, long right)
    {
        var (method, phi) = Create(left, right);
        Assert.That(ConstantPhiIntegerRecovery.Run(method), Is.True);
        Assert.That(((LocalVariable)phi.Destination!).Type!.FullName, Is.EqualTo("System.UInt32"));
        Assert.That(ConstantPhiIntegerRecovery.Run(method), Is.False, "The producer proof must converge.");
        LocalVariables.ResolveTypesAndFields(method);
        SsaForm.Remove(method); CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        Assert.That(run.Invoke(null, [false]), Is.EqualTo((uint)left));
        Assert.That(run.Invoke(null, [true]), Is.EqualTo((uint)right));
    }

    [TestCase(0L, 0L, 32)]
    [TestCase(-1L, 3L, 32)]
    [TestCase(0x100000003L, 3L, 32)]
    [TestCase(3L, 60L, 64)]
    [TestCase(3L, 60L, 0)]
    public void AmbiguousNullWideBitsAndNonWordComparisonsAreNotEvidence(long left, long right, int width)
    {
        var (method, phi) = Create(left, right, width);
        Assert.That(ConstantPhiIntegerRecovery.Run(method), Is.False);
        Assert.That(((LocalVariable)phi.Destination!).Type!.FullName, Is.EqualTo("System.Object"));
    }

    [TestCase("unknown")]
    [TestCase("reference")]
    [TestCase("memory")]
    [TestCase("float")]
    [TestCase("mutable")]
    public void IndependentUnknownAndNonIntegerProducersBlockProof(string kind)
    {
        var (method, phi) = Create(3, 60);
        var input = (LocalVariable)phi.Operands[1];
        var definition = method.ControlFlowGraph!.Instructions.Single(i => ReferenceEquals(i.Destination, input));
        switch (kind)
        {
            case "unknown": definition.SetOperand(1, new LocalVariable("unknown", new Register(null, "UNKNOWN"))); break;
            case "reference":
                var reference = new LocalVariable("reference", new Register(null, "REFERENCE"), _app.SystemTypes.SystemObjectType);
                method.ParameterLocals.Add(reference); definition.SetOperand(1, reference); break;
            case "memory": definition.MemoryAccessSize = 4; break;
            case "float": definition.FloatingMoveWidth = 32; break;
            case "mutable": method.ControlFlowGraph.EntryBlock.Instructions.Insert(0, new(-1, OpCode.Move, input, new Immediate(7))); break;
        }
        Assert.That(ConstantPhiIntegerRecovery.Run(method), Is.False);
    }

    [TestCase(false, false)] [TestCase(false, true)]
    [TestCase(true, false)] [TestCase(true, true)]
    public void ExposedStorageCannotProveAConstantJoin(bool addressPhi, bool copiedAddress)
    {
        var (method, phi) = Create(3, 60);
        var storage = (LocalVariable)phi.Operands[addressPhi ? 0 : 1];
        var definition = method.ControlFlowGraph!.Instructions.Single(i => ReferenceEquals(i.Destination, storage));
        var block = method.ControlFlowGraph.Blocks.Single(b => b.Instructions.Contains(definition));
        var position = block.Instructions.IndexOf(definition) + 1;
        var mutator = ((InjectedTypeAnalysisContext)method.DeclaringType!).InjectMethodContext("Mutate",
            _app.SystemTypes.SystemVoidType, MethodAttributes.Static, new ByRefTypeAnalysisContext(_app.SystemTypes.SystemUInt64Type));
        IOperand argument = new AddressOf(storage);
        if (copiedAddress)
        {
            var pointer = new LocalVariable("escaped", new Register(null, "ESCAPED"),
                new ByRefTypeAnalysisContext(_app.SystemTypes.SystemUInt64Type));
            block.Instructions.Insert(position++, new(-1, OpCode.Move, pointer, argument));
            method.Locals.Add(pointer);
            argument = pointer;
        }
        block.Instructions.Insert(position, new(-1, OpCode.CallVoid, mutator, argument));
        Assert.That(FrameSlots.OffsetOf(storage), Is.Null, "Synthetic storage is not necessarily a stack_* slot.");
        Assert.That(LocalStorageAccess.Collect(method.ControlFlowGraph), Does.Not.Contain(storage));
        Assert.That(ConstantPhiIntegerRecovery.Run(method), Is.False,
            "The address can overwrite high bits without an additional direct definition.");
        Assert.That(((LocalVariable)phi.Destination!).Type!.FullName, Is.EqualTo("System.Object"));
    }

    [Test]
    public void PhiCycleRequiresAnIndependentConstant()
    {
        var (method, phi) = Create(3, 60);
        var result = (LocalVariable)phi.Destination!;
        phi.SetOperand(1, result); phi.SetOperand(2, result);
        Assert.That(ConstantPhiIntegerRecovery.Run(method), Is.False);
        phi.SetOperand(2, new Immediate(3));
        Assert.That(ConstantPhiIntegerRecovery.Run(method), Is.True);
    }
}
