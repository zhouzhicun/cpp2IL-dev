using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class NullableCastScopeRecoveryTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Load() => app = TestGameLoader.LoadSimple2019Game();
    private sealed record Flow(MethodAnalysisContext Method, LocalVariable Input, LocalVariable Instance,
        TypeAnalysisContext Target, Block Start, Block Check, Block Failed, Block Join, Instruction NullCheck, Instruction Read);

    private Flow Build(bool inverted = false, bool loop = false)
    {
        var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "CastJoin" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var field = owner.InjectFieldContext("Payload", t.SystemInt32Type, FieldAttributes.Public);
        var method = owner.InjectMethodContext("Read", t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, t.SystemObjectType, t.SystemBooleanType);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new(null, "X0"), t.SystemObjectType) { ParameterIndex = 0 };
        var repeat = new LocalVariable(method.Parameters[1].ParameterName, new(null, "X1"), t.SystemBooleanType) { ParameterIndex = 1 };
        var instance = new LocalVariable("typed", new(null, "TYPED"), owner);
        var flag = new LocalVariable("flag", new(null, "FLAG"), t.SystemBooleanType);
        var flipped = new LocalVariable("flipped", new(null, "FLIPPED"), t.SystemBooleanType);
        var invalid = new LocalVariable("invalid", new(null, "INVALID"), t.SystemBooleanType);
        var value = new LocalVariable("value", new(null, "VALUE"), t.SystemInt32Type);
        method.ParameterLocals = [input, repeat]; method.Locals = [input, repeat, instance, flag, flipped, invalid, value]; method.AnalysisWarnings = [];
        var start = new Block(); var check = new Block(); var success = new Block(); var failed = new Block(); var join = new Block(); var back = new Block(); var done = new Block();
        var nullCheck = new Instruction(-1, inverted ? OpCode.CheckNotEqual : OpCode.CheckEqual, flag, input, new Immediate(0)) { IntegerComparisonWidth = 64 };
        start.Instructions = [nullCheck];
        if (inverted) start.Instructions.Add(new(-1, OpCode.Not, flipped, flag));
        start.Instructions.Add(new(-1, OpCode.ConditionalJump, join, inverted ? flipped : flag));
        check.Instructions = [new(-1, OpCode.IsInst, instance, owner, input), new(-1, OpCode.CheckEqual, invalid, instance, new Immediate(0)), new(-1, OpCode.ConditionalJump, failed, invalid)];
        success.Instructions = [new(-1, OpCode.Jump, join)]; failed.Instructions = [new(-1, OpCode.Return, new Immediate(-999))];
        var read = new Instruction(-1, OpCode.Move, value, new FieldReference(field, input, 16)) { Address = 0x4000 };
        join.Instructions = [read, loop ? new(-1, OpCode.ConditionalJump, back, repeat) : new(-1, OpCode.Return, value)];
        back.Instructions = [new(-1, OpCode.Jump, join)]; done.Instructions = [new(-1, OpCode.Return, value)];
        var cfg = method.ControlFlowGraph = new ISILControlFlowGraph([]);
        cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = loop ? [cfg.EntryBlock, start, check, success, failed, join, done, back, cfg.ExitBlock] : [cfg.EntryBlock, start, check, success, failed, join, cfg.ExitBlock];
        Link(cfg.EntryBlock, start); Link(start, check); Link(start, join); Link(check, success); Link(check, failed); Link(success, join); Link(failed, cfg.ExitBlock);
        if (loop) { Link(join, done); Link(join, back); Link(back, join); Link(done, cfg.ExitBlock); }
        else Link(join, cfg.ExitBlock);
        for (var i = 0; i < cfg.Blocks.Count; i++) { cfg.Blocks[i].ID = i; cfg.Blocks[i].CalculateBlockType(); }
        return new(method, input, instance, owner, start, check, failed, join, nullCheck, read);
    }
    private static void Link(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }

    [TestCase(false, false)] [TestCase(true, false)] [TestCase(false, true)] [TestCase(true, true)]
    public void JoinedNullAndSuccessfulTypeTestPreserveFieldsAndExceptions(bool inverted, bool loop)
    {
        var f = Build(inverted, loop);
        var old = f.Method.ControlFlowGraph!.Instructions.ToArray();
        Assert.That(NullableCastScopeRecovery.Run(f.Method), Is.True);
        Assert.That(NullableCastScopeRecovery.Run(f.Method), Is.False);
        Assert.That(old.All(i => f.Method.ControlFlowGraph.Instructions.Contains(i)), Is.True);
        Assert.That(((FieldReference)f.Read.Operands[1]).Local.Type, Is.SameAs(f.Target));
        Assert.That(f.Input.Type, Is.SameAs(app.SystemTypes.SystemObjectType));
        Assert.That(f.Read.Address, Is.EqualTo(0x4000));
        var run = new AggregateExecutionHarness(app).Emit(f.Method).GetMethod("Read")!;
        var generated = run.DeclaringType!.Assembly.GetTypes().Single(t => t.GetField("Payload") != null);
        var value = Activator.CreateInstance(generated)!;
        foreach (var payload in new[] { int.MinValue, -1, 0, 1, int.MaxValue })
        {
            generated.GetField("Payload")!.SetValue(value, payload);
            Assert.That(run.Invoke(null, [value, false]), Is.EqualTo(payload));
        }
        Assert.That(run.Invoke(null, [new object(), false]), Is.EqualTo(-999));
        Assert.That(Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [null, false]))!.InnerException, Is.TypeOf<NullReferenceException>());
    }

    [TestCase("failed-joins")] [TestCase("unknown-bypass")] [TestCase("input-written")]
    [TestCase("escaped")] [TestCase("narrow-null-test")] [TestCase("unrelated-null-test")]
    [TestCase("instance-written")] [TestCase("narrow-instance-test")]
    public void EveryUnprovedIncomingPathOrUnstableIdentityRejectsTheJoin(string kind)
    {
        var f = Build(); var cfg = f.Method.ControlFlowGraph!;
        switch (kind)
        {
            case "failed-joins":
                f.Failed.Successors.Clear(); cfg.ExitBlock.Predecessors.Remove(f.Failed);
                f.Failed.Instructions = [new(-1, OpCode.Jump, f.Join)]; Link(f.Failed, f.Join); break;
            case "unknown-bypass": Link(cfg.EntryBlock, f.Join); break;
            case "input-written": f.Join.Instructions.Insert(0, new(-1, OpCode.Move, f.Input, new Immediate(0))); break;
            case "escaped": f.Start.Instructions.Insert(0, new(-1, OpCode.Move, new LocalVariable("escaped", new(null, "ESCAPED")), new AddressOf(f.Input))); break;
            case "narrow-null-test": f.NullCheck.IntegerComparisonWidth = 32; break;
            case "unrelated-null-test": f.NullCheck.SetOperand(1, new LocalVariable("other", new(null, "OTHER"), app.SystemTypes.SystemObjectType)); break;
            case "instance-written": f.Check.Instructions.Insert(1, new(-1, OpCode.Move, f.Instance, new Immediate(0))); break;
            case "narrow-instance-test": f.Check.Instructions[1].IntegerComparisonWidth = 32; break;
        }
        Assert.That(NullableCastScopeRecovery.Run(f.Method), Is.False);
        Assert.That(((FieldReference)f.Read.Operands[1]).Local, Is.SameAs(f.Input));
    }

    [TestCase(false)] [TestCase(true)]
    public void NullProofMustReferToTheSameLoadedSnapshot(bool staleNullTest)
    {
        var f = Build();
        var parameter = new LocalVariable("original", new(null, "ORIGINAL"), app.SystemTypes.SystemObjectType) { ParameterIndex = 0 };
        f.Method.ParameterLocals[0] = parameter; f.Method.Locals.Add(parameter); f.Input.ParameterIndex = -1;
        f.Start.Instructions.Insert(staleNullTest ? 1 : 0, new(-1, OpCode.Move, f.Input, parameter));
        Assert.That(NullableCastScopeRecovery.Run(f.Method), Is.EqualTo(!staleNullTest));
        Assert.That(ReferenceEquals(((FieldReference)f.Read.Operands[1]).Local, f.Input), Is.EqualTo(staleNullTest));
    }

    [Test]
    public void ReturnValuesAreReadsButCallDestinationsAreNotRetargeted()
    {
        var f = Build();
        var callee = f.Target.Methods.First(m => m.Name == "Read");
        var call = new Instruction(-1, OpCode.Call, callee, f.Input, f.Input);
        Assert.That(CastScopeTypePropagation.Retarget(call, f.Input, f.Instance), Is.True);
        Assert.That(call.Operands[1], Is.SameAs(f.Input));
        Assert.That(call.Operands[2], Is.SameAs(f.Instance));
        var ret = new Instruction(-1, OpCode.Return, f.Input);
        Assert.That(CastScopeTypePropagation.Retarget(ret, f.Input, f.Instance), Is.True);
        Assert.That(ret.Operands[0], Is.SameAs(f.Instance));
    }
}
