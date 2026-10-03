using System;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class CastJoinLoopExecutionTests
{
    [Test]
    public void RetriedProducerReturningNullDoesNotReuseEarlierCastResult()
    {
        var app = TestGameLoader.LoadSimple2019Game(); var types = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "CastLoop" + Guid.NewGuid().ToString("N"),
            types.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", types.SystemStringType, MethodAttributes.Public | MethodAttributes.Static, types.SystemObjectType);
        var next = owner.InjectMethodContext("Next", types.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static,
            types.SystemObjectType, types.SystemInt32Type);
        LocalVariable Local(string name, TypeAnalysisContext type) => new(name, new(null, name), type);
        var input = Local(method.Parameters[0].ParameterName, types.SystemObjectType); input.ParameterIndex = 0;
        var counter = Local("counter", types.SystemInt32Type); var subject = Local("subject", types.SystemObjectType);
        var alias = Local("alias", types.SystemObjectType); var instance = Local("typed", types.SystemStringType);
        var snapshot = Local("snapshot", types.SystemStringType); var flag = Local("flag", types.SystemBooleanType);
        var invalid = Local("invalid", types.SystemBooleanType); var repeat = Local("repeat", types.SystemBooleanType);
        var produce = new Instruction(1, OpCode.Call, next, subject, input, counter);
        var capture = new Instruction(8, OpCode.Move, snapshot, alias);
        var fail = new Instruction(12, OpCode.Return, new StringLiteral("invalid"));
        method.ControlFlowGraph = new([
            new(0, OpCode.Move, counter, new Immediate(0)), produce,
            new(2, OpCode.Move, alias, subject),
            new(3, OpCode.CheckEqual, flag, subject, new Immediate(0)), new(4, OpCode.ConditionalJump, capture, flag),
            new(5, OpCode.IsInst, instance, types.SystemStringType, alias),
            new(6, OpCode.CheckEqual, invalid, instance, new Immediate(0)), new(7, OpCode.ConditionalJump, fail, invalid),
            capture, new(9, OpCode.Add, counter, counter, new Immediate(1)), new(10, OpCode.CheckLess, repeat, counter, new Immediate(2)),
            new(11, OpCode.ConditionalJump, produce, repeat), new(13, OpCode.Return, snapshot), fail]);
        method.ParameterLocals = [input]; method.Locals = [input, counter, subject, alias, instance, snapshot, flag, invalid, repeat]; method.AnalysisWarnings = [];
        Assert.That(CastScopeTypePropagation.Run(method), Is.True);
        Assert.That(capture.Operands[1], Is.Not.SameAs(instance), "The non-null arm's local does not dominate the null bypass.");
        var harness = new AggregateExecutionHarness(app);
        var definition = harness.Method(next); definition.CilMethodBody = new CilMethodBody();
        var code = definition.CilMethodBody.Instructions;
        var nullValue = new CilInstruction(CilOpCodes.Ldnull);
        code.Add(CilOpCodes.Ldarg_1); code.Add(CilOpCodes.Brtrue, nullValue.CreateLabel());
        code.Add(CilOpCodes.Ldarg_0); code.Add(CilOpCodes.Ret); code.Add(nullValue); code.Add(CilOpCodes.Ret);
        var run = harness.Emit(method).GetMethod("Run")!;
        Assert.That(run.Invoke(null, ["first iteration"]), Is.Null);
        Assert.That(run.Invoke(null, [null]), Is.Null);
        Assert.That(run.Invoke(null, [new object()]), Is.EqualTo("invalid"));
    }
}
