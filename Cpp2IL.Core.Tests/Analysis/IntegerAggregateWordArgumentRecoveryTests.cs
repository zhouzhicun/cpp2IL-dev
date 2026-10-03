using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class IntegerAggregateWordArgumentRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase("parameter", true)] [TestCase("copy", true)] [TestCase("narrow_copy", false)]
    [TestCase("this", false)] [TestCase("floating_register", false)] [TestCase("unknown", false)]
    [TestCase("byref", false)] [TestCase("overwritten", false)]
    public void IncomingGpAggregateSuppliesOnlyTheProvenLowWord(string shape, bool expected)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "IncomingWord" + System.Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("first", t.SystemInt32Type, FieldAttributes.Public);
        owner.InjectFieldContext("second", t.SystemInt32Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var parameterType = shape == "byref" ? (TypeAnalysisContext)new ByRefTypeAnalysisContext(type) : type;
        var method = owner.InjectMethodContext("Run", t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, parameterType);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new(null, "X0"), type)
            { ParameterIndex = shape == "unknown" ? -1 : 0, IsThis = shape == "this" };
        var argument = shape is "copy" or "narrow_copy" ? new LocalVariable("copy", new(null, "X1"), type) : input;
        var result = new LocalVariable("result", new(null, "RESULT"), t.SystemInt32Type);
        var consumer = owner.InjectMethodContext("Echo", t.SystemInt32Type, MethodAttributes.Static | MethodAttributes.Public, t.SystemInt32Type);
        var call = new Instruction(3, OpCode.Call, consumer, result, argument) { CallArgumentLayout = CallArgumentLayout.Signature };
        method.ControlFlowGraph = new([
            shape == "overwritten" ? new(0, OpCode.Move, input, new Immediate(0)) : new(0, OpCode.Nop),
            shape is "copy" or "narrow_copy" ? new(1, OpCode.Move, argument, input) { IntegerMoveWidth = shape == "copy" ? 64 : 32 } : new(1, OpCode.Nop),
            call, new(4, OpCode.Return, result) ]);
        method.ParameterOperands = [new Register(null, shape == "floating_register" ? "V0" : "X0")];
        method.ParameterLocals = [input]; method.Locals = new[] { input, argument, result }.Distinct().ToList(); method.AnalysisWarnings = [];
        Assert.That(IntegerAggregateWordArgumentRecovery.Run(method), Is.EqualTo(expected));
        if (!expected) { Assert.That(call.Operands[2], Is.SameAs(argument)); return; }
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var harness = new AggregateExecutionHarness(_app); var echo = harness.Method(consumer);
        consumer.PutExtraData("AsmResolverMethod", echo); echo.CilMethodBody = new AsmResolver.DotNet.Code.Cil.CilMethodBody();
        echo.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ldarg_0);
        echo.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ret);
        var run = harness.Emit(method).GetMethod("Run")!; var runtimeType = run.GetParameters()[0].ParameterType;
        var random = new System.Random(3281);
        for (var n = 0; n < 512; n++)
        {
            var first = n < 4 ? new[] { 0, -1, int.MinValue, int.MaxValue }[n] : (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1);
            var second = (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1);
            var value = System.Activator.CreateInstance(runtimeType)!;
            runtimeType.GetField("first")!.SetValue(value, first); runtimeType.GetField("second")!.SetValue(value, second);
            Assert.That(run.Invoke(null, [value]), Is.EqualTo(first));
            Assert.That(runtimeType.GetField("second")!.GetValue(value), Is.EqualTo(second));
        }
    }

    [TestCase(false, true)]
    [TestCase(true, false)]
    public void KnownLowWordLayoutSuppliesTheScalarCallArgument(bool conflictingAlias, bool expected)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "VectorWord",
            _app.SystemTypes.SystemValueTypeType,
            TypeAttributes.Public | (conflictingAlias ? TypeAttributes.ExplicitLayout : TypeAttributes.SequentialLayout));
        var i4 = _app.SystemTypes.SystemInt32Type;
        if (conflictingAlias)
        {
            owner.Fields.Add(new InjectedFieldAnalysisContext("x", i4, FieldAttributes.Public, owner, 0));
            owner.Fields.Add(new InjectedFieldAnalysisContext("width", _app.SystemTypes.SystemUInt32Type,
                FieldAttributes.Public, owner, 0));
            owner.Fields.Add(new InjectedFieldAnalysisContext("y", i4, FieldAttributes.Public, owner, 4));
        }
        else
        {
            owner.InjectFieldContext("x", i4, FieldAttributes.Public);
            owner.InjectFieldContext("y", i4, FieldAttributes.Public);
        }
        var vector = new GenericInstanceTypeAnalysisContext(owner, []);
        var producer = owner.InjectMethodContext("DisplaySize", vector, MethodAttributes.Public | MethodAttributes.Static);
        var consumer = owner.InjectMethodContext("Range", i4, MethodAttributes.Public | MethodAttributes.Static, i4, i4);
        var method = owner.InjectMethodContext("Use", i4, MethodAttributes.Public | MethodAttributes.Static);
        var value = new LocalVariable("value", new Register(null, "X0"), vector);
        var result = new LocalVariable("result", new Register(null, "W0"), i4);
        var source = new Instruction(0, OpCode.Call, producer, value) { CallArgumentLayout = CallArgumentLayout.Signature };
        var call = new Instruction(1, OpCode.Call, consumer, result, new Immediate(-16), value)
            { CallArgumentLayout = CallArgumentLayout.Signature };
        method.ControlFlowGraph = new ISILControlFlowGraph([source, call, new(2, OpCode.Return, result)]);
        method.Locals = [value, result];
        method.ParameterLocals = [];
        Assert.That(IntegerAggregateWordArgumentRecovery.Run(method), Is.EqualTo(expected));
        if (!expected) { Assert.That(call.Operands[3], Is.SameAs(value)); return; }
        Assert.That(call.Operands[3], Is.TypeOf<LocalVariable>());
        Assert.That(method.ControlFlowGraph.Instructions.Any(i => i is
            { OpCode: OpCode.Move, Operands: [LocalVariable, FieldReference { Field.Name: "x" }] }), Is.True);
        Assert.That(IntegerAggregateWordArgumentRecovery.Run(method), Is.False);
    }
}
