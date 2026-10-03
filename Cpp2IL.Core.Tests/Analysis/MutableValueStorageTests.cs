using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class MutableValueStorageTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [Test]
    public void ExecutedCopiesKeepIndependentStorage([Values] bool ssa, [Values] bool mutateSource,
        [Values] bool throughAddress, [Values] bool conditional)
    {
        var scalar = _app.SystemTypes.SystemInt32Type;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Value" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("First", scalar, FieldAttributes.Public);
        owner.InjectFieldContext("Second", scalar, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var method = owner.InjectMethodContext("Flow", type, MethodAttributes.Static, type, scalar, _app.SystemTypes.SystemBooleanType);
        LocalVariable Parameter(int index) => new(method.Parameters[index].ParameterName, new Register(null, "ARG" + index), method.Parameters[index].ParameterType);
        var input = Parameter(0); var value = Parameter(1); var skip = Parameter(2);
        var copy = new LocalVariable("copy", new Register(null, "COPY"), type);
        var target = mutateSource ? input : copy;
        var address = new LocalVariable("address", new Register(null, "ADDRESS"), new ByRefTypeAnalysisContext(type));
        var ret = new Instruction(5, OpCode.Return, copy);
        List<Instruction> instructions = [new(0, OpCode.Move, copy, input)];
        if (conditional) instructions.Add(new(1, OpCode.ConditionalJump, ret, skip));
        if (throughAddress) instructions.Add(new(2, OpCode.Move, address, new AddressOf(target)));
        instructions.Add(new(3, OpCode.Move, new FieldReference(GenericInstanceFieldLayout.Layout(type, 8).First().Field, throughAddress ? address : target, 0), value));
        instructions.Add(ret);
        method.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        method.Locals = [input, value, skip, copy, address]; method.ParameterLocals = [input, value, skip]; method.AnalysisWarnings = [];
        if (ssa) SsaSimplifier.Run(method);
        Simplifier.Simplify(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Flow")!;
        var inputType = run.GetParameters()[0].ParameterType; var random = new Random(240);
        for (var i = 0; i < 300; i++)
        {
            object[] values = [random.Next(int.MinValue, int.MaxValue), random.Next(int.MinValue, int.MaxValue)];
            var replacement = random.Next(int.MinValue, int.MaxValue); var index = 0;
            var original = AggregateExecutionHarness.Make(inputType, values, ref index);
            var skipWrite = i % 2 == 0;
            var actual = run.Invoke(null, [original, replacement, skipWrite])!;
            var expected = values.ToArray();
            if (!mutateSource && !(conditional && skipWrite)) expected[0] = replacement;
            Assert.That(AggregateExecutionHarness.Flatten(actual), Is.EqualTo(expected));
            Assert.That(AggregateExecutionHarness.Flatten(original), Is.EqualTo(values));
        }
    }
}
