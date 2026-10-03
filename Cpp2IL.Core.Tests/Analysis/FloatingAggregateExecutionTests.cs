using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using OpCode = Cpp2IL.Core.ISIL.OpCode;
using AField = AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes;
namespace Cpp2IL.Core.Tests.Analysis;

public class FloatingAggregateExecutionTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private GenericInstanceTypeAnalysisContext Record(params TypeAnalysisContext[] members)
    {
        var type = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Record" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < members.Length; i++) type.InjectFieldContext("Part" + i, members[i], FieldAttributes.Public);
        return new(type, []);
    }
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);

    [Test]
    public void NestedIncomingPhiIsInitializedOnAnExecutableEntryEdge()
    {
        var scalar = _app.SystemTypes.SystemDoubleType;
        var type = Record(Record(scalar, scalar), scalar);
        var owner = (InjectedTypeAnalysisContext)type.GenericType;
        var method = owner.InjectMethodContext("Flow", scalar, MethodAttributes.Static, type, _app.SystemTypes.SystemBooleanType);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "V0"), type);
        var flag = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "X0"), _app.SystemTypes.SystemBooleanType);
        var incoming = new LocalVariable("incoming", new Register(null, "V1"), scalar);
        var merged = L("merged", scalar);
        var phi = new Instruction(0, OpCode.Phi, merged, incoming, merged);
        var branch = new Instruction(1, OpCode.ConditionalJump, phi, flag);
        method.ControlFlowGraph = new ISILControlFlowGraph([phi, branch, new(2, OpCode.Return, merged)]);
        method.ParameterOperands = new Arm64CallingConventionResolver().ResolveForManaged(method).ToList();
        method.ParameterLocals = [input, flag]; method.Locals = [input, flag, incoming, merged]; method.AnalysisWarnings = [];
        var header = method.ControlFlowGraph.EntryBlock.Successors.Single();
        HfaParameterRecovery.Run(method, new Arm64CallingConventionResolver());
        var prologue = method.ControlFlowGraph.EntryBlock.Successors.Single();
        Assert.That(header.Predecessors[0], Is.SameAs(prologue));
        Assert.That(header.Predecessors[1], Is.SameAs(header));
        Assert.That(method.DominatorInfo!.Dominates(prologue, header), Is.True);
        SsaForm.Remove(method); Simplifier.Simplify(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Flow")!;
        object[] values = [1.25, -2.5, 3.75]; var index = 0;
        var argument = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType, values, ref index);
        Assert.That(run.Invoke(null, [argument, false]), Is.EqualTo(-2.5));
    }

    [TestCase(1, false, false)] [TestCase(2, false, false)] [TestCase(3, false, false)] [TestCase(4, false, false)]
    [TestCase(1, true, false)] [TestCase(2, true, false)] [TestCase(3, true, false)] [TestCase(4, true, false)]
    [TestCase(3, false, true)] [TestCase(3, true, true)]
    public void GeneratedEntryLateCallAndPackPreserveEveryMemberAndFollowingParameters(int count, bool wide, bool nested)
    {
        var scalar = wide ? _app.SystemTypes.SystemDoubleType : _app.SystemTypes.SystemSingleType;
        var type = nested ? Record(Record(scalar, scalar), scalar) : Record(Enumerable.Repeat(scalar, count).ToArray());
        var owner = (InjectedTypeAnalysisContext)type.GenericType;
        var caller = owner.InjectMethodContext("Flow", type, MethodAttributes.Public | MethodAttributes.Static, type, scalar, _app.SystemTypes.SystemBooleanType);
        var identity = owner.InjectMethodContext("Identity", type, MethodAttributes.Static, type);
        var observe = owner.InjectMethodContext("Observe", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, scalar, _app.SystemTypes.SystemBooleanType);
        var input = new LocalVariable(caller.Parameters[0].ParameterName, new Register(null, "V0"), type);
        var after = new LocalVariable(caller.Parameters[1].ParameterName, new Register(null, "V" + count), scalar);
        var flag = new LocalVariable(caller.Parameters[2].ParameterName, new Register(null, "X0"), _app.SystemTypes.SystemBooleanType);
        var incoming = Enumerable.Range(0, count).Select(i => i == 0 ? input : new LocalVariable("incoming" + i, new Register(null, "V" + i))).ToArray();
        var entry = L("entry", type); var returned = L("returned"); var result = L("result", type);
        var lanes = Enumerable.Range(0, count).Select(i => L("returnedLane" + i)).ToArray();
        var call = new Instruction(1, OpCode.Call, identity, returned, entry);
        List<Instruction> body = [new(0, OpCode.PackFloatAggregate, new List<IOperand> { entry, type }.Concat(incoming).ToList()), call];
        body.AddRange(lanes.Select((l, i) => new Instruction(i + 2, OpCode.ReadCallResult, l, call, new Immediate(i))));
        body.Add(new(10, OpCode.CallVoid, observe, after, flag));
        IOperand[] outgoing = lanes.Cast<IOperand>().ToArray(); outgoing[^1] = after;
        body.Add(new(11, OpCode.PackFloatAggregate, new List<IOperand> { result, type }.Concat(outgoing).ToList()));
        body.Add(new(12, OpCode.Return, result));
        caller.ControlFlowGraph = new ISILControlFlowGraph(body); caller.ParameterLocals = [input, after, flag];
        caller.ParameterOperands = new Arm64CallingConventionResolver().ResolveForManaged(caller).ToList();
        caller.Locals = [.. incoming, after, flag, entry, returned, result, .. lanes]; caller.AnalysisWarnings = [];
        HfaParameterRecovery.Run(caller, new Arm64CallingConventionResolver());
        Assert.That(CallResultRecovery.Run(caller), Is.True); Assert.That(CallResultRecovery.Run(caller), Is.False);
        Assert.That(HfaValueRecovery.Run(caller), Is.True); Simplifier.Simplify(caller);
        Assert.That(caller.ControlFlowGraph.Instructions.All(i => i.OpCode is not (OpCode.PackFloatAggregate or OpCode.ExtractFloatAggregate or OpCode.ReadCallResult)), Is.True);
        var harness = new AggregateExecutionHarness(_app);
        var identityDef = harness.Method(identity);
        identityDef.CilMethodBody = new(); identityDef.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); identityDef.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var observeDef = harness.Method(observe);
        var seen = new FieldDefinition("Seen", AField.Public | AField.Static, new FieldSignature(harness.Signature(scalar)));
        var seenFlag = new FieldDefinition("Flag", AField.Public | AField.Static, new FieldSignature(harness.Signature(_app.SystemTypes.SystemBooleanType)));
        harness.Owner.Fields.Add(seen); harness.Owner.Fields.Add(seenFlag);
        observeDef.CilMethodBody = new(); var oi = observeDef.CilMethodBody.Instructions;
        oi.Add(CilOpCodes.Ldarg_0); oi.Add(CilOpCodes.Stsfld, seen); oi.Add(CilOpCodes.Ldarg_1); oi.Add(CilOpCodes.Stsfld, seenFlag); oi.Add(CilOpCodes.Ret);
        var loaded = harness.Emit(caller); var run = loaded.GetMethod("Flow")!; var argumentType = run.GetParameters()[0].ParameterType;
        var random = new Random(8100 + count);
        for (var n = 0; n < 256; n++)
        {
            object Scalar() => wide ? (object)BitConverter.Int64BitsToDouble(random.NextInt64(long.MinValue, long.MaxValue))
                : BitConverter.Int32BitsToSingle(unchecked((int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1)));
            var values = Enumerable.Range(0, count).Select(_ => Scalar()).ToArray(); var tail = Scalar();
            if (n == 0) { values[0] = wide ? (object)(-0.0) : -0.0f; tail = wide ? (object)double.NaN : float.NaN; }
            var index = 0; var inputValue = AggregateExecutionHarness.Make(argumentType, values, ref index);
            var actual = run.Invoke(null, [inputValue, tail, n % 2 == 0])!;
            var expected = values.ToArray(); expected[^1] = tail;
            Assert.That(AggregateExecutionHarness.Flatten(actual).Select(AggregateExecutionHarness.Bits), Is.EqualTo(expected.Select(AggregateExecutionHarness.Bits)));
            Assert.That(AggregateExecutionHarness.Flatten(inputValue).Select(AggregateExecutionHarness.Bits), Is.EqualTo(values.Select(AggregateExecutionHarness.Bits)));
            Assert.That(AggregateExecutionHarness.Bits(loaded.GetField("Seen")!.GetValue(null)!), Is.EqualTo(AggregateExecutionHarness.Bits(tail)));
            Assert.That(loaded.GetField("Flag")!.GetValue(null), Is.EqualTo(n % 2 == 0));
        }
    }
}
