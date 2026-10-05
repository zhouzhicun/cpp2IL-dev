using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Pipeline;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class InferenceValueGraphTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private InjectedTypeAnalysisContext Owner() => new(_app.Assemblies.First(), "ValueGraph", "Owner" + Guid.NewGuid().ToString("N"),
        _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
    private MethodAnalysisContext Flow(IEnumerable<Instruction> body)
    {
        var method = Owner().InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        method.ControlFlowGraph = new(body.ToList()); method.AnalysisWarnings = [];
        return method;
    }

    [TestCase(false)] [TestCase(true)]
    public void LongPhiChainVisitsEachReachableValueOnceRegardlessOfInstructionOrder(bool reverse)
    {
        var locals = Enumerable.Range(0, 2049).Select(i => L("v" + i)).ToArray();
        var body = Enumerable.Range(1, locals.Length - 1)
            .Select(i => new Instruction(i, OpCode.Phi, locals[i], locals[i - 1], new Immediate(0))).ToArray();
        var graph = new InferenceValueGraph(Flow(reverse ? body.Reverse() : body));
        var result = graph.ReadThroughPhis([locals[^1]]);
        Assert.That(result.Values, Is.EquivalentTo(locals));
        Assert.That(result.VisitedValues, Is.EqualTo(locals.Length));
        Assert.That(result.VisitedEdges, Is.EqualTo(locals.Length - 1));
    }

    [Test]
    public void PhiCyclesNeedExternalConsumptionAndDoNotMakeSiblingInputsNonReference()
    {
        var scalar = L("scalar"); var other = L("other"); var a = L("a"); var b = L("b");
        var graph = new InferenceValueGraph(Flow([new(0, OpCode.Phi, a, scalar, b), new(1, OpCode.Phi, b, a, other)]));
        Assert.That(graph.ReadThroughPhis([]).Values, Is.Empty);
        Assert.That(graph.ReadThroughPhis([b]).Values, Is.EquivalentTo(new[] { scalar, other, a, b }));
        var category = graph.NonReferenceClosure([scalar], []);
        Assert.That(category.Values, Is.EquivalentTo(new[] { scalar, a, b }));
        Assert.That(category.VisitedValues, Is.EqualTo(3));
    }

    [Test]
    public void ReferenceProducingBoundaryStopsRepresentationContamination()
    {
        var scalar = L("scalar"); var boxed = L("boxed"); var copy = L("copy"); var narrow = L("narrow");
        var graph = new InferenceValueGraph(Flow([
            new(0, OpCode.Move, copy, boxed), new(1, OpCode.Move, scalar, copy),
            new(2, OpCode.Move, narrow, scalar) { IntegerMoveWidth = 32 }]));
        var result = graph.NonReferenceClosure([scalar], [boxed]);
        Assert.That(result.Values, Is.EquivalentTo(new[] { scalar, copy, narrow }));
        Assert.That(result.VisitedValues, Is.EqualTo(3));
    }

    [Test]
    public void FrozenDependencyEdgesDoNotFollowLaterWorkingInstructionChanges()
    {
        var before = L("before"); var after = L("after"); var result = L("result");
        var phi = new Instruction(0, OpCode.Phi, result, before);
        var method = Flow([phi]); var graph = new InferenceValueGraph(method);
        phi.SetOperand(1, after);
        Assert.That(graph.ReadThroughPhis([result]).Values, Does.Contain(before).And.Not.Contain(after));
        Assert.That(new InferenceValueGraph(method).ReadThroughPhis([result]).Values, Does.Contain(after).And.Not.Contain(before));
    }

    [Test]
    public void NestedAddressReadsAndReadModifyWriteOperandsKeepPhiInputsLive()
    {
        var leaf = L("leaf"); var joined = L("joined"); var array = L("array"); var index = L("index");
        var method = Flow([
            new(0, OpCode.Phi, joined, leaf, new Immediate(0)),
            new(1, OpCode.Add, joined, joined, new Immediate(1)),
            new(2, OpCode.Return, new AddressOf(new ArrayAccess(array, new MemoryOperand(index))))]);
        var mutations = AnalysisMutation.Count;
        var context = InferenceContext.Build(method);
        Assert.That(context.ReadByNonPhi, Is.SupersetOf(new[] { leaf, joined, array, index }));
        Assert.That(AnalysisMutation.Count, Is.EqualTo(mutations));
    }

    [Test]
    public void ResolvedCallDoesNotMakeTrailingStaleRegistersLive()
    {
        var callee = Owner().InjectMethodContext("Use", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, _app.SystemTypes.SystemObjectType);
        var real = L("real"); var hidden = L("hidden"); var stale = L("stale"); var leaf = L("leaf");
        var call = new Instruction(1, OpCode.CallVoid, callee, real, hidden, stale);
        var method = Flow([new(0, OpCode.Phi, stale, leaf), call]);
        var context = InferenceContext.Build(method);
        Assert.That(context.ReadByNonPhi, Is.EquivalentTo(new[] { real, hidden }));
        call.CallArgumentLayout = CallArgumentLayout.NativeRegisters;
        Assert.That(InferenceContext.Build(method).ReadByNonPhi, Is.SupersetOf(new[] { real, hidden, stale, leaf }));
    }

    [Test]
    public void OneGenericCallAnchorFreezesReceiverParameterAndReturnContracts()
    {
        var owner = Owner();
        var t = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, owner);
        owner.GenericParameters.Add(t);
        var callee = owner.InjectMethodContext("Echo", t, MethodAttributes.Public, t);
        var receiver = L("receiver", new GenericInstanceTypeAnalysisContext(owner, [_app.SystemTypes.SystemStringType]));
        var call = new Instruction(0, OpCode.Call, callee, L("result"), receiver, L("argument"));
        var anchors = CallTypeAnchor.Capture([call]);
        Assert.That(anchors[call].ResultType, Is.SameAs(_app.SystemTypes.SystemStringType));
        Assert.That(anchors[call].ParameterTypes.Single(), Is.SameAs(_app.SystemTypes.SystemStringType));
        receiver.Type = new GenericInstanceTypeAnalysisContext(owner, [_app.SystemTypes.SystemInt32Type]);
        Assert.That(anchors[call].ResultType, Is.SameAs(_app.SystemTypes.SystemStringType));
        Assert.That(((GenericInstanceTypeAnalysisContext)anchors[call].ReceiverType!).GenericArguments.Single(), Is.SameAs(_app.SystemTypes.SystemStringType));
        Assert.That(CallTypeAnchor.Capture([call])[call].ResultType, Is.SameAs(_app.SystemTypes.SystemInt32Type));
        call.CallArgumentLayout = CallArgumentLayout.NativeRegisters;
        Assert.That(CallTypeAnchor.Capture([call]), Is.Empty, "Raw ABI registers are not yet a managed signature anchor.");
    }
}
