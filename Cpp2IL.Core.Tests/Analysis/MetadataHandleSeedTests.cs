using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Pipeline;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class MetadataHandleSeedTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private TypeAnalysisContext FieldHandle => _app.SystemTypes.SystemObjectType.DeclaringAssembly.GetTypeByFullName("System.RuntimeFieldHandle")!;
    private InjectedTypeAnalysisContext Owner() => new(_app.Assemblies.First(), "HandleSeeds", "Owner" + Guid.NewGuid().ToString("N"),
        _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private RuntimeFieldInfoAnalysisContext Field(InjectedTypeAnalysisContext owner, string name) =>
        new(owner.InjectFieldContext(name, _app.SystemTypes.SystemInt32Type, FieldAttributes.Public | FieldAttributes.Static), owner.DeclaringAssembly);
    private MethodAnalysisContext Flow(params Instruction[] body)
    {
        var method = Owner().InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        method.ControlFlowGraph = new(body.ToList()); method.AnalysisWarnings = [];
        method.Locals = body.SelectMany(i => i.Operands).OfType<LocalVariable>().Distinct().ToList();
        return method;
    }

    [TestCase(false)] [TestCase(true)]
    public void AllConsumerContractsCanProjectFieldTokensWithoutChoosingOneMember(bool reverse)
    {
        var owner = Owner(); var a = Field(owner, "A"); var b = Field(owner, "B"); var value = L("token", a);
        var use = owner.InjectMethodContext("Consume", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, FieldHandle);
        var method = Flow(new(0, OpCode.Move, value, reverse ? b : a), new(1, OpCode.Move, value, reverse ? a : b),
            new(2, OpCode.CallVoid, use, value), new(3, OpCode.Return));
        MetadataHandleSeeds.Run(method);
        Assert.That(value.Type, Is.SameAs(FieldHandle));
        var mutations = AnalysisMutation.Count;
        MetadataHandleSeeds.Run(method);
        Assert.That(AnalysisMutation.Count, Is.EqualTo(mutations));
        Assert.That(method.ControlFlowGraph!.Instructions.First().Operands[1], Is.SameAs(reverse ? b : a));
    }

    [Test]
    public void AnyNativeMemoryConsumerPreventsManagedTokenProjection()
    {
        var owner = Owner(); var a = Field(owner, "A"); var b = Field(owner, "B"); var value = L("token", a);
        var use = owner.InjectMethodContext("Consume", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, FieldHandle);
        var method = Flow(new(0, OpCode.Move, value, a), new(1, OpCode.Move, value, b),
            new(2, OpCode.CallVoid, use, value), new(3, OpCode.Move, L("raw"), new MemoryOperand(value, addend: 8)), new(4, OpCode.Return));
        MetadataHandleSeeds.Run(method);
        Assert.That(value.Type, Is.SameAs(_app.SystemTypes.SystemIntPtrType));
        var mutations = AnalysisMutation.Count; MetadataHandleSeeds.Run(method);
        Assert.That(AnalysisMutation.Count, Is.EqualTo(mutations));
    }

    [Test]
    public void UnknownDefinitionsCannotBeOverwrittenByOneKnownMetadataAssignment()
    {
        var owner = Owner(); var value = L("mixed", _app.SystemTypes.SystemObjectType);
        var method = Flow(new(0, OpCode.Move, value, Field(owner, "A")), new(1, OpCode.Move, value, L("unknown")), new(2, OpCode.Return));
        MetadataHandleSeeds.Run(method);
        Assert.That(value.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
    }

    [TestCase(false)] [TestCase(true)]
    public void DifferentMethodConstantsJoinAsStorageNotAnArbitraryTarget(bool includeNull)
    {
        var owner = Owner(); var a = owner.InjectMethodContext("A", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var b = owner.InjectMethodContext("B", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var value = L("info");
        var method = Flow(new(0, OpCode.Move, value, new RuntimeMethodInfoAnalysisContext(a, owner.DeclaringAssembly)),
            new(1, OpCode.Move, value, includeNull ? new Immediate(0) : new RuntimeMethodInfoAnalysisContext(b, owner.DeclaringAssembly)), new(2, OpCode.Return));
        MetadataHandleSeeds.Run(method);
        Assert.That(value.Type, Is.SameAs(_app.SystemTypes.SystemIntPtrType));
        var mutations = AnalysisMutation.Count; MetadataHandleSeeds.Run(method);
        Assert.That(AnalysisMutation.Count, Is.EqualTo(mutations));
    }

    [Test]
    public void BothBranchesEmitTheirOwnRealClrFieldToken()
    {
        var owner = Owner(); var a = Field(owner, "A"); var b = Field(owner, "B");
        var method = owner.InjectMethodContext("Select", FieldHandle, MethodAttributes.Public | MethodAttributes.Static, _app.SystemTypes.SystemBooleanType);
        var choose = L("choose", _app.SystemTypes.SystemBooleanType); choose.ParameterIndex = 0;
        var value = L("token", a);
        var yes = new Instruction(3, OpCode.Move, value, b); var ret = new Instruction(4, OpCode.Return, value);
        method.ControlFlowGraph = new([new(0, OpCode.ConditionalJump, yes, choose), new(1, OpCode.Move, value, a), new(2, OpCode.Jump, ret), yes, ret]);
        method.Locals = [choose, value]; method.ParameterLocals = [choose]; method.AnalysisWarnings = [];
        MetadataHandleSeeds.Run(method);
        Assert.That(value.Type, Is.SameAs(FieldHandle));
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Select")!;
        var noHandle = (RuntimeFieldHandle)run.Invoke(null, [false])!;
        var yesHandle = (RuntimeFieldHandle)run.Invoke(null, [true])!;
        Assert.That(FieldInfo.GetFieldFromHandle(noHandle).Name, Is.EqualTo("A"));
        Assert.That(FieldInfo.GetFieldFromHandle(yesHandle).Name, Is.EqualTo("B"));
    }
}
