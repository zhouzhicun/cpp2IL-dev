using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class TypeTestResultTests
{
    private ApplicationAnalysisContext _app = null!;

    [OneTimeSetUp]
    public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private MethodAnalysisContext Method()
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "TypeTests", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        return owner.InjectMethodContext("Test", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void BoxedProducerStaysReferenceAcrossGenericConsumerCopies(bool box)
    {
        var method = Method();
        var target = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR,
            GenericParameterAttributes.None, method);
        var subject = new LocalVariable("subject", new Register(null, "subject"), _app.SystemTypes.SystemObjectType);
        var result = new LocalVariable("result", new Register(null, "result"), _app.SystemTypes.SystemObjectType);
        var intermediate = new LocalVariable("intermediate", new Register(null, "intermediate"), _app.SystemTypes.SystemStringType);
        var generic = new LocalVariable("generic", new Register(null, "generic"), target);
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, box ? OpCode.Box : OpCode.IsInst, result, target, subject),
            new(1, OpCode.Move, intermediate, result),
            new(2, OpCode.Move, generic, intermediate), new(3, OpCode.Return)]);
        method.Locals = [subject, result, intermediate, generic];
        ReferenceTypeConstraints.Run(method);
        TypeInference.RunOnce(method);
        Assert.That(result.Type, Is.SameAs(_app.SystemTypes.SystemObjectType));
        Assert.That(generic.Type, Is.SameAs(target));
        Assert.That(ReferenceTypeConstraints.Run(method) | TypeInference.RunOnce(method), Is.False,
            "producer and consumer rules must settle instead of overwriting each other each round");
    }

    [TestCase("System.Single")]
    [TestCase("System.Double")]
    [TestCase("System.Int32")]
    [TestCase("System.Int64")]
    [TestCase("System.Decimal")]
    [TestCase("System.Boolean")]
    [TestCase("System.String")]
    public void ExactClassComparisonProducesReferenceNullTest(string typeName)
    {
        var method = Method();
        var target = _app.AllTypes.First(t => t.FullName == typeName);
        var subject = new LocalVariable("obj", new Register(null, "X19"), _app.SystemTypes.SystemObjectType);
        var condition = new LocalVariable("condition", new Register(null, "ZF"), _app.SystemTypes.SystemBooleanType);
        var equal = new Instruction(0, OpCode.CheckEqual, condition, new MemoryOperand(subject, null, 0, 0), target);
        var success = new Instruction(3, OpCode.Return);
        method.ControlFlowGraph = new ISILControlFlowGraph([equal, new(1, OpCode.ConditionalJump, success, condition), new(2, OpCode.Return), success]);

        TypeHierarchyCheckRecovery.Run(method);
        var isInst = method.ControlFlowGraph.Instructions.Single(i => i.OpCode == OpCode.IsInst);
        var result = (LocalVariable)isInst.Operands[0];
        Assert.That(result.Type?.FullName, Is.EqualTo(target.IsValueType ? "System.Object" : typeName));
        Assert.That(isInst.Operands[1], Is.SameAs(target), "the boxed target remains on the type test");
        TypeInference.Run(method);
        Assert.That(equal.Operands[2], Is.EqualTo(Imm(0)), "the object null test must not become a floating zero test");
        Assert.That(equal.OpCode, Is.EqualTo(OpCode.CheckNotEqual));
    }

    [TestCase("System.Single")]
    [TestCase("System.Int32")]
    [TestCase("System.Decimal")]
    [TestCase("System.String")]
    public void InfersUntypedIsInstResultWithoutChangingUnbox(string typeName)
    {
        var method = Method();
        var target = _app.AllTypes.First(t => t.FullName == typeName);
        var subject = new LocalVariable("obj", new Register(null, "X19"), _app.SystemTypes.SystemObjectType);
        var result = new LocalVariable("isInstance", new Register(null, "X0"));
        var unboxed = new LocalVariable("unboxed", new Register(null, "X1"), target);
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, OpCode.IsInst, result, target, subject),
            new(1, OpCode.Unbox, unboxed, target, subject),
            new(2, OpCode.Return, result)]);
        TypeInference.Run(method);
        Assert.That(result.Type?.FullName, Is.EqualTo(target.IsValueType ? "System.Object" : typeName));
        Assert.That(unboxed.Type, Is.SameAs(target));
    }
}
