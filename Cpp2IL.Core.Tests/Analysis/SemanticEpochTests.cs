using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Pipeline;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class SemanticEpochTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);

    private (MethodAnalysisContext Method, LocalVariable Value, LocalVariable Copy, TypeAnalysisContext Concrete) Flow()
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Epoch", "Owner" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var concrete = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Epoch", "Record" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Static);
        var value = Local("value"); var copy = Local("copy");
        method.ControlFlowGraph = new([new(0, OpCode.Newobj, value, concrete), new(1, OpCode.Move, copy, value), new(2, OpCode.Return)]);
        method.Locals = [value, copy]; method.AnalysisWarnings = [];
        return (method, value, copy, concrete);
    }

    [Test]
    public void GatheringFactsDoesNotWriteBackProvisionalTypes()
    {
        var (method, value, copy, concrete) = Flow();
        var mutations = AnalysisMutation.Count;
        var solution = ReferenceTypeConstraints.Analyze(method);
        Assert.That(AnalysisMutation.Count, Is.EqualTo(mutations));
        Assert.That(value.Type, Is.Null); Assert.That(copy.Type, Is.Null);
        Assert.That(value.ReferenceTypeResolution, Is.Null); Assert.That(copy.ReferenceTypeResolution, Is.Null);
        Assert.That(solution.Commit(), Is.True);
        Assert.That(value.Type, Is.SameAs(concrete)); Assert.That(copy.Type, Is.SameAs(concrete));
        Assert.That(value.ReferenceTypeResolution!.Evidence.Any(e => e.Rule == "allocation"), Is.True);
        Assert.That(ReferenceTypeConstraints.Run(method), Is.False);
        Assert.Throws<InvalidOperationException>(() => solution.Commit());
    }

    [TestCase(false)] [TestCase(true)]
    public void ChangedInputRejectsWholeBatchWithoutPartialWrites(bool changeCopy)
    {
        var (method, value, copy, _) = Flow();
        var solution = ReferenceTypeConstraints.Analyze(method);
        (changeCopy ? copy : value).Type = _app.SystemTypes.SystemStringType;
        Assert.Throws<InvalidOperationException>(() => solution.Commit());
        Assert.That((changeCopy ? value : copy).Type, Is.Null);
        Assert.That(value.ReferenceTypeResolution, Is.Null); Assert.That(copy.ReferenceTypeResolution, Is.Null);
    }

    [Test]
    public void InitialEvidenceSurvivesWithoutVerboseHistory()
    {
        var result = Local("loaded"); var source = Local("source");
        var read = new Instruction(0, OpCode.Move, result, new MemoryOperand(source, addend: 24))
            { Address = 0x1000, MemoryAccessSize = 4, IntegerMoveWidth = 32 };
        byte[] bytes = [1, 2, 3, 4];
        var archive = new InstructionEvidenceArchive([read], bytes, recordHistory: false);
        bytes[0] = 99; read.OpCode = OpCode.Nop; read.SetOperands();
        Assert.That(archive.OriginalOf(read), Is.SameAs(archive.Original.Single()));
        Assert.That(archive.OriginalOf(read)!.MemoryWidth, Is.EqualTo(4));
        Assert.That(archive.OriginalOf(read)!.Operands[1].Offset, Is.EqualTo(24));
        Assert.That(archive.NativeBytesHex, Is.EqualTo("01020304"));
        Assert.That(archive.Retired, Is.Empty);
        Assert.That(archive.OriginalOf(new(1, OpCode.Return)), Is.Null);
    }

    [Test]
    public void OperandQueriesHaveNoModelMutationAndFindNestedDependencies()
    {
        var array = Local("array"); var index = Local("index"); var other = Local("other");
        IOperand expression = new AddressOf(new ArrayAccess(array, new MemoryOperand(index, other, 8, 4)));
        var mutations = AnalysisMutation.Count;
        Assert.That(OperandLocals.Read(expression), Is.EquivalentTo(new[] { array, index, other }));
        Assert.That(AnalysisMutation.Count, Is.EqualTo(mutations));
    }

    [Test]
    public void CilEmissionPreservesSemanticBranchBindingsAndExecutesBothPaths()
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Epoch", "Branches" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, t.SystemBooleanType);
        var choose = new Register(null, "X0"); var result = new Register(null, "X8");
        var yes = new Instruction(3, OpCode.Move, result, new Immediate(23));
        var ret = new Instruction(4, OpCode.Return, result);
        method.ControlFlowGraph = new([new(0, OpCode.ConditionalJump, yes, choose), new(1, OpCode.Move, result, new Immediate(17)), new(2, OpCode.Jump, ret), yes, ret]);
        method.ParameterOperands = [choose]; method.AnalysisWarnings = [];
        method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method); LocalVariables.ResolveTypesAndFields(method);
        SsaForm.Remove(method); CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
        var branches = method.ControlFlowGraph.Instructions.Where(i => i.OpCode is OpCode.Jump or OpCode.ConditionalJump)
            .Select(i => (Instruction: i, Target: i.Operands[0])).ToArray();
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        foreach (var (instruction, target) in branches) Assert.That(instruction.Operands[0], Is.SameAs(target));
        Assert.That(run.Invoke(null, [false]), Is.EqualTo(17));
        Assert.That(run.Invoke(null, [true]), Is.EqualTo(23));
    }
}
