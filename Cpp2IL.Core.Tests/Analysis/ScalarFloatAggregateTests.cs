using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ScalarFloatAggregateTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private GenericInstanceTypeAnalysisContext Record(params TypeAnalysisContext[] fields)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "R" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        foreach (var field in fields) owner.InjectFieldContext("Member" + owner.Fields.Count, field, FieldAttributes.Public);
        return new GenericInstanceTypeAnalysisContext(owner, []);
    }

    [TestCase(false, false)] [TestCase(true, false)] [TestCase(false, true)] [TestCase(true, true)]
    public void ScalarUseReadsTheSnapshotLeafAndWholeUseKeepsTheRecord(bool wide, bool nested)
    {
        var (method, read, scalarCall, wholeCall, captured) = Scenario(wide, nested);
        var originalSource = read.Operands[1];
        Assert.That(ScalarFloatAggregateRecovery.Run(method), Is.True);
        Assert.That(scalarCall.Operands[1], Is.TypeOf<FieldReference>());
        var leaf = (FieldReference)scalarCall.Operands[1];
        Assert.That(leaf.Field.FieldType.FullName, Is.EqualTo(wide ? "System.Double" : "System.Single"));
        if (!nested) Assert.That(leaf.Local, Is.SameAs(captured));
        else Assert.That(method.ControlFlowGraph!.Instructions.Any(i => i.Operands.Any(o =>
            o is AddressOf { Target: FieldReference f } && ReferenceEquals(f.Local, captured))), Is.True);
        Assert.That(wholeCall.Operands[1], Is.SameAs(captured));
        Assert.That(read.Operands[1], Is.SameAs(originalSource));
        Assert.That(ScalarFloatAggregateRecovery.Run(method), Is.False);
    }

    [TestCase("wrong-scalar")] [TestCase("wide-read")] [TestCase("integer-read")]
    [TestCase("ordered")] [TestCase("no-native-evidence")] [TestCase("mutable")]
    [TestCase("multiple-fields")] [TestCase("raw-call")] [TestCase("different-field-type")]
    public void IncompleteOrConflictingEvidenceDoesNotProject(string change)
    {
        var (method, read, call, _, captured) = Scenario(true, false, change == "multiple-fields");
        switch (change)
        {
            case "wrong-scalar":
                ((MethodAnalysisContext)call.Operands[0]).Parameters[0].OverrideParameterType = _app.SystemTypes.SystemSingleType;
                break;
            case "wide-read": read.MemoryAccessSize = 16; read.NativeMemoryAccess = new(16,128,false,true,false); break;
            case "integer-read": read.NativeMemoryAccess = new(8,64,false,false,false); break;
            case "ordered": read.NativeMemoryAccess = new(8,64,false,true,true); break;
            case "no-native-evidence": read.NativeMemoryAccess = null; break;
            case "mutable":
                method.ControlFlowGraph!.Blocks.First(b => b.Instructions.Contains(read)).Instructions.Insert(1,
                    new(-1, OpCode.Move, new LocalVariable("address", new Register(null,"ADDR")), new AddressOf(captured)));
                break;
            case "raw-call": call.CallArgumentLayout = CallArgumentLayout.NativeRegisters; break;
            case "different-field-type": captured.Type = Record(_app.SystemTypes.SystemDoubleType); break;
        }
        Assert.That(ScalarFloatAggregateRecovery.Run(method), Is.False);
        Assert.That(call.Operands[1], Is.SameAs(captured));
    }

    [TestCase(false)] [TestCase(true)]
    public void ScalarFrameStoreProjectsTheCapturedValueBeforeTakingItsAddress(bool integerStore)
    {
        var (method, _, call, _, captured) = Scenario(true, false);
        var frame = new LocalVariable("frame", new Register(null,"stack_-28"), _app.SystemTypes.SystemDoubleType);
        var store = new Instruction(20, OpCode.Move, frame, captured)
            { MemoryAccessSize = 8, NativeMemoryAccess = new(8,64,false,!integerStore,false) };
        var block = method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(call));
        block.Instructions.Insert(block.Instructions.IndexOf(call), store);
        Assert.That(ScalarFloatAggregateRecovery.Run(method), Is.True); // the independent scalar call also projects
        Assert.That(store.Operands[1] is FieldReference, Is.EqualTo(!integerStore));
        Assert.That(store.Operands[0], Is.SameAs(frame));
    }

    [Test]
    public void FloatingRegisterTruncationCannotProveAWholeDoubleSnapshot()
    {
        var (method, _, call, _, captured) = Scenario(true, false);
        var truncated = new LocalVariable("truncated", new Register(null,"V0",2), captured.Type);
        var move = new Instruction(20, OpCode.Move, truncated, captured) { FloatingMoveWidth = 32 };
        var block = method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(call));
        block.Instructions.Insert(block.Instructions.IndexOf(call), move);
        call.SetOperand(1,truncated);
        Assert.That(ScalarFloatAggregateRecovery.Run(method), Is.False);
        Assert.That(call.Operands[1], Is.SameAs(truncated));
    }

    private (MethodAnalysisContext, Instruction, Instruction, Instruction, LocalVariable) Scenario(bool wide, bool nested, bool multiple = false)
    {
        var scalar = wide ? _app.SystemTypes.SystemDoubleType : _app.SystemTypes.SystemSingleType;
        TypeAnalysisContext type = multiple ? Record(scalar, scalar) : Record(scalar);
        if (nested) type = Record(type);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Host" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var field = owner.InjectFieldContext("State", type, FieldAttributes.Public);
        var method = owner.InjectMethodContext("Read", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, owner);
        var scalarMethod = owner.InjectMethodContext("Scalar", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, scalar);
        var wholeMethod = owner.InjectMethodContext("Whole", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, type);
        var mutateSource = owner.InjectMethodContext("MutateSource", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, owner);
        var instance = new LocalVariable("owner", new Register(null,"X0"), owner);
        var captured = new LocalVariable("capture", new Register(null,"V8",1), type);
        var width = wide ? 8 : 4;
        var read = new Instruction(0, OpCode.Move, captured, new FieldReference(field, instance, 16))
            { Address = 0x1000, MemoryAccessSize = width, NativeMemoryAccess = new(width,width*8,false,true,false) };
        var mutation = new Instruction(1, OpCode.CallVoid, mutateSource, instance) { CallArgumentLayout = CallArgumentLayout.Signature };
        var scalarCall = new Instruction(2, OpCode.CallVoid, scalarMethod, captured) { CallArgumentLayout = CallArgumentLayout.Signature };
        var wholeCall = new Instruction(3, OpCode.CallVoid, wholeMethod, captured) { CallArgumentLayout = CallArgumentLayout.Signature };
        method.ControlFlowGraph = new ISILControlFlowGraph([read,mutation,scalarCall,wholeCall,new(4,OpCode.Return)]);
        method.Locals = [instance,captured]; method.ParameterLocals = [instance];
        return (method,read,scalarCall,wholeCall,captured);
    }
}
