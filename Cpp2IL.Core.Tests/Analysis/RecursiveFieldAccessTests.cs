using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class RecursiveFieldAccessTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private GenericInstanceTypeAnalysisContext Record(bool value, params TypeAnalysisContext[] members)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Record" + Guid.NewGuid().ToString("N"),
            value ? _app.SystemTypes.SystemValueTypeType : _app.SystemTypes.SystemObjectType,
            TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < members.Length; i++) owner.InjectFieldContext("Member" + i, members[i], FieldAttributes.Public);
        return new GenericInstanceTypeAnalysisContext(owner, []);
    }

    [TestCase(4, false, false)] [TestCase(4, true, false)]
    [TestCase(8, false, true)] [TestCase(8, true, true)]
    [TestCase(16, false, false)] [TestCase(16, true, false)]
    public void ReferenceFieldRequiresACompletePointerTransfer(int width, bool write, bool expected)
    {
        var type = Record(false, _app.SystemTypes.SystemObjectType);
        var method = ((InjectedTypeAnalysisContext)type.GenericType).InjectMethodContext("Transfer", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var owner = new LocalVariable("owner", new Register(null, "OWNER"), type);
        var value = new LocalVariable("value", new Register(null, "VALUE"), _app.SystemTypes.SystemObjectType);
        var memory = new MemoryOperand(owner, null, 16, 0);
        var access = new Instruction(0, OpCode.Move, write ? memory : value, write ? value : memory)
            { MemoryAccessSize = width, NativeMemoryAccess = new(width, width == 4 ? 32 : 64, false, false, false) };
        method.ControlFlowGraph = new([access, new(1, OpCode.Return)]); method.Locals = [owner, value]; method.AnalysisWarnings = [];
        Assert.That(MetadataResolver.ResolveFieldOffsets(method), Is.EqualTo(expected));
        Assert.That(access.Operands[write ? 0 : 1], expected ? Is.TypeOf<FieldReference>() : Is.TypeOf<MemoryOperand>());
    }

    [Test]
    public void OpenGenericFieldTransferUsesTheProvenReferenceConstraint(
        [Values("class", "base_class", "unconstrained")] string constraint,
        [Values(4, 8, 16)] int width, [Values(false, true)] bool write)
    {
        var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent",
            "ReferenceHolder" + Guid.NewGuid().ToString("N"), _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR,
            constraint == "class" ? GenericParameterAttributes.ReferenceTypeConstraint : GenericParameterAttributes.None, definition);
        if (constraint == "base_class") parameter.ConstraintTypes.Add(Record(false, _app.SystemTypes.SystemInt32Type));
        definition.GenericParameters.Add(parameter);
        definition.InjectFieldContext("Value", parameter, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(definition, [parameter]);
        var layout = TypeMemoryLayoutIndex.GetOrCreate(_app).GetLayout(type).InstanceFields.Single();
        Assert.That(layout.Size, constraint == "unconstrained" ? Is.Null : Is.EqualTo(8));
        var method = definition.InjectMethodContext("Transfer", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var owner = new LocalVariable("owner", new Register(null, "OWNER"), type);
        var value = new LocalVariable("value", new Register(null, "VALUE"), parameter);
        var access = new Instruction(0, OpCode.Move,
            write ? new MemoryOperand(owner, null, 16, 0) : value,
            write ? value : new MemoryOperand(owner, null, 16, 0))
            { MemoryAccessSize = width, NativeMemoryAccess = new(width, width == 4 ? 32 : 64, false, false, false) };
        method.ControlFlowGraph = new([access, new(1, OpCode.Return)]);
        method.Locals = [owner, value]; method.AnalysisWarnings = [];
        var expected = constraint != "unconstrained" && width == 8;
        Assert.That(MetadataResolver.ResolveFieldOffsets(method), Is.EqualTo(expected));
        var resolved = access.Operands[write ? 0 : 1];
        Assert.That(resolved, expected ? Is.TypeOf<FieldReference>() : Is.TypeOf<MemoryOperand>());
        if (resolved is FieldReference field) Assert.That(field.Field.FieldType, Is.SameAs(parameter));
    }

    [TestCase(1, false, false)] [TestCase(2, false, false)] [TestCase(4, false, false)] [TestCase(6, false, false)]
    [TestCase(1, true, false)] [TestCase(2, true, false)] [TestCase(4, true, false)] [TestCase(6, true, false)]
    [TestCase(1, false, true)] [TestCase(2, false, true)] [TestCase(4, false, true)] [TestCase(6, false, true)]
    [TestCase(1, true, true)] [TestCase(2, true, true)] [TestCase(4, true, true)] [TestCase(6, true, true)]
    public void GeneratedReadsAndWritesPreserveEveryNestedNeighbor(int depth, bool floating, bool write)
    {
        var scalar = floating ? _app.SystemTypes.SystemSingleType : _app.SystemTypes.SystemInt32Type;
        var nested = Record(true, scalar, scalar, scalar);
        for (var i = 1; i < depth; i++) nested = Record(true, scalar, nested);
        var type = Record(false, scalar, nested);
        var owner = (InjectedTypeAnalysisContext)type.GenericType;
        var method = owner.InjectMethodContext("Flow", write ? type : scalar, MethodAttributes.Static, type, scalar);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "INPUT"), type);
        var value = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "VALUE"), scalar);
        var result = new LocalVariable("result", new Register(null, "RESULT"), scalar);
        // Header, class prefix, each nested prefix, then the third scalar. Independent of the layout helper.
        var memory = new MemoryOperand(input, null, 16 + 4 * depth + 8, 0);
        var access = new Instruction(0, OpCode.Move, write ? memory : result, write ? value : memory)
            { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, floating, false) };
        method.ControlFlowGraph = new ISILControlFlowGraph([access, new(1, OpCode.Return, write ? input : result)]);
        method.ParameterLocals = [input, value]; method.Locals = [input, value, result]; method.AnalysisWarnings = [];
        Assert.That(MetadataResolver.ResolveFieldOffsets(method), Is.True);
        Assert.That(access.Operands[write ? 0 : 1], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)access.Operands[write ? 0 : 1]).Field.Name, Is.EqualTo("Member2"));
        Assert.That(MetadataResolver.ResolveFieldOffsets(method), Is.False);
        method.Locals.AddRange(method.ControlFlowGraph.Instructions.Select(i => i.Destination).OfType<LocalVariable>().Where(l => !method.Locals.Contains(l)));
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Flow")!;
        var random = new Random(323 + depth);
        int[] edges = [0, -1, int.MinValue, int.MaxValue, 0x7FC00001, 0x7F800000, 1];
        object Number(int bits) => floating ? (object)BitConverter.Int32BitsToSingle(bits) : bits;
        for (var trial = 0; trial < 1000; trial++)
        {
            var leaves = Enumerable.Range(0, depth + 3).Select(i => Number((int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1))).ToArray();
            var expected = leaves.ToArray(); var at = 0;
            var argument = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType, leaves, ref at);
            var supplied = Number(trial % 2 == 0 ? edges[trial % edges.Length] : (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1));
            var actual = run.Invoke(null, [argument, supplied]);
            if (write) { expected[^1] = supplied; Assert.That(actual, Is.SameAs(argument)); }
            else Assert.That(AggregateExecutionHarness.Bits(actual!), Is.EqualTo(AggregateExecutionHarness.Bits(expected[^1])));
            Assert.That(AggregateExecutionHarness.Flatten(argument).Select(AggregateExecutionHarness.Bits),
                Is.EqualTo(expected.Select(AggregateExecutionHarness.Bits)));
        }
        Assert.That(() => run.Invoke(null, [null, Number(0)]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
    }

    [TestCase("unknown_width")] [TestCase("crossing")] [TestCase("interior")] [TestCase("ordered")]
    [TestCase("descriptor_mismatch")] [TestCase("negative")] [TestCase("outside")] [TestCase("explicit")]
    public void IncompleteOrAmbiguousNativeEvidenceKeepsTheMemoryOperand(string kind)
    {
        var scalar = _app.SystemTypes.SystemInt32Type;
        var inner = Record(true, scalar, scalar, scalar);
        if (kind == "explicit") inner.OverrideAttributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout;
        var type = Record(false, scalar, Record(true, scalar, inner));
        var width = kind == "unknown_width" ? 0 : kind == "crossing" ? 8 : kind == "interior" ? 1 : 4;
        var offset = kind == "negative" ? -1 : kind == "outside" ? 36 : kind == "interior" ? 33 : 32;
        var input = new LocalVariable("input", new Register(null, "INPUT"), type);
        var memory = new MemoryOperand(input, null, offset, 0);
        var instruction = new Instruction(0, OpCode.Move, memory, new Immediate(7))
            { MemoryAccessSize = width, NativeMemoryAccess = new(kind == "descriptor_mismatch" ? 8 : width, 32, false, false, kind == "ordered") };
        var insertions = new List<(Instruction Before, Instruction Inserted)>();
        Assert.That(RecursiveFieldAccess.Resolve(type, input, offset, instruction, 8, insertions), Is.Null);
        Assert.That(insertions, Is.Empty);
        Assert.That(instruction.Operands[0], Is.EqualTo(memory));
    }
}
