using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeFieldMappingTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase(false)] [TestCase(true)]
    public void NarrowByteCopyFromPackedArgumentPreservesAllOtherBytes(bool lateType)
    {
        var t = _app.SystemTypes;
        var packed = new TypeAnalysisContext(t.SystemUInt32Type.Definition!, t.SystemUInt32Type.DeclaringAssembly)
        { OverrideName = "Packed" + Guid.NewGuid().ToString("N"), OverrideNamespace = "Independent",
          OverrideAttributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout, OverrideBaseType = t.SystemValueTypeType };
        packed.Fields.Clear(); packed.Methods.Clear();
        packed.Fields.Add(new MetadataLayoutTestField("Word", t.SystemUInt32Type, FieldAttributes.Public, packed, 0));
        for (var i = 0; i < 4; i++) packed.Fields.Add(new MetadataLayoutTestField("Part" + i, t.SystemByteType, FieldAttributes.Public, packed, i));
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Holder" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var field = owner.InjectFieldContext("Value", packed, FieldAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, owner, packed);
        var p = method.Parameters.Select((a, i) => new LocalVariable(a.ParameterName, new(null, "P" + i), a.ParameterType) { ParameterIndex = i }).ToArray();
        var aggregate = new FieldReference(field, p[0], 16);
        var store = new Instruction(0, OpCode.Move, aggregate, p[1])
        { MemoryAccessSize = 1, NativeMemoryAccess = new(1, 32, false, false, false) };
        if (lateType) p[1].Type = null;
        var inserted = new System.Collections.Generic.List<(Instruction Before, Instruction Inserted)>();
        var leaf = NarrowAggregateFieldAccess.Resolve(aggregate, 1, 8, store, inserted);
        Assert.That(leaf!.Field.Name, Is.EqualTo("Part0"));
        if (!lateType) Assert.That(store.Operands[1], Is.TypeOf<FieldReference>());
        store.SetOperand(0, leaf);
        method.ControlFlowGraph = new([..inserted.Select(i => i.Inserted), store, new(1, OpCode.Return)]);
        method.ParameterLocals = [..p]; method.Locals = [..p, ..inserted.Select(i => (LocalVariable)i.Inserted.Destination!)]; method.AnalysisWarnings = [];
        if (lateType)
        {
            p[1].Type = packed;
            Assert.That(PackedIntegerOperandRecovery.Run(method), Is.True);
            Assert.That(PackedIntegerOperandRecovery.Run(method), Is.False);
        }
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var holder = Activator.CreateInstance(run.GetParameters()[0].ParameterType)!;
        var member = holder.GetType().GetField("Value")!;
        foreach (var bits in new[] { 0u, uint.MaxValue, 0xFFEEDDCCu, 0x12345678u })
        {
            var destination = Activator.CreateInstance(member.FieldType)!;
            var source = Activator.CreateInstance(run.GetParameters()[1].ParameterType)!;
            member.FieldType.GetField("Word")!.SetValue(destination, 0x91827364u);
            source.GetType().GetField("Word")!.SetValue(source, bits); member.SetValue(holder, destination);
            run.Invoke(null, [holder, source]);
            Assert.That(member.FieldType.GetField("Word")!.GetValue(member.GetValue(holder)), Is.EqualTo(0x91827300u | (bits & 255)));
            Assert.That(source.GetType().GetField("Word")!.GetValue(source), Is.EqualTo(bits));
        }
    }

    [TestCase(false, false)] [TestCase(false, true)] [TestCase(true, false)]
    [TestCase(false, false, true)] [TestCase(false, true, true)]
    public void NarrowExplicitFieldAliasesKeepBothStorageWords(bool ambiguous, bool write, bool aggregateType = false)
    {
        var t = _app.SystemTypes;
        var pair = new TypeAnalysisContext(t.SystemInt64Type.Definition!, t.SystemInt64Type.DeclaringAssembly)
        { OverrideName = "Aliases" + Guid.NewGuid().ToString("N"), OverrideNamespace = "Independent",
          OverrideAttributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout, OverrideBaseType = t.SystemValueTypeType };
        pair.Fields.Clear(); pair.Methods.Clear();
        pair.Fields.Add(new MetadataLayoutTestField("First", t.SystemInt32Type, FieldAttributes.Public, pair, 0));
        pair.Fields.Add(new MetadataLayoutTestField("Alias", ambiguous ? t.SystemSingleType : t.SystemInt32Type, FieldAttributes.Public, pair, 0));
        pair.Fields.Add(new MetadataLayoutTestField("Second", t.SystemInt32Type, FieldAttributes.Public, pair, 4));
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Holder" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var field = owner.InjectFieldContext("Value", pair, FieldAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, owner,
            write && aggregateType ? pair : t.SystemInt32Type);
        var p = method.Parameters.Select((a, i) => new LocalVariable(a.ParameterName, new(null, "P" + i), a.ParameterType) { ParameterIndex = i }).ToArray();
        var result = new LocalVariable("result", new(null, "R"), aggregateType ? pair : t.SystemInt32Type);
        var aggregate = new FieldReference(field, p[0], 16);
        var access = new Instruction(0, OpCode.Move, write ? aggregate : result, write ? p[1] : aggregate)
        { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) };
        var inserted = new System.Collections.Generic.List<(Instruction Before, Instruction Inserted)>();
        var leaf = NarrowAggregateFieldAccess.Resolve(aggregate, 4, 8, access, inserted);
        Assert.That(leaf != null, Is.EqualTo(!ambiguous));
        if (ambiguous) { Assert.That(inserted, Is.Empty); return; }
        access.SetOperand(write ? 0 : 1, leaf!);
        method.ControlFlowGraph = new([..inserted.Select(i => i.Inserted), access, new(1, OpCode.Return, write ? new Immediate(7) : result)]);
        method.ParameterLocals = [..p]; method.Locals = [..p, result, ..inserted.Select(i => (LocalVariable)i.Inserted.Destination!)]; method.AnalysisWarnings = [];
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var holder = Activator.CreateInstance(run.GetParameters()[0].ParameterType)!;
        var member = holder.GetType().GetField("Value")!; var value = Activator.CreateInstance(member.FieldType)!;
        member.FieldType.GetField("First")!.SetValue(value, -17); member.FieldType.GetField("Second")!.SetValue(value, 123456);
        member.SetValue(holder, value);
        object supplied = int.MinValue;
        if (write && aggregateType)
        {
            supplied = Activator.CreateInstance(run.GetParameters()[1].ParameterType)!;
            supplied.GetType().GetField("First")!.SetValue(supplied, int.MinValue);
            supplied.GetType().GetField("Second")!.SetValue(supplied, -123);
        }
        Assert.That(run.Invoke(null, [holder, supplied]), Is.EqualTo(write ? 7 : -17));
        var after = member.GetValue(holder)!;
        Assert.That(member.FieldType.GetField("First")!.GetValue(after), Is.EqualTo(write ? int.MinValue : -17));
        Assert.That(member.FieldType.GetField("Alias")!.GetValue(after), Is.EqualTo(write ? int.MinValue : -17));
        Assert.That(member.FieldType.GetField("Second")!.GetValue(after), Is.EqualTo(123456));
    }

    [TestCase("valid")] [TestCase("lane-only")] [TestCase("nonzero-padding")] [TestCase("partial-field")]
    [TestCase("outside-element")] [TestCase("ordered")] [TestCase("missing-evidence")]
    public void ReferenceAndZeroPaddingLanesInitializeArrayFieldsWithoutReplacingTheElement(string evidence)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Record" + Guid.NewGuid().ToString("N"), t.SystemValueTypeType,
            TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("Text", t.SystemStringType, FieldAttributes.Public);
        owner.InjectFieldContext("Count", t.SystemInt32Type, FieldAttributes.Public);
        var record = new GenericInstanceTypeAnalysisContext(owner, []); var arrayType = new SzArrayTypeAnalysisContext(record);
        var method = owner.InjectMethodContext("Run", arrayType, MethodAttributes.Public | MethodAttributes.Static, arrayType);
        var array = new LocalVariable(method.Parameters[0].ParameterName, new(null, "P"), arrayType) { ParameterIndex = 0 };
        var length = new LocalVariable("length", new(null, "L"), t.SystemInt32Type);
        var flag = new LocalVariable("flag", new(null, "F"), t.SystemBooleanType);
        var reference = new Instruction(3, OpCode.Move, new MemoryOperand(array, null, 48, 0), new StringLiteral("retained"))
        { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, false), NativeMemoryLane = new(16, 0, 8, false) };
        var offset = evidence == "partial-field" ? 58 : evidence == "outside-element" ? 60 : 56;
        var zero = new Instruction(4, OpCode.Move, new MemoryOperand(array, null, offset, 0), new Immediate(evidence == "nonzero-padding" ? 7 : 0))
        { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, evidence == "ordered"), NativeMemoryLane = new(16, 8, 8, evidence == "ordered") };
        if (evidence is "lane-only" or "missing-evidence") zero.NativeMemoryAccess = null;
        if (evidence == "missing-evidence") zero.NativeMemoryLane = null;
        var ret = new Instruction(5, OpCode.Return, array);
        method.ControlFlowGraph = new([
            new(0, OpCode.Move, length, new ArrayLength(array)),
            new(1, OpCode.CheckLessOrEqualUnsigned, flag, length, new Immediate(1)) { IntegerComparisonWidth = 32 },
            new(2, OpCode.ConditionalJump, ret, flag), reference, zero, ret]);
        method.ParameterLocals = [array]; method.Locals = [array, length, flag]; method.AnalysisWarnings = [];
        Assert.That(ArrayFieldStoreRecovery.Run(method), Is.True, "Reference literal retains its pointer-sized field type");
        Assert.That(reference.Operands[0], Is.TypeOf<FieldReference>());
        if (evidence is not ("valid" or "lane-only")) { Assert.That(zero.Operands[0], Is.TypeOf<MemoryOperand>()); return; }
        Assert.That(zero.Operands[0], Is.TypeOf<FieldReference>());
        ArrayRecovery.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        foreach (var size in new[] { 0, 1, 2, 3 })
        {
            var values = Array.CreateInstance(element, size);
            for (var i = 0; i < size; i++)
            {
                var value = Activator.CreateInstance(element)!;
                element.GetField("Text")!.SetValue(value, "old" + i); element.GetField("Count")!.SetValue(value, 99 + i); values.SetValue(value, i);
            }
            Assert.That(run.Invoke(null, [values]), Is.SameAs(values));
            for (var i = 0; i < size; i++)
            {
                Assert.That(element.GetField("Text")!.GetValue(values.GetValue(i)), Is.EqualTo(i == 1 ? "retained" : "old" + i));
                Assert.That(element.GetField("Count")!.GetValue(values.GetValue(i)), Is.EqualTo(i == 1 ? 0 : 99 + i));
            }
        }
    }
}
