using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class WholeValueMemoryAccessTests
{
    [TestCase("return")] [TestCase("typed-call")]
    [TestCase("narrow")] [TestCase("ordered")] [TestCase("offset")]
    [TestCase("value-local")] [TestCase("arithmetic-use")]
    public void StructReceiverLoadPreservesBothFieldsAndReadTime(string evidence)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var record = new TypeAnalysisContext(t.SystemInt64Type.Definition!, t.SystemInt64Type.DeclaringAssembly)
        {
            OverrideName = "Receiver" + Guid.NewGuid().ToString("N"), OverrideNamespace = "Independent",
            OverrideAttributes = TypeAttributes.Public | TypeAttributes.SequentialLayout,
            OverrideBaseType = t.SystemValueTypeType,
        };
        record.Fields.Clear(); record.Methods.Clear();
        var first = new MetadataLayoutTestField("First", t.SystemInt32Type, FieldAttributes.Public, record, 0);
        record.Fields.Add(first);
        record.Fields.Add(new MetadataLayoutTestField("Second", t.SystemInt32Type, FieldAttributes.Public, record, 4));
        var method = new InjectedMethodAnalysisContext(record, "Run", record, MethodAttributes.Public, []);
        var receiver = new LocalVariable("this", new(null, "X0"), record) { IsThis = evidence != "value-local" };
        var result = new LocalVariable("snapshot", new(null, "X0_v1"), evidence == "typed-call" ? record : null);
        var width = evidence == "narrow" ? 4 : 8;
        var load = new Instruction(0, OpCode.Move, result, new MemoryOperand(receiver, null, evidence == "offset" ? 4 : 0, 0))
        { MemoryAccessSize = width, NativeMemoryAccess = new(width, width <= 4 ? 32 : 64, false, false, evidence == "ordered") };
        var instructions = new System.Collections.Generic.List<Instruction> { load,
            new(1, OpCode.Move, new FieldReference(first, receiver, 0), new Immediate(991)) };
        var returned = result;
        var harness = new AggregateExecutionHarness(app);
        if (evidence == "typed-call")
        {
            var echo = new InjectedMethodAnalysisContext(record, "Echo", record, MethodAttributes.Public | MethodAttributes.Static, [record]);
            var definition = harness.Method(echo);
            definition.CilMethodBody = new AsmResolver.DotNet.Code.Cil.CilMethodBody();
            definition.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ldarg_0);
            definition.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ret);
            returned = new LocalVariable("returned", new(null, "X0_v2"), record);
            instructions.Add(new(2, OpCode.Call, echo, returned, result)
                { CallArgumentLayout = CallArgumentLayout.Signature });
        }
        if (evidence == "arithmetic-use") instructions.Add(new(2, OpCode.Add, new LocalVariable("bits", new(null, "BITS")), result, new Immediate(1)));
        instructions.Add(new(3, OpCode.Return, returned));
        method.ControlFlowGraph = new(instructions); method.ParameterLocals = [receiver];
        method.Locals = new[] { receiver, result, returned }.Distinct().ToList(); method.AnalysisWarnings = [];
        var valid = evidence is "return" or "typed-call";
        Assert.That(WholeValueMemoryAccess.IsLoad(load, method, 8), Is.EqualTo(valid));
        if (!valid) return;
        MetadataResolver.ResolveFieldOffsets(method);
        Assert.That(result.Type, Is.SameAs(record));
        Assert.That(load.Operands[1], Is.TypeOf<MemoryOperand>());
        var run = harness.Emit(method).GetMethod("Run")!;
        var type = run.DeclaringType!;
        var random = new Random(81231);
        for (var n = 0; n < 512; n++)
        {
            var a = n == 0 ? int.MinValue : (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1);
            var b = n == 0 ? int.MaxValue : (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1);
            var input = Activator.CreateInstance(type)!;
            type.GetField("First")!.SetValue(input, a); type.GetField("Second")!.SetValue(input, b);
            var output = run.Invoke(input, [])!;
            Assert.That(type.GetField("First")!.GetValue(output), Is.EqualTo(a));
            Assert.That(type.GetField("Second")!.GetValue(output), Is.EqualTo(b));
            Assert.That(type.GetField("First")!.GetValue(input), Is.EqualTo(991));
        }
    }

    [TestCase("valid")] [TestCase("simplify")] [TestCase("narrow")]
    [TestCase("ordered")] [TestCase("signed")] [TestCase("offset")]
    [TestCase("arithmetic-use")] [TestCase("second-definition")] [TestCase("different-return")]
    public void JoinedStructReferencesReturnTheWholeValueOnlyWithMatchingEvidence(string evidence)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var record = new TypeAnalysisContext(t.SystemInt64Type.Definition!, t.SystemInt64Type.DeclaringAssembly)
        {
            OverrideName = "Pair" + Guid.NewGuid().ToString("N"), OverrideNamespace = "Independent",
            OverrideAttributes = TypeAttributes.Public | TypeAttributes.SequentialLayout,
            OverrideBaseType = t.SystemValueTypeType,
        };
        record.Fields.Clear(); record.Methods.Clear();
        record.Fields.Add(new MetadataLayoutTestField("First", t.SystemInt32Type, FieldAttributes.Public, record, 0));
        record.Fields.Add(new MetadataLayoutTestField("Second", t.SystemInt32Type, FieldAttributes.Public, record, 4));
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Uses" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", evidence == "different-return" ? t.SystemDoubleType : record,
            MethodAttributes.Public | MethodAttributes.Static, new ByRefTypeAnalysisContext(record), new ByRefTypeAnalysisContext(record), t.SystemBooleanType);
        var p = method.Parameters.Select((a, i) => new LocalVariable(a.ParameterName, new(null, "P" + i), a.ParameterType) { ParameterIndex = i }).ToArray();
        var address = new LocalVariable("selected", new(null, "ADDRESS"), p[0].Type);
        var result = new LocalVariable("result", new(null, "RESULT"));
        var width = evidence == "narrow" ? 4 : 8;
        var load = new Instruction(5, OpCode.Move, result, new MemoryOperand(address, null, evidence == "offset" ? 4 : 0, 0))
        { MemoryAccessSize = width, NativeMemoryAccess = new(width, width * 8, evidence == "signed", false, evidence == "ordered") };
        var alternative = new Instruction(4, OpCode.Move, address, p[1]);
        var instructions = new System.Collections.Generic.List<Instruction>
        {
            new(0, OpCode.ConditionalJump, alternative, p[2]), new(1, OpCode.Move, address, p[0]),
            new(2, OpCode.Jump, load), alternative, load,
        };
        if (evidence == "arithmetic-use") instructions.Add(new(6, OpCode.Add, new LocalVariable("bits", new(null, "BITS")), result, new Immediate(1)));
        if (evidence == "second-definition") instructions.Add(new(6, OpCode.Move, result, new Immediate(0)));
        var ret = new Instruction(7, OpCode.Return, result); instructions.Add(ret);
        method.ControlFlowGraph = new(instructions); method.ParameterLocals = [..p]; method.Locals = [..p, address, result]; method.AnalysisWarnings = [];
        var valid = evidence is "valid" or "simplify";
        Assert.That(WholeValueMemoryAccess.IsLoad(load, method, 8), Is.EqualTo(valid));
        if (!valid) return;
        MetadataResolver.ResolveFieldOffsets(method);
        Assert.That(result.Type, Is.SameAs(record));
        Assert.That(load.Operands[1], Is.TypeOf<MemoryOperand>());
        if (evidence == "simplify") Simplifier.Simplify(method);
        MetadataResolver.ResolveFieldOffsets(method);
        Assert.That(ret.Operands[0], Is.SameAs(result), "The read keeps its native width and address evidence");
        Assert.That(load.Operands[1], Is.TypeOf<MemoryOperand>());
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        var type = run.ReturnType;
        object Pair(int first, int second)
        {
            var value = Activator.CreateInstance(type)!;
            type.GetField("First")!.SetValue(value, first); type.GetField("Second")!.SetValue(value, second); return value;
        }
        foreach (var select in new[] { false, true })
        {
            var value = run.Invoke(null, [Pair(17, -93), Pair(-41, int.MinValue), select])!;
            Assert.That(type.GetField("First")!.GetValue(value), Is.EqualTo(select ? -41 : 17));
            Assert.That(type.GetField("Second")!.GetValue(value), Is.EqualTo(select ? int.MinValue : -93));
        }
    }

    [TestCase(false, "valid")] [TestCase(true, "valid")]
    [TestCase(true, "narrow")] [TestCase(false, "ordered")] [TestCase(false, "offset")] [TestCase(false, "wrong-type")]
    public void FullMetadataSizeAndMatchingTypePreserveManagedCopy(bool aliases, string evidence)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var record = new TypeAnalysisContext(t.SystemInt64Type.Definition!, t.SystemInt64Type.DeclaringAssembly)
        {
            OverrideName = "Record" + Guid.NewGuid().ToString("N"), OverrideNamespace = "Independent",
            OverrideAttributes = TypeAttributes.Public | (aliases ? TypeAttributes.ExplicitLayout : TypeAttributes.SequentialLayout),
            OverrideBaseType = t.SystemValueTypeType,
        };
        record.Fields.Clear(); record.Methods.Clear();
        void Field(string name, int offset) => record.Fields.Add(new MetadataLayoutTestField(name, t.SystemInt32Type, FieldAttributes.Public, record, offset));
        Field("First", 0); Field("Second", 4); if (aliases) { Field("FirstAlias", 0); Field("SecondAlias", 4); }
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Uses" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static,
            new ByRefTypeAnalysisContext(record), evidence == "wrong-type" ? t.SystemDoubleType : record);
        var p = method.Parameters.Select((a, i) => new LocalVariable(a.ParameterName, new(null, "P" + i), a.ParameterType) { ParameterIndex = i }).ToArray();
        var width = evidence == "narrow" ? 4 : 8;
        var store = new Instruction(0, OpCode.Move, new MemoryOperand(p[0], null, evidence == "offset" ? 4 : 0, 0), p[1])
            { MemoryAccessSize = width, NativeMemoryAccess = new(width, width * 8, false, false, evidence == "ordered") };
        method.ControlFlowGraph = new([store, new(1, OpCode.Return)]); method.ParameterLocals = [.. p]; method.Locals = [.. p]; method.AnalysisWarnings = [];
        Assert.That(WholeValueMemoryAccess.IsStore(store, 8), Is.EqualTo(evidence == "valid"));
        if (evidence != "valid") return;
        MetadataResolver.ResolveFieldOffsets(method);
        Assert.That(store.Operands[0], Is.TypeOf<MemoryOperand>());
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        var type = run.GetParameters()[1].ParameterType;
        var source = Activator.CreateInstance(type)!; var target = Activator.CreateInstance(type)!;
        type.GetField("First")!.SetValue(source, int.MinValue); type.GetField("Second")!.SetValue(source, 321);
        object[] args = [target, source]; run.Invoke(null, args);
        Assert.That(type.GetField("First")!.GetValue(args[0]), Is.EqualTo(int.MinValue));
        Assert.That(type.GetField("Second")!.GetValue(args[0]), Is.EqualTo(321));
        if (aliases)
        {
            Assert.That(type.GetField("FirstAlias")!.GetValue(args[0]), Is.EqualTo(int.MinValue));
            Assert.That(type.GetField("SecondAlias")!.GetValue(args[0]), Is.EqualTo(321));
        }
        Assert.That(type.GetField("Second")!.GetValue(source), Is.EqualTo(321));
    }
}
