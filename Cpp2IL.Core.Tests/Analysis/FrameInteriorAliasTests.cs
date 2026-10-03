using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameInteriorAliasTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private GenericInstanceTypeAnalysisContext Record(params TypeAnalysisContext[] members)
    {
        var type = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Value" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < members.Length; i++) type.InjectFieldContext("Part" + i, members[i], FieldAttributes.Public);
        return new(type, []);
    }
    private sealed record Fixture(MethodAnalysisContext Method, MethodAnalysisContext Observe, GenericInstanceTypeAnalysisContext Parent,
        GenericInstanceTypeAnalysisContext Child, LocalVariable Root, LocalVariable Interior, List<Instruction> Body, Instruction Call);
    private Fixture Make(int offset = -128, bool branch = false, bool snapshot = false)
    {
        var scalar = _app.SystemTypes.SystemInt64Type;
        var child = Record(scalar, scalar); var parent = Record(scalar, child, scalar);
        var owner = (InjectedTypeAnalysisContext)parent.GenericType;
        var method = owner.InjectMethodContext("Flow", snapshot ? child : parent, MethodAttributes.Public | MethodAttributes.Static,
            parent, child, scalar, scalar, _app.SystemTypes.SystemBooleanType);
        var observe = owner.InjectMethodContext("Observe", _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static,
            new ByRefTypeAnalysisContext(child), new ByRefTypeAnalysisContext(parent), scalar, scalar);
        var args = method.Parameters.Select((p, i) => new LocalVariable(p.ParameterName, new Register(null, "ARG" + i), p.ParameterType)).ToArray();
        LocalVariable Slot(string name, int at, TypeAnalysisContext type) => new(name,
            new Register(null, at < 0 ? $"stack_-{-at:X}" : $"stack_{at:X}"), type);
        var root = Slot("parent", offset, parent); var interior = Slot("child", offset + 8, child);
        var saved = new LocalVariable("saved", new Register(null, "SNAPSHOT"), child);
        var call = new Instruction(6, OpCode.CallVoid, observe, new AddressOf(interior), new AddressOf(root), args[2], args[3]);
        var childField = GenericInstanceFieldLayout.Layout(child, 8).First().Field;
        List<Instruction> body = [new(0, OpCode.Move, root, args[0]), new(1, OpCode.Move, interior, args[1])];
        if (branch) body.Add(new(2, OpCode.ConditionalJump, call, args[4]));
        // Read/write the child's own field as well as the whole child. Neither is a detached copy.
        body.Add(new(3, OpCode.Move, new FieldReference(childField, interior, 0), args[2]));
        if (snapshot) body.Add(new(4, OpCode.Move, saved, interior));
        body.Add(call); body.Add(new(7, OpCode.Return, snapshot ? saved : root));
        method.ControlFlowGraph = new(body); method.ParameterLocals = args.ToList();
        method.Locals = [.. args, root, interior, saved]; method.AnalysisWarnings = [];
        return new(method, observe, parent, child, root, interior, body, call);
    }

    // Frozen older cores have no alias pass. Keep the same executable value oracle for that baseline.
    private static bool Recover(MethodAnalysisContext method) => (bool?)(typeof(LocalVariables).Assembly
        .GetType("Cpp2IL.Core.Analysis.FrameInteriorAliasRecovery")?.GetMethod("Run", BindingFlags.Static | BindingFlags.NonPublic)
        ?.Invoke(null, [method])) ?? false;

    private Type Emit(Fixture f)
    {
        var harness = new AggregateExecutionHarness(_app); var callee = harness.Method(f.Observe);
        var parentType = (TypeDefinition)harness.Signature(f.Parent).ToTypeDefOrRef();
        var childType = (TypeDefinition)harness.Signature(f.Child).ToTypeDefOrRef();
        var nested = parentType.Fields.Single(x => x.Name == "Part1");
        var a = childType.Fields.Single(x => x.Name == "Part0"); var b = childType.Fields.Single(x => x.Name == "Part1");
        var before = new[] { "BeforeChild", "BeforeParent" }.Select(name => new FieldDefinition(name,
            AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Static,
            new FieldSignature(harness.Signature(_app.SystemTypes.SystemInt64Type)))).ToArray();
        foreach (var field in before) harness.Owner.Fields.Add(field);
        callee.CilMethodBody = new CilMethodBody(); var il = callee.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, a); il.Add(CilOpCodes.Stsfld, before[0]);
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldflda, nested); il.Add(CilOpCodes.Ldfld, a); il.Add(CilOpCodes.Stsfld, before[1]);
        // Write through child, observe immediately through parent; then reverse the direction.
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Stfld, a);
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldflda, nested); il.Add(CilOpCodes.Ldfld, a);
        il.Add(CilOpCodes.Stfld, parentType.Fields.Single(x => x.Name == "Part0"));
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldflda, nested); il.Add(CilOpCodes.Ldarg_3); il.Add(CilOpCodes.Stfld, b);
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, b);
        il.Add(CilOpCodes.Stfld, parentType.Fields.Single(x => x.Name == "Part2")); il.Add(CilOpCodes.Ret);
        return harness.Emit(f.Method);
    }

    [TestCase(-128, false, false)] [TestCase(64, false, false)]
    [TestCase(-128, true, false)] [TestCase(64, true, false)]
    [TestCase(-128, false, true)] [TestCase(64, false, true)]
    [TestCase(-128, false, false, true)] [TestCase(64, false, false, true)]
    [TestCase(-128, true, false, true)] [TestCase(64, true, false, true)]
    [TestCase(-128, false, false, true, true)] [TestCase(64, false, false, true, true)]
    [TestCase(-128, true, false, true, true)] [TestCase(64, true, false, true, true)]
    public void ActualIlPreservesBidirectionalAliasAndIndependentValueSnapshots(int offset, bool branch, bool snapshot, bool implicitRoot = false, bool wideLane = false)
    {
        var f = Make(offset, branch, snapshot);
        if (implicitRoot) ImplicitRoot(f, offset);
        if (wideLane) { f.Body[0].NativeMemoryAccess = null; SetLane(f.Body[0], 32, 16, 8, false); }
        Recover(f.Method);
        Assert.That(Recover(f.Method), Is.False);
        var emitted = Emit(f); var run = emitted.GetMethod("Flow")!;
        var random = new Random(398); var bytes = new byte[8];
        long Next() { random.NextBytes(bytes); return BitConverter.ToInt64(bytes); }
        for (var trial = 0; trial < 2000; trial++)
        {
            var parentBits = new object[] { Next(), Next(), Next(), Next() }; var childBits = new object[] { Next(), Next() };
            var index = 0; var parent = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType, parentBits, ref index);
            index = 0; var child = AggregateExecutionHarness.Make(run.GetParameters()[1].ParameterType, childBits, ref index);
            var first = Next(); var second = Next();
            var result = run.Invoke(null, [parent, child, first, second, trial % 2 == 0])!;
            var initial = branch && trial % 2 == 0 ? implicitRoot ? 0L : (long)childBits[0] : first;
            Assert.That(emitted.GetField("BeforeChild")!.GetValue(null), Is.EqualTo(initial));
            Assert.That(emitted.GetField("BeforeParent")!.GetValue(null), Is.EqualTo(initial));
            var expected = snapshot ? new object[] { first, childBits[1] } : [first, first, second, second];
            Assert.That(AggregateExecutionHarness.Flatten(result), Is.EqualTo(expected));
            Assert.That(AggregateExecutionHarness.Flatten(parent), Is.EqualTo(parentBits));
            Assert.That(AggregateExecutionHarness.Flatten(child), Is.EqualTo(childBits));
        }
    }

    private static void SetLane(Instruction instruction, int transfer, int offset, int width, bool ordered)
    {
        var field = typeof(Instruction).GetField("NativeMemoryLane");
        if (field != null) field.SetValue(instruction, Activator.CreateInstance(field.FieldType, transfer, offset, width, ordered));
    }

    [TestCase(8, 0, 8, false)] [TestCase(16, 16, 8, false)] [TestCase(32, -8, 8, false)]
    [TestCase(32, 4, 8, false)] [TestCase(32, 0, 4, false)] [TestCase(32, 0, 8, true)]
    public void InvalidWideTransferRangesDoNotProveAnEarlierZeroStore(int transfer, int offset, int width, bool ordered)
    {
        var f = Make(); ImplicitRoot(f, -128); f.Body[0].NativeMemoryAccess = null;
        SetLane(f.Body[0], transfer, offset, width, ordered);
        Assert.That(Recover(f.Method), Is.False);
    }

    [TestCase("unconstrained", false)] [TestCase("value", false)]
    [TestCase("reference", true)] [TestCase("class_constraint", true)]
    public void AGenericFieldNeedsEvidenceOfItsStorageSize(string kind, bool expected)
    {
        var f = Make();
        var parameter = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR,
            kind == "reference" ? GenericParameterAttributes.ReferenceTypeConstraint : kind == "value"
                ? GenericParameterAttributes.NotNullableValueTypeConstraint : GenericParameterAttributes.None, f.Method);
        if (kind == "class_constraint") parameter.ConstraintTypes.Add(new InjectedTypeAnalysisContext(_app.Assemblies.First(),
            "Independent", "ReferenceBase", _app.SystemTypes.SystemObjectType, TypeAttributes.Public));
        f.Method.GenericParameters.Add(parameter);
        var parentParameter = new GenericParameterTypeAnalysisContext("U", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR,
            GenericParameterAttributes.None, f.Parent.GenericType);
        var childParameter = new GenericParameterTypeAnalysisContext("V", 0, Il2CppTypeEnum.IL2CPP_TYPE_VAR,
            GenericParameterAttributes.None, f.Child.GenericType);
        f.Parent.GenericType.GenericParameters.Add(parentParameter); f.Parent.GenericArguments.Add(parameter);
        f.Child.GenericType.GenericParameters.Add(childParameter); f.Child.GenericArguments.Add(parameter);
        f.Child.GenericType.Fields[0].FieldType = childParameter;
        f.Parent.GenericType.Fields[1].FieldType = new GenericInstanceTypeAnalysisContext(f.Child.GenericType, [parentParameter]);
        f.Method.ControlFlowGraph = new([f.Body[0], new(1, OpCode.Move, f.Interior, new Immediate(0)), f.Call, new(2, OpCode.Return, f.Root)]);
        Assert.That(Recover(f.Method), Is.EqualTo(expected));
    }

    private void ImplicitRoot(Fixture f, int offset)
    {
        f.Body.RemoveAt(0); f.Body[0].SetOperand(1, new Immediate(0));
        var unused = new LocalVariable("cleared", new Register(null, offset < 0 ? $"stack_-{-offset - 24:X}" : $"stack_{offset + 24:X}"));
        f.Body.Insert(0, new(8, OpCode.Move, unused, new Immediate(0))
            { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) });
        foreach (var instruction in f.Body)
            if (instruction.OpCode is OpCode.Jump or OpCode.ConditionalJump && instruction.Operands[0] is Cpp2IL.Core.Graphs.Block target)
                instruction.SetOperand(0, target.Instructions[0]);
        f.Method.Locals.Add(unused); f.Method.ControlFlowGraph = new(f.Body);
    }

    [TestCase("nonzero")] [TestCase("unknown_width")] [TestCase("ordered_clear")]
    [TestCase("observed_clear")] [TestCase("early_parent_use")] [TestCase("parameter_storage")]
    public void AnImplicitParentCannotHideEarlierObservableStorage(string shape)
    {
        var f = Make(); ImplicitRoot(f, -128);
        switch (shape)
        {
            case "nonzero": f.Body[0].SetOperand(1, new Immediate(123)); break;
            case "unknown_width": f.Body[0].MemoryAccessSize = 0; f.Body[0].NativeMemoryAccess = null; break;
            case "ordered_clear": f.Body[0].NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "observed_clear": f.Body.Insert(1, new(9, OpCode.Move, new LocalVariable("read", new Register(null, "READ")), f.Body[0].Operands[0])); break;
            case "early_parent_use": f.Body.Insert(0, new(9, OpCode.Move, new LocalVariable("copy", new Register(null, "COPY"), f.Parent), f.Root)); break;
            case "parameter_storage": f.Method.ParameterLocals.Add(f.Root); break;
        }
        f.Method.ControlFlowGraph = new(f.Body);
        Assert.That(Recover(f.Method), Is.False);
    }

    [TestCase("no_initialization")] [TestCase("late_initialization")] [TestCase("different_field_type")]
    [TestCase("inside_field")] [TestCase("explicit_layout")] [TestCase("ordered")]
    [TestCase("other_live_version")] [TestCase("overlapping_write")] [TestCase("unknown_pointer")]
    [TestCase("by_value_contract")] [TestCase("pseudo_frame")]
    public void InsufficientStorageEvidenceDoesNotMergeValues(string shape)
    {
        var f = Make(shape == "pseudo_frame" ? 0x10000 : -128);
        switch (shape)
        {
            case "no_initialization": f.Body.RemoveAt(0); break;
            case "late_initialization": var init = f.Body[0]; f.Body.RemoveAt(0); f.Body.Insert(2, init); break;
            case "different_field_type": f.Interior.Type = Record(_app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type); break;
            case "inside_field": f.Interior.Register = new(null, "stack_-74"); break;
            case "explicit_layout": f.Parent.OverrideAttributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout; break;
            case "ordered": f.Body[1].NativeMemoryAccess = new(16, 128, false, false, true); break;
            case "other_live_version":
                f.Body.Insert(2, new(8, OpCode.Move, new LocalVariable("different", new Register(null, "stack_-78_v3"), f.Child), new Immediate(0))); break;
            case "overlapping_write":
                f.Body.Insert(2, new(8, OpCode.Move, new LocalVariable("overlap", new Register(null, "stack_-7C")), new Immediate(0)) { MemoryAccessSize = 8 }); break;
            case "unknown_pointer": f.Body.Insert(2, new(8, OpCode.Move, new LocalVariable("value", new Register(null, "X9")), new MemoryOperand(f.Interior))); break;
            case "by_value_contract": f.Observe.Parameters[0].ParameterType = f.Child; break;
        }
        f.Method.ControlFlowGraph = new(f.Body);
        Assert.That(Recover(f.Method), Is.False);
        Assert.That(((AddressOf)f.Call.Operands[1]).Target, Is.SameAs(f.Interior));
    }
}
