using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class LateTypedMemoryCopyTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private GenericInstanceTypeAnalysisContext Record(int fields = 3)
    {
        var type = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "LateCopy" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < fields; i++) type.InjectFieldContext("Part" + i, _app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
        return new(type, []);
    }
    private InjectedTypeAnalysisContext Owner() => new(_app.Assemblies.First(), "Independent", "CopyHost" + Guid.NewGuid().ToString("N"),
        _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new(null, name), type);
    private static LocalVariable Frame(string name, TypeAnalysisContext? type = null) => Local("stack_" + name, type);
    private static Instruction Copy(IOperand destination, IOperand source, int size = 24, string import = "memcpy", long capacity = 24)
    {
        var args = new List<IOperand> { new Immediate(0), destination, source, new Immediate(size) };
        if (import == "__memcpy_chk") args.Add(new Immediate(capacity));
        return new(-1, OpCode.CallVoid, args) { NativePrototype = NativeCallPrototype.Find(import), Address = 0x7120 };
    }
    private static LocalVariable Parameter(MethodAnalysisContext method, int index) =>
        new(method.Parameters[index].ParameterName, new(null, "ARG" + index), method.Parameters[index].ParameterType) { ParameterIndex = index };
    private static void Body(MethodAnalysisContext method, List<Instruction> body, params LocalVariable[] parameters)
    {
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ControlFlowGraph = new(body); method.ParameterLocals = parameters.ToList(); method.AnalysisWarnings = [];
        method.Locals = body.SelectMany(i => i.Operands.SelectMany(OperandLocals.Read)).Concat(parameters).Distinct().ToList();
    }
    private static object Value(Type type, long seed)
    {
        var index = 0;
        return AggregateExecutionHarness.Make(type, [seed, seed * -13, unchecked(seed ^ long.MinValue)], ref index);
    }

    [TestCase("memcpy", false)] [TestCase("memmove", false)] [TestCase("__memcpy_chk", false)]
    [TestCase("memcpy", true)] [TestCase("memmove", true)] [TestCase("__memcpy_chk", true)]
    [TestCase("memcpy", false, true)]
    public void ArrayToPrivateFramesToArrayPreservesAllFieldsAtTheCopySite(string import, bool objectSlot, bool deadReturn = false)
    {
        var type = Record(); var method = Owner().InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static,
            new SzArrayTypeAnalysisContext(type), type);
        var array = Parameter(method, 0); var replacement = Parameter(method, 1);
        var first = Frame("-100", objectSlot ? _app.SystemTypes.SystemObjectType : null); var second = Frame("-140");
        var sourcePointer = Local("SOURCE_PTR", _app.SystemTypes.SystemUInt64Type);
        var destinationPointer = Local("DEST_PTR", _app.SystemTypes.SystemUInt64Type);
        var capture = Copy(new AddressOf(first), sourcePointer, import: import);
        if (deadReturn)
        {
            capture.OpCode = OpCode.Call;
            capture.SetOperands(new Immediate(0), Local("UNUSED_RETURN", _app.SystemTypes.SystemIntPtrType),
                new AddressOf(first), sourcePointer, new Immediate(24));
            capture.NativePrototype = NativeCallPrototype.Find(import);
        }
        var duplicate = Copy(new AddressOf(second), new AddressOf(first), import: import);
        var save = Copy(destinationPointer, new AddressOf(second), import: import);
        Body(method, [
            new(-1, OpCode.Add, sourcePointer, array, new Immediate(32)) { IntegerArithmeticWidth = 64 }, capture,
            new(-1, OpCode.Move, new ArrayAccess(array, new Immediate(0)), replacement), duplicate,
            new(-1, OpCode.Move, first, replacement) { AggregateStoreSize = 24 },
            new(-1, OpCode.Add, destinationPointer, array, new Immediate(56)) { IntegerArithmeticWidth = 64 }, save,
            new(-1, OpCode.Return, second)], array, replacement);
        Assert.That(MemoryCopyRecovery.RunFinalTypedCopies(method), Is.True);
        Assert.That(new[] { capture, duplicate, save }.All(i => i.OpCode == OpCode.Move && i.Address == 0x7120), Is.True);
        Assert.That(first.Type, Is.SameAs(type)); Assert.That(second.Type, Is.SameAs(type));
        Assert.That(MemoryCopyRecovery.RunFinalTypedCopies(method), Is.False);
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        foreach (var seed in new[] { 1L, -7, long.MinValue + 19, long.MaxValue - 29 })
        {
            var element = run.GetParameters()[0].ParameterType.GetElementType()!;
            var original = Value(element, seed); var changed = Value(element, ~seed);
            var values = Array.CreateInstance(element, 2); values.SetValue(original, 0); values.SetValue(Value(element, 0), 1);
            Assert.That(AggregateExecutionHarness.Flatten(run.Invoke(null, [values, changed])!),
                Is.EqualTo(AggregateExecutionHarness.Flatten(original)));
            Assert.That(AggregateExecutionHarness.Flatten(values.GetValue(0)!), Is.EqualTo(AggregateExecutionHarness.Flatten(changed)));
            Assert.That(AggregateExecutionHarness.Flatten(values.GetValue(1)!), Is.EqualTo(AggregateExecutionHarness.Flatten(original)));
        }
    }

    [Test]
    public void CopyReadsTheCurrentRefWrittenStorageAndKeepsItsSnapshotAfterAnotherRefWrite()
    {
        var type = Record(); var owner = Owner();
        var fill = owner.InjectMethodContext("Fill", _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static,
            new ByRefTypeAnalysisContext(type), type);
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static, type, type);
        var old = Parameter(method, 0); var updated = Parameter(method, 1);
        var source = Frame("-100", type); var captured = Frame("-140");
        var copy = Copy(new AddressOf(captured), new AddressOf(source));
        Body(method, [new(-1, OpCode.Move, source, old) { AggregateStoreSize = 24 },
            new(-1, OpCode.CallVoid, fill, new AddressOf(source), updated), copy,
            new(-1, OpCode.CallVoid, fill, new AddressOf(source), old), new(-1, OpCode.Return, captured)], old, updated);
        Assert.That(MemoryCopyRecovery.RunFinalTypedCopies(method), Is.True);
        Assert.That(copy.Operands[1], Is.SameAs(source));
        var harness = new AggregateExecutionHarness(_app); var callee = harness.Method(fill);
        callee.CilMethodBody = new CilMethodBody();
        callee.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); callee.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
        callee.CilMethodBody.Instructions.Add(CilOpCodes.Stobj, harness.Signature(type).ToTypeDefOrRef());
        callee.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(method).GetMethod("Run")!;
        var before = Value(run.GetParameters()[0].ParameterType, 11); var after = Value(run.GetParameters()[1].ParameterType, -19);
        Assert.That(AggregateExecutionHarness.Flatten(run.Invoke(null, [before, after])!),
            Is.EqualTo(AggregateExecutionHarness.Flatten(after)));
    }

    [TestCase(0)] [TestCase(1)]
    public void MemmoveAllowsRuntimeArrayAliasesAndAWholeElementSelfCopy(int destinationIndex)
    {
        var type = Record(); var arrayType = new SzArrayTypeAnalysisContext(type);
        var method = Owner().InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static, arrayType, arrayType);
        var source = Parameter(method, 0); var destination = Parameter(method, 1);
        var element = new ArrayAccess(destination, new Immediate(destinationIndex));
        var copy = Copy(new AddressOf(element), new AddressOf(new ArrayAccess(source, new Immediate(0))), import: "memmove");
        Body(method, [copy, new(-1, OpCode.Return, element)], source, destination);
        Assert.That(MemoryCopyRecovery.RunFinalTypedCopies(method), Is.True);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var runtimeType = run.GetParameters()[0].ParameterType.GetElementType()!;
        var expected = Value(runtimeType, -137); var values = Array.CreateInstance(runtimeType, 2);
        values.SetValue(expected, 0); values.SetValue(Value(runtimeType, 817), 1);
        Assert.That(AggregateExecutionHarness.Flatten(run.Invoke(null, [values, values])!), Is.EqualTo(AggregateExecutionHarness.Flatten(expected)));
        Assert.That(AggregateExecutionHarness.Flatten(values.GetValue(destinationIndex)!), Is.EqualTo(AggregateExecutionHarness.Flatten(expected)));
    }

    private TypeAnalysisContext Overlay(string shape)
    {
        var t = _app.SystemTypes;
        // Preserve a real eight-byte native metadata extent, but give the independent
        // context its own fields and offsets. The fixture's global type is untouched.
        var type = new TypeAnalysisContext(t.SystemInt64Type.Definition!, t.SystemInt64Type.DeclaringAssembly)
        {
            OverrideName = "CopyOverlay" + Guid.NewGuid().ToString("N"), OverrideNamespace = "Independent",
            OverrideAttributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout, OverrideBaseType = t.SystemValueTypeType
        };
        type.Fields.Clear(); type.Methods.Clear();
        void Field(string name, int offset, TypeAnalysisContext fieldType) =>
            type.Fields.Add(new MetadataLayoutTestField(name, fieldType, FieldAttributes.Public, type, offset));
        if (shape != "gap") Field("Whole", 0, shape == "reference" ? t.SystemObjectType : t.SystemUInt64Type);
        Field("Low", 0, t.SystemUInt32Type);
        Field("High", shape == "outside" ? 8 : shape == "unaligned" ? 2 : shape == "gap" ? 6 : 4,
            shape == "gap" ? t.SystemUInt16Type : t.SystemUInt32Type);
        return type;
    }

    [TestCase(false)] [TestCase(true)]
    public void CompleteNativeUnionCopiesItsExactBitsIncludingInsideASequentialValue(bool nested)
    {
        var overlay = Overlay("valid"); TypeAnalysisContext type = overlay;
        if (nested)
        {
            var wrapper = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "UnionHolder" + Guid.NewGuid().ToString("N"),
                _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            wrapper.InjectFieldContext("Inner", overlay, FieldAttributes.Public);
            wrapper.InjectFieldContext("Tail", _app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
            type = new GenericInstanceTypeAnalysisContext(wrapper, []);
        }
        var method = Owner().InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static, type);
        var input = Parameter(method, 0); var destination = Frame("-100"); var size = nested ? 16 : 8;
        var copy = Copy(new AddressOf(destination), new AddressOf(input), size);
        Body(method, [copy, new(-1, OpCode.Move, input, new Immediate(0)) { AggregateStoreSize = size },
            new(-1, OpCode.Return, destination)], input);
        Assert.That(MemoryCopyRecovery.RunFinalTypedCopies(method), Is.True);
        Assert.That(MemoryCopyRecovery.RunFinalTypedCopies(method), Is.False);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var runtime = run.GetParameters()[0].ParameterType;
        var unionRuntime = nested ? runtime.GetField("Inner")!.FieldType : runtime;
        ulong[] edges = [0, 1, 0x8000000000000000, 0x0123456789ABCDEF, ulong.MaxValue];
        foreach (var bits in edges)
        {
            var union = Activator.CreateInstance(unionRuntime)!; unionRuntime.GetField("Whole")!.SetValue(union, bits);
            var inputValue = union;
            if (nested)
            {
                inputValue = Activator.CreateInstance(runtime)!;
                runtime.GetField("Inner")!.SetValue(inputValue, union); runtime.GetField("Tail")!.SetValue(inputValue, -991L);
            }
            var result = run.Invoke(null, [inputValue])!;
            var actualUnion = nested ? runtime.GetField("Inner")!.GetValue(result)! : result;
            Assert.That(unionRuntime.GetField("Whole")!.GetValue(actualUnion), Is.EqualTo(bits));
            Assert.That(unionRuntime.GetField("Low")!.GetValue(actualUnion), Is.EqualTo(unchecked((uint)bits)));
            Assert.That(unionRuntime.GetField("High")!.GetValue(actualUnion), Is.EqualTo((uint)(bits >> 32)));
            if (nested) Assert.That(runtime.GetField("Tail")!.GetValue(result), Is.EqualTo(-991L));
        }
    }

    [TestCase("gap")] [TestCase("reference")] [TestCase("outside")] [TestCase("unaligned")]
    public void IncompleteOrReferenceContainingNativeUnionsAreNotUsedToTypeAFrame(string shape)
    {
        var overlay = Overlay(shape); var method = Owner().InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var source = Local("SOURCE", overlay); var destination = Frame("-100");
        var copy = Copy(new AddressOf(destination), new AddressOf(source), 8);
        Body(method, [copy, new(-1, OpCode.Return)]);
        Assert.That(MemoryCopyRecovery.RunFinalTypedCopies(method), Is.False);
        Assert.That(copy.OpCode, Is.EqualTo(OpCode.CallVoid)); Assert.That(destination.Type, Is.Null);
    }

    [TestCase("partial-size")] [TestCase("array-misaligned")] [TestCase("unknown-source")]
    [TestCase("different-type-peer")] [TestCase("live-return")] [TestCase("nonlocal-return")]
    [TestCase("overlap-slot")] [TestCase("large-owner-field-overlap")] [TestCase("frame-field-target")]
    [TestCase("array-length-use")] [TestCase("descriptor-partial")] [TestCase("unknown-escape")]
    [TestCase("capacity-short")] [TestCase("capacity-unknown")] [TestCase("implicit-definition")]
    [TestCase("aggregate-definition")] [TestCase("explicit-layout")] [TestCase("open-field")]
    [TestCase("field-descriptor-wide")] [TestCase("missing-metadata")]
    [TestCase("heap-field-target")]
    public void UnprovedLayoutsStorageAliasesAndNativeEffectsKeepTheCopyIntact(string boundary)
    {
        var type = Record(); var owner = Owner(); var t = _app.SystemTypes;
        var method = owner.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Static);
        var source = Frame("-100", type); var destination = Frame("-180");
        var copy = Copy(new AddressOf(destination), new AddressOf(source));
        var code = new List<Instruction>();
        switch (boundary)
        {
            case "partial-size": copy.SetOperand(3, new Immediate(16)); break;
            case "array-misaligned":
                var array = Local("ARRAY", new SzArrayTypeAnalysisContext(type)); var pointer = Local("PTR", t.SystemUInt64Type);
                code.Add(new(-1, OpCode.Add, pointer, array, new Immediate(36)) { IntegerArithmeticWidth = 64 }); copy.SetOperand(2, pointer); break;
            case "unknown-source": source.Type = null; break;
            case "different-type-peer": code.Add(Copy(new AddressOf(destination), new AddressOf(Local("OTHER", Record())))); break;
            case "live-return":
                var returned = Local("RETURNED", t.SystemIntPtrType); copy.OpCode = OpCode.Call;
                copy.SetOperands(new Immediate(0), returned, new AddressOf(destination), new AddressOf(source), new Immediate(24));
                copy.NativePrototype = NativeCallPrototype.Find("memcpy"); code.Add(new(-1, OpCode.Return, returned)); break;
            case "nonlocal-return":
                var holder = Local("HOLDER", owner); var pointerField = owner.InjectFieldContext("Pointer", t.SystemIntPtrType, FieldAttributes.Public);
                copy.OpCode = OpCode.Call;
                copy.SetOperands(new Immediate(0), new FieldReference(pointerField, holder, 16), new AddressOf(destination), new AddressOf(source), new Immediate(24));
                copy.NativePrototype = NativeCallPrototype.Find("memcpy"); break;
            case "overlap-slot": code.Add(new(-1, OpCode.Move, Frame("-F8", t.SystemInt64Type), new Immediate(77)) { MemoryAccessSize = 8 }); break;
            case "large-owner-field-overlap":
                var large = Record(5); var larger = Frame("-110", large);
                var field = GenericInstanceFieldLayout.Layout(large, 8).Single(f => f.Offset == 16).Field;
                code.Add(new(-1, OpCode.Move, new FieldReference(field, larger, 16), new Immediate(5)) { MemoryAccessSize = 8 }); break;
            case "frame-field-target":
                var parent = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Parent" + Guid.NewGuid().ToString("N"),
                    t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
                var inner = parent.InjectFieldContext("Inner", type, FieldAttributes.Public);
                copy.SetOperand(1, new AddressOf(new FieldReference(inner, Frame("-180", new GenericInstanceTypeAnalysisContext(parent, [])), 0))); break;
            case "heap-field-target":
                var heapOwner = Owner(); var heapField = heapOwner.InjectFieldContext("Payload", type, FieldAttributes.Public);
                copy.SetOperand(1, new AddressOf(new FieldReference(heapField, Local("HEAP", heapOwner), 16))); break;
            case "array-length-use": code.Add(new(-1, OpCode.Move, Local("LENGTH", t.SystemInt32Type), new ArrayLength(destination))); break;
            case "descriptor-partial": code.Add(new(-1, OpCode.Move, source, new Immediate(1)) { NativeMemoryAccess = new(4, 32, false, false, false) }); break;
            case "field-descriptor-wide":
                var firstField = GenericInstanceFieldLayout.Layout(type, 8).First().Field;
                code.Add(new(-1, OpCode.Move, new FieldReference(firstField, source, 0), new Immediate(1))
                    { NativeMemoryAccess = new(16, 128, false, false, false), MemoryAccessSize = 16 }); break;
            case "unknown-escape": code.Add(new(-1, OpCode.CallVoid, new Immediate(0x1234), new AddressOf(source))); break;
            case "capacity-short": copy = Copy(new AddressOf(destination), new AddressOf(source), import: "__memcpy_chk", capacity: 23); break;
            case "capacity-unknown": copy = Copy(new AddressOf(destination), new AddressOf(source), import: "__memcpy_chk"); copy.SetOperand(4, Local("CAPACITY", t.SystemUInt64Type)); break;
            case "implicit-definition": copy.ImplicitDefinition = new(null, "X0"); break;
            case "aggregate-definition": copy.AggregateFrameDefinitions = [new(null, "stack_-80")]; break;
            case "explicit-layout": type.GenericType.Attributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout; break;
            case "open-field":
                var generic = new GenericParameterTypeAnalysisContext("T", 0,
                    LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, type.GenericType);
                type.GenericType.GenericParameters.Add(generic); type.GenericType.Fields[0].FieldType = generic;
                source.Type = new GenericInstanceTypeAnalysisContext(type.GenericType, [generic]); break;
            case "missing-metadata": source.Type = type.GenericType; break;
        }
        code.Insert(0, copy); if (code.All(i => i.OpCode != OpCode.Return)) code.Add(new(-1, OpCode.Return));
        // Address calculation must dominate the copy in the misalignment counterexample.
        if (boundary == "array-misaligned") (code[0], code[1]) = (code[1], code[0]);
        Body(method, code);
        var opcode = copy.OpCode; var operands = copy.Operands.ToArray(); var originalType = destination.Type;
        Assert.That(MemoryCopyRecovery.RunFinalTypedCopies(method), Is.False, boundary);
        Assert.That(copy.OpCode, Is.EqualTo(opcode)); Assert.That(copy.Operands.ToArray(), Is.EqualTo(operands));
        Assert.That(destination.Type, Is.SameAs(originalType)); Assert.That(copy.Address, Is.EqualTo(0x7120));
    }
}
