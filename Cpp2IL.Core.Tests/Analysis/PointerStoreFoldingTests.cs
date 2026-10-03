using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using AField = AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes;
namespace Cpp2IL.Core.Tests.Analysis;
public class PointerStoreFoldingTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private GenericInstanceTypeAnalysisContext Record(params TypeAnalysisContext[] fields)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Record" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < fields.Length; i++) owner.InjectFieldContext("Part" + i, fields[i], FieldAttributes.Public);
        return new(owner, []);
    }
    private Instruction Access(IOperand destination, IOperand source, TypeAnalysisContext type)
    {
        var size = type.IsValueType ? TypeSizes.UnboxedSize(type, 8) : 8;
        return type.IsValueType && !ScalarMemoryRecovery.IsScalar(type)
            ? new(-1, OpCode.Move, destination, source) { AggregateStoreSize = size }
            : new(-1, OpCode.Move, destination, source) { Address = 0x4000, MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
    }
    private static void Graph(MethodAnalysisContext method, List<Instruction> body)
    {
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ControlFlowGraph = new ISILControlFlowGraph(body);
        method.Locals = body.SelectMany(MatchContext.ReadLocals).Concat(body.Select(i => i.Destination).OfType<LocalVariable>()).Concat(method.ParameterLocals).Distinct().ToList();
        method.AnalysisWarnings = [];
    }
    private static void Cleanup(MethodAnalysisContext method)
    {
        for (var i = 0; i < 3; i++)
        { PointerStoreFolding.Run(method); SsaSimplifier.Run(method); ConstantFolder.Run(method); DeadCodeEliminator.Run(method); }
        SsaForm.Remove(method); CopyCoalescer.Run(method); Simplifier.Simplify(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
    }
    [Test]
    public void GeneratedStorageReadsKeepSnapshotsAcrossWritesAndBranches(
        [Values("long", "reference", "record", "nested")] string shape,
        [Values("straight", "branch", "alias", "escape", "same-slot")] string mode)
    {
        var t = _app.SystemTypes;
        var type = shape switch { "long" => t.SystemInt64Type, "reference" => t.SystemStringType,
            "record" => (TypeAnalysisContext)Record(t.SystemInt64Type, t.SystemStringType, t.SystemInt64Type),
            _ => Record(Record(t.SystemInt64Type, t.SystemStringType), t.SystemInt64Type) };
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Owner" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static, type, type, t.SystemBooleanType);
        var observer = owner.InjectMethodContext("Observe", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, type);
        var mutator = owner.InjectMethodContext("Mutate", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, new ByRefTypeAnalysisContext(type), type);
        var first = L(method.Parameters[0].ParameterName, type); var second = L(method.Parameters[1].ParameterName, type);
        var skip = L(method.Parameters[2].ParameterName, t.SystemBooleanType); var slot = L("cell", type);
        // Proven address origin, initially untyped pointer: no type hint may hide a missed memory write.
        var pointer = L("pointer"); var alias = L("alias");
        var before = L("before", type); var after = L("after", type);
        if (mode == "same-slot") { before.Register = slot.Register; after.Register = slot.Register; }
        var store1 = Access(new MemoryOperand(pointer), first, type); var read1 = Access(before, new MemoryOperand(pointer), type);
        var store2 = Access(new MemoryOperand(mode == "alias" ? alias : pointer), second, type); var read2 = Access(after, new MemoryOperand(pointer), type);
        List<Instruction> body = [new(-1, OpCode.Move, pointer, new AddressOf(slot)), store1, read1];
        if (mode == "alias") body.Add(new(-1, OpCode.Move, alias, pointer) { IntegerMoveWidth = 64 });
        if (mode == "branch") body.Add(new(-1, OpCode.ConditionalJump, read2, skip));
        if (mode == "escape") body.Add(new(-1, OpCode.CallVoid, mutator, pointer, second)); else body.Add(store2);
        body.Add(read2); body.Add(new(-1, OpCode.CallVoid, observer, before)); body.Add(new(-1, OpCode.Return, after));
        method.ParameterLocals = [first, second, skip]; Graph(method, body);
        PointerStoreFolding.Run(method);
        Cleanup(method);
        var harness = new AggregateExecutionHarness(_app);
        var seen = new FieldDefinition("Seen", AField.Public | AField.Static, new FieldSignature(harness.Signature(type))); harness.Owner.Fields.Add(seen);
        var observe = harness.Method(observer); observe.CilMethodBody = new CilMethodBody();
        observe.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); observe.CilMethodBody.Instructions.Add(CilOpCodes.Stsfld, seen); observe.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var mutate = harness.Method(mutator); mutate.CilMethodBody = new CilMethodBody();
        mutate.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); mutate.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
        mutate.CilMethodBody.Instructions.Add(CilOpCodes.Stobj, harness.Signature(type).ToTypeDefOrRef()); mutate.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var generated = harness.Emit(method); var run = generated.GetMethod("Run")!; var random = new Random(347);
        for (var trial = 0; trial < 3000; trial++)
        {
            var text1 = trial % 5 == 0 ? null : new string('a', trial % 11 + 1); var text2 = trial % 7 == 0 ? null : new string('b', trial % 13 + 1);
            object? Value(Type current, string? text)
            {
                if (current == typeof(string)) return text;
                if (current == typeof(long)) return random.NextInt64(long.MinValue, long.MaxValue);
                var value = Activator.CreateInstance(current)!;
                foreach (var field in current.GetFields()) field.SetValue(value, Value(field.FieldType, text));
                return value;
            }
            void Equal(object? actual, object? expected)
            {
                if (expected is null || expected is string) { Assert.That(actual, Is.SameAs(expected)); return; }
                if (expected is long) { Assert.That(actual, Is.EqualTo(expected)); return; }
                foreach (var field in expected.GetType().GetFields()) Equal(field.GetValue(actual), field.GetValue(expected));
            }
            var a = Value(run.GetParameters()[0].ParameterType, text1); var b = Value(run.GetParameters()[0].ParameterType, text2); var bypass = trial % 2 == 0;
            Equal(run.Invoke(null, [a, b, bypass]), mode == "branch" && bypass ? a : b); Equal(generated.GetField("Seen")!.GetValue(null), a);
        }
        Assert.That(store1.OpCode, Is.EqualTo(OpCode.WriteLocal));
        Assert.That(store1.Destination, Is.Null, "storage writes are effects, never SSA value definitions");
        Assert.That(read1.OpCode, Is.EqualTo(OpCode.ReadLocal)); Assert.That(read2.OpCode, Is.EqualTo(OpCode.ReadLocal));
        if (mode != "escape") Assert.That(store2.OpCode, Is.EqualTo(OpCode.WriteLocal));
    }
    [TestCase("partial")] [TestCase("unknown-width")] [TestCase("ordered")] [TestCase("floating")]
    [TestCase("extending")] [TestCase("offset")] [TestCase("index")] [TestCase("conflicting-type")]
    [TestCase("multiple-pointer-definitions")] [TestCase("no-dominance")] [TestCase("mutable-pointer")]
    [TestCase("word-alias")] [TestCase("unknown-alias")] [TestCase("unknown-source")]
    public void IncompleteAccessOrAddressProofKeepsMemoryOperation(string shape)
    {
        var type = _app.SystemTypes.SystemInt64Type; var owner = Record(type, type);
        var method = new InjectedMethodAnalysisContext(owner, "Reject", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, []);
        var slot = L("cell", type); var other = L("other", type); var value = L("value", type);
        var pointer = L("pointer", new ByRefTypeAnalysisContext(type)); var alias = L("alias", pointer.Type);
        var store = Access(new MemoryOperand(pointer), value, type);
        List<Instruction> body = [new(-1, OpCode.Move, pointer, new AddressOf(slot))];
        switch (shape)
        {
            case "partial": store.MemoryAccessSize = 4; store.NativeMemoryAccess = new(4, 32, false, false, false); break;
            case "unknown-width": store.MemoryAccessSize = 0; store.NativeMemoryAccess = null; break;
            case "ordered": store.NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "floating": store.NativeMemoryAccess = new(8, 64, false, true, false); break;
            case "extending": store.NativeMemoryAccess = new(4, 64, true, false, false); break;
            case "offset": store.SetOperand(0, new MemoryOperand(pointer, null, 8)); break;
            case "index": store.SetOperand(0, new MemoryOperand(pointer, L("index"), 0, 8)); break;
            case "conflicting-type": slot.Type = _app.SystemTypes.SystemStringType; break;
            case "multiple-pointer-definitions": body.Add(new(-1, OpCode.Move, pointer, new AddressOf(other))); break;
            case "no-dominance": body.Insert(0, new(-1, OpCode.Jump, store)); break;
            case "mutable-pointer": body.Add(new(-1, OpCode.Move, L("expose"), new AddressOf(pointer))); break;
            case "word-alias": case "unknown-alias":
                body.Add(new(-1, OpCode.Move, alias, pointer) { IntegerMoveWidth = shape == "word-alias" ? 32 : 0 }); store.SetOperand(0, new MemoryOperand(alias)); break;
            case "unknown-source": value.Type = null; break;
        }
        body.Add(store); body.Add(new(-1, OpCode.Return)); method.ParameterLocals = []; Graph(method, body);
        var operands = store.Operands.ToArray(); var descriptor = store.NativeMemoryAccess;
        PointerStoreFolding.Run(method);
        Assert.That(store.OpCode, Is.EqualTo(OpCode.Move)); Assert.That(store.Operands.ToArray(), Is.EqualTo(operands)); Assert.That(store.NativeMemoryAccess, Is.SameAs(descriptor));
        if (shape is "word-alias" or "unknown-alias")
        {
            SsaSimplifier.Run(method); PointerStoreFolding.Run(method);
            Assert.That(store.OpCode, Is.EqualTo(OpCode.Move), "width proof cannot be erased by SSA copy propagation");
            SsaForm.Remove(method); CopyCoalescer.Run(method); Simplifier.Simplify(method); PointerStoreFolding.Run(method);
            Assert.That(store.OpCode, Is.EqualTo(OpCode.Move), "late cleanup cannot turn a truncated address into &cell");
        }
    }

    [TestCase(false, false)] [TestCase(false, true)] [TestCase(true, false)] [TestCase(true, true)]
    public void BoxReadsCurrentStorageAfterAWholeWrite(bool frame, bool branch)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "BoxStorage" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static, t.SystemInt64Type, t.SystemInt64Type, t.SystemBooleanType);
        var first = L(method.Parameters[0].ParameterName, t.SystemInt64Type); var second = L(method.Parameters[1].ParameterName, t.SystemInt64Type);
        var skip = L(method.Parameters[2].ParameterName, t.SystemBooleanType); var slot = L("cell", t.SystemInt64Type);
        if (frame) slot.Register = new Register(null, "stack_-40");
        var pointer = L("pointer"); var result = L("result", t.SystemObjectType);
        var box = new Instruction(-1, OpCode.Box, result, t.SystemInt64Type, new AddressOf(slot));
        List<Instruction> body = [Access(slot, first, t.SystemInt64Type), new(-1, OpCode.Move, pointer, new AddressOf(slot))];
        if (branch) body.Add(new(-1, OpCode.ConditionalJump, box, skip));
        body.Add(Access(new MemoryOperand(pointer), second, t.SystemInt64Type)); body.Add(box); body.Add(new(-1, OpCode.Return, result));
        method.ParameterLocals = [first, second, skip]; Graph(method, body);
        PointerStoreFolding.Run(method);
        for (var i = 0; i < 2; i++) { FrameScalarBoxRecovery.Run(method); BoxValueRecovery.Run(method); Cleanup(method); }
        var generated = new AggregateExecutionHarness(_app).Emit(method); var run = generated.GetMethod("Run")!;
        var random = new Random(351);
        for (var trial = 0; trial < 3000; trial++)
        {
            var a = random.NextInt64(long.MinValue, long.MaxValue); var b = random.NextInt64(long.MinValue, long.MaxValue); var bypass = trial % 2 == 0;
            Assert.That(run.Invoke(null, [a, b, bypass]), Is.EqualTo(branch && bypass ? a : b));
        }
    }

    [Test]
    public void MutableStorageNeverBecomesASingleDefinitionInThePatternContext()
    {
        var type = _app.SystemTypes.SystemInt64Type; var owner = Record(type, type);
        var method = new InjectedMethodAnalysisContext(owner, "Context", type, MethodAttributes.Static, []);
        var slot = L("cell", type); var initial = L("initial", type); var pointer = L("pointer"); var changed = L("changed", type);
        var initializer = Access(slot, initial, type); var write = Access(new MemoryOperand(pointer), changed, type);
        var use = new Instruction(-1, OpCode.Return, slot);
        method.ParameterLocals = []; Graph(method, [initializer, new(-1, OpCode.Move, pointer, new AddressOf(slot)), write, use]);
        var context = new MatchContext(method);
        PointerStoreFolding.Run(method);
        // An existing context must also forget the initializer when notified of the new storage effect.
        context.Rewrote(write); context.Rewrote(initializer); context.Current = use;
        Assert.That(context.Definitions.ContainsKey(slot), Is.False); Assert.That(context.Definition(slot), Is.Null); Assert.That(context.Root(slot), Is.SameAs(slot));
        context = new MatchContext(method) { Current = use };
        Assert.That(context.Definitions.ContainsKey(slot), Is.False); Assert.That(context.Definition(slot), Is.Null); Assert.That(context.Root(slot), Is.SameAs(slot));
    }
}
