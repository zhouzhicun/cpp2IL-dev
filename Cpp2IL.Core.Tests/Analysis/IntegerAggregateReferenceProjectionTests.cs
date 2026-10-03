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
using Cpp2IL.Core.InstructionSets;
using Disarm;
using AField = AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes;

namespace Cpp2IL.Core.Tests.Analysis;
public class IntegerAggregateReferenceProjectionTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private GenericInstanceTypeAnalysisContext Record(params TypeAnalysisContext[] fields)
    {
        var type = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Unrelated", "Value" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < fields.Length; i++) type.InjectFieldContext("Part" + i, fields[i], FieldAttributes.Public);
        return new(type, []);
    }
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    [TestCase("same", true)] [TestCase("different", false)] [TestCase("void", false)] [TestCase("hfa", false)]
    public void SharedCallAddressesRequireAgreementOnTheReturnType(string shape, bool expected)
    {
        var t = _app.SystemTypes; var type = Record(t.SystemStringType, t.SystemInt64Type);
        var other = shape switch { "same" => type, "void" => t.SystemVoidType,
            "hfa" => Record(t.SystemSingleType, t.SystemSingleType, t.SystemSingleType, t.SystemSingleType), _ => Record(t.SystemStringType, t.SystemInt64Type) };
        var first = new InjectedMethodAnalysisContext(type, "First", type, MethodAttributes.Static, []);
        var second = new InjectedMethodAnalysisContext(type, "Second", other, MethodAttributes.Static, []);
        var caller = new InjectedMethodAnalysisContext(type, "Caller", t.SystemVoidType, MethodAttributes.Static, []);
        const ulong target = 0x18000100;
        var native = Disassembler.Disassemble(BitConverter.GetBytes(0x94000040U), 0x18000000).ToList();
        var body = new List<Instruction>();
        try
        {
            _app.MethodsByAddress.Add(target, [first, second]);
            new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], caller);
            Assert.That(body.Count(i => i.IntegerAggregateLowLaneType != null), Is.EqualTo(expected ? 1 : 0));
            var anchor = body.Single(i => i.OpCode == OpCode.Move && i.Operands[0] is Register { Name: "X0" });
            Assert.That(typeof(Instruction).GetField("IntegerAggregateReturnCall")?.GetValue(anchor),
                Is.SameAs(body.Single(i => i.OpCode == OpCode.Call)), "retain the producing call without claiming candidate type agreement");
        }
        finally { _app.MethodsByAddress.Remove(target); }
    }
    private sealed record Fixture(MethodAnalysisContext Method, MethodAnalysisContext Producer, MethodAnalysisContext Whole, MethodAnalysisContext Echo,
        LocalVariable Input, LocalVariable Low, LocalVariable Alias, LocalVariable Array, Instruction Anchor, Instruction Copy, Instruction Use, List<Instruction> Body);
    private Fixture Build(string shape, bool nested)
    {
        var t = _app.SystemTypes; var type = Record(nested ? Record(t.SystemStringType) : t.SystemStringType, t.SystemInt64Type);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Unrelated", "Uses" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var check = shape is "null" or "not-null" or "reverse-null";
        var method = owner.InjectMethodContext("Run", check ? t.SystemBooleanType : shape == "object" ? t.SystemObjectType : t.SystemStringType,
            MethodAttributes.Public | MethodAttributes.Static, type, t.SystemStringType, new SzArrayTypeAnalysisContext(t.SystemStringType));
        var producer = owner.InjectMethodContext("Produce", type, MethodAttributes.Public | MethodAttributes.Static, type);
        var whole = owner.InjectMethodContext("Observe", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, type);
        var echo = shape == "constructor" ? owner.InjectMethodContext(".ctor", t.SystemVoidType, MethodAttributes.Public, t.SystemStringType)
            : owner.InjectMethodContext("Echo", t.SystemStringType, MethodAttributes.Public | MethodAttributes.Static, t.SystemStringType);
        var input = L(method.Parameters[0].ParameterName, type); var replacement = L(method.Parameters[1].ParameterName, t.SystemStringType);
        var array = L(method.Parameters[2].ParameterName, method.Parameters[2].ParameterType);
        var produced = L("produced", type); var low = L("low", type); var alias = L("alias", type); var result = L("result", method.ReturnType);
        var anchor = new Instruction(-1, OpCode.Move, low, produced) { Address = 0x8000, IntegerAggregateLowLaneType = type };
        var copy = new Instruction(-1, OpCode.Move, alias, low) { IntegerMoveWidth = 64, Address = 0x8004 };
        List<Instruction> body = [new(-1, OpCode.Call, producer, produced, input) { Address = 0x8000 }, anchor, copy];
        // Mutate the original return storage after its low lane was copied. Both reference and whole-value
        // consumers of the copy must retain the original values, including reference identity.
        var first = GenericInstanceFieldLayout.Layout(type, 8).Single(f => f.Offset == 0);
        var mutationOwner = produced; var mutationField = first.Field;
        if (nested)
        {
            var pointer = L("nestedAddress", new ByRefTypeAnalysisContext(first.Type));
            body.Add(new(-1, OpCode.Move, pointer, new AddressOf(new FieldReference(first.Field, produced, 0))));
            mutationOwner = pointer; mutationField = GenericInstanceFieldLayout.Layout(first.Type, 8).Single().Field;
        }
        body.Add(new(-1, OpCode.Move, new FieldReference(mutationField, mutationOwner, 0), replacement));
        body.Add(new(-1, OpCode.CallVoid, whole, low));
        Instruction use;
        if (check)
        {
            use = new(-1, shape == "not-null" ? OpCode.CheckNotEqual : OpCode.CheckEqual,
                shape == "reverse-null" ? [result, new Immediate(0), alias] : [result, alias, new Immediate(0)]) { IntegerComparisonWidth = 64 };
            body.Add(use); body.Add(new(-1, OpCode.Return, result));
        }
        else if (shape == "call")
        { use = new(-1, OpCode.Call, echo, result, alias); body.Add(use); body.Add(new(-1, OpCode.Return, result)); }
        else if (shape is "field" or "constructor")
        {
            var field = owner.InjectFieldContext("Stored", t.SystemStringType, FieldAttributes.Public | (shape == "field" ? FieldAttributes.Static : 0));
            var holder = L("holder", owner);
            use = shape == "field" ? new(-1, OpCode.Move, new FieldReference(field, holder, 0), alias)
                : new(-1, OpCode.ConstructObject, holder, echo, alias);
            body.Add(use); body.Add(new(-1, OpCode.Move, result, new FieldReference(field, holder, 0))); body.Add(new(-1, OpCode.Return, result));
        }
        else if (shape == "array")
        {
            use = new(-1, OpCode.Move, new ArrayAccess(array, new Immediate(0)), alias)
                { Address = 0x8020, MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
            body.Add(use); body.Add(new(-1, OpCode.Return, new StringLiteral("unused")));
        }
        else { use = new(-1, OpCode.Return, alias); body.Add(use); }
        method.ParameterLocals = [input, replacement, array]; method.AnalysisWarnings = [];
        var f = new Fixture(method, producer, whole, echo, input, low, alias, array, anchor, copy, use, body); Refresh(f); return f;
    }
    private static void Refresh(Fixture f)
    {
        for (var i = 0; i < f.Body.Count; i++) f.Body[i].Index = i;
        f.Method.ControlFlowGraph = new ISILControlFlowGraph(f.Body);
        f.Method.Locals = f.Body.SelectMany(MatchContext.ReadLocals).Concat(f.Body.Select(i => i.Destination).OfType<LocalVariable>()).Concat(f.Method.ParameterLocals).Distinct().ToList();
    }
    private static object Make(Type type, string? text, long number)
    {
        var value = Activator.CreateInstance(type)!;
        foreach (var field in type.GetFields()) field.SetValue(value, field.FieldType == typeof(string) ? text : field.FieldType == typeof(long) ? number : Make(field.FieldType, text, number));
        return value;
    }
    private static object? First(object value)
    {
        var field = value.GetType().GetFields()[0]; var first = field.GetValue(value);
        return field.FieldType == typeof(string) ? first : First(first!);
    }
    [TestCase("return", false)] [TestCase("return", true)] [TestCase("call", false)] [TestCase("call", true)]
    [TestCase("object", false)] [TestCase("object", true)] [TestCase("array", false)] [TestCase("array", true)]
    [TestCase("null", false)] [TestCase("null", true)] [TestCase("not-null", false)] [TestCase("not-null", true)]
    [TestCase("reverse-null", false)] [TestCase("reverse-null", true)]
    [TestCase("field", false)] [TestCase("field", true)] [TestCase("constructor", false)] [TestCase("constructor", true)]
    public void GeneratedReferenceUsesPreserveOriginalLaneAndIndependentWholeValue(string shape, bool nested) => ExecuteReference(shape, nested, false);

    [TestCase("return", false)] [TestCase("return", true)] [TestCase("call", false)] [TestCase("call", true)]
    [TestCase("null", false)] [TestCase("null", true)]
    public void DeferredReferenceReturnPreservesIdentityAndLaterConsumers(string shape, bool nested) => ExecuteReference(shape, nested, true);

    private void ExecuteReference(string shape, bool nested, bool deferred)
    {
        var f = Build(shape, nested);
        if (deferred)
        {
            var call = f.Body[0]; f.Anchor.IntegerAggregateLowLaneType = null;
            typeof(Instruction).GetField("IntegerAggregateReturnCall")?.SetValue(f.Anchor, call);
            call.CallArgumentLayout = CallArgumentLayout.Signature;
            call.SetOperand(0, new Immediate(0x18000100));
            f.Method.ControlFlowGraph!.MergeCallBlocks();
            Assert.That(IntegerAggregateReferenceProjection.Run(f.Method), Is.False);
            SsaSimplifier.Run(f.Method); CopyCoalescer.Run(f.Method); Simplifier.Simplify(f.Method);
            call.SetOperand(0, f.Producer);
        }
        Assert.That(IntegerAggregateReferenceProjection.Run(f.Method), Is.True);
        Assert.That(IntegerAggregateReferenceProjection.Run(f.Method), Is.False);
        var late = new Instruction(-1, OpCode.Move, new ArrayAccess(f.Array, new Immediate(1)), deferred ? f.Low : f.Alias);
        var block = f.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(f.Use));
        block.Instructions.Insert(block.Instructions.IndexOf(f.Use), late);
        Assert.That(IntegerAggregateReferenceProjection.Run(f.Method), Is.True, "a reference consumer discovered in a later round remains eligible");
        for (var i = 0; i < 3; i++) { SsaSimplifier.Run(f.Method); DeadCodeEliminator.Run(f.Method); }
        CopyCoalescer.Run(f.Method); Simplifier.Simplify(f.Method); LocalVariables.RemoveUnused(f.Method);
        var harness = new AggregateExecutionHarness(_app);
        var identity = harness.Method(f.Producer); identity.CilMethodBody = new CilMethodBody();
        identity.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); identity.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var seen = new FieldDefinition("Seen", AField.Public | AField.Static, new FieldSignature(harness.Signature(f.Input.Type!))); harness.Owner.Fields.Add(seen);
        var observer = harness.Method(f.Whole); observer.CilMethodBody = new CilMethodBody();
        observer.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); observer.CilMethodBody.Instructions.Add(CilOpCodes.Stsfld, seen); observer.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        if (shape == "constructor")
        {
            var constructor = harness.Constructor(f.Echo); var il = constructor.CilMethodBody!.Instructions;
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1);
            il.Add(CilOpCodes.Stfld, constructor.DeclaringType!.Fields.Single(x => x.Name == "Stored")); il.Add(CilOpCodes.Ret);
        }
        else
        {
            var echo = harness.Method(f.Echo); echo.CilMethodBody = new CilMethodBody();
            echo.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); echo.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        var generated = harness.Emit(f.Method); var run = generated.GetMethod("Run")!; var random = new Random(342);
        for (var trial = 0; trial < 3000; trial++)
        {
            var text = trial % 5 == 0 ? null : new string((char)(trial + 1), trial % 11); var replacement = new string('z', trial % 7 + 1);
            var number = random.NextInt64(long.MinValue, long.MaxValue); var input = Make(run.GetParameters()[0].ParameterType, text, number);
            var array = new string?[2]; var actual = run.Invoke(null, [input, replacement, array]);
            if (shape is "null" or "reverse-null") Assert.That(actual, Is.EqualTo(text == null));
            else if (shape == "not-null") Assert.That(actual, Is.EqualTo(text != null));
            else if (shape == "array") Assert.That(array[0], Is.SameAs(text));
            else Assert.That(actual, Is.SameAs(text));
            Assert.That(array[1], Is.SameAs(text));
            var full = generated.GetField("Seen")!.GetValue(null)!;
            Assert.That(First(full), Is.SameAs(text)); Assert.That(full.GetType().GetFields().Last().GetValue(full), Is.EqualTo(number));
        }
    }
    [TestCase("no-origin")] [TestCase("word-copy")] [TestCase("unknown-copy")] [TestCase("memory-copy")]
    [TestCase("multiple-definitions")] [TestCase("mutable-low")] [TestCase("mutable-alias")] [TestCase("parameter")]
    [TestCase("frame")] [TestCase("wrong-type")] [TestCase("wrong-result")] [TestCase("ordered")]
    [TestCase("partial-store")] [TestCase("unknown-store")] [TestCase("word-compare")] [TestCase("no-dominance")] [TestCase("raw-call-layout")]
    [TestCase("unknown-transfer")] [TestCase("anchor-word")] [TestCase("anchor-memory")]
    public void MissingOriginWidthStorageOrConsumerProofLeavesInstructionsUnchanged(string shape)
    {
        var f = Build(shape is "ordered" or "partial-store" or "unknown-store" or "unknown-transfer" ? "array" : shape == "word-compare" ? "null" : shape == "raw-call-layout" ? "call" : "return", false);
        switch (shape)
        {
            case "no-origin": f.Anchor.IntegerAggregateLowLaneType = null; break;
            case "word-copy": f.Copy.IntegerMoveWidth = 32; break;
            case "unknown-copy": f.Copy.IntegerMoveWidth = 0; break;
            case "memory-copy": f.Copy.MemoryAccessSize = 8; break;
            case "multiple-definitions": f.Body.Insert(3, new(-1, OpCode.Move, f.Alias, f.Input)); break;
            case "mutable-low": f.Body.Insert(3, new(-1, OpCode.Move, L("exposed"), new AddressOf(f.Low))); break;
            case "mutable-alias": f.Body.Insert(3, new(-1, OpCode.Move, L("exposed"), new AddressOf(f.Alias))); break;
            case "parameter": f.Method.ParameterLocals.Add(f.Alias); break;
            case "frame": f.Alias.Register = new Register(null, "stack_80"); break;
            case "wrong-type": f.Anchor.IntegerAggregateLowLaneType = Record(_app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemStringType); break;
            case "wrong-result": f.Method.ReturnType = new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemByteType); break;
            case "ordered": f.Use.NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "partial-store": f.Use.MemoryAccessSize = 4; f.Use.NativeMemoryAccess = new(4, 32, false, false, false); break;
            case "unknown-store": f.Use.NativeMemoryAccess = null; break;
            case "unknown-transfer": f.Use.MemoryAccessSize = 0; f.Use.NativeMemoryAccess = null; break;
            case "anchor-word": f.Anchor.IntegerMoveWidth = 32; break;
            case "anchor-memory": f.Anchor.NativeMemoryAccess = new(8, 64, false, false, false); break;
            case "word-compare": f.Use.IntegerComparisonWidth = 32; break;
            case "no-dominance": f.Body.Insert(0, new(-1, OpCode.Jump, f.Use)); break;
            case "raw-call-layout": f.Use.AddOperands([new Immediate(0), new Immediate(1)]); break;
        }
        Refresh(f); var before = string.Join("\n", f.Method.ControlFlowGraph!.Instructions); var locals = f.Method.Locals.ToArray();
        Assert.That(IntegerAggregateReferenceProjection.Run(f.Method), Is.False);
        Assert.That(string.Join("\n", f.Method.ControlFlowGraph.Instructions), Is.EqualTo(before)); Assert.That(f.Method.Locals, Is.EqualTo(locals));
        if (shape is "word-copy" or "unknown-copy" or "memory-copy")
        {
            SsaSimplifier.Run(f.Method);
            Assert.That(IntegerAggregateReferenceProjection.Run(f.Method), Is.False, "copy forwarding cannot turn an unproved lane into a full reference");
            SsaForm.Remove(f.Method); CopyCoalescer.Run(f.Method); Simplifier.Simplify(f.Method);
            Assert.That(IntegerAggregateReferenceProjection.Run(f.Method), Is.False, "the proof barrier survives SSA removal and late cleanup");
            Assert.That(f.Copy.OpCode, Is.EqualTo(OpCode.Move));
            Assert.That(f.Anchor.IntegerAggregateLowLaneType, Is.Not.Null, "losing the origin is not a valid way to reject a later projection");
        }
    }

    [Test]
    public void CleanupPreservesLaneEvidenceAcrossCopyChains(
        [Values(0, 32, 64)] int width, [Values(false, true)] bool sameSlot,
        [Values("ssa", "coalescer", "simplifier", "all")] string cleanup)
    {
        var f = Build("return", false);
        // Without address escapes or a whole-value observer, provenance alone must keep the anchor.
        f.Body.RemoveAll(i => i.OpCode == OpCode.CallVoid || i.Operands[0] is FieldReference);
        var intermediate = L("intermediate", f.Low.Type);
        f.Copy.SetOperand(0, intermediate); f.Copy.IntegerMoveWidth = width;
        f.Body.Insert(f.Body.IndexOf(f.Copy) + 1, new(-1, OpCode.Move, f.Alias, intermediate) { IntegerMoveWidth = 64 });
        if (sameSlot)
        {
            intermediate.Register = f.Low.Register; f.Alias.Register = f.Low.Register;
            ((LocalVariable)f.Anchor.Operands[1]).Register = f.Low.Register;
        }
        Refresh(f);
        if (cleanup is "ssa" or "all") SsaSimplifier.Run(f.Method);
        if (cleanup == "all") SsaForm.Remove(f.Method);
        if (cleanup is "coalescer" or "all") CopyCoalescer.Run(f.Method);
        if (cleanup is "simplifier" or "all") Simplifier.Simplify(f.Method);
        Assert.That(f.Anchor.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(f.Anchor.IntegerAggregateLowLaneType, Is.Not.Null);
        if (width != 64) Assert.That(f.Copy.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(IntegerAggregateReferenceProjection.Run(f.Method), Is.EqualTo(width == 64));
    }
}
