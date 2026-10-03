using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class MutableValueArgumentCopyTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private GenericInstanceTypeAnalysisContext Record(params TypeAnalysisContext[] fields)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "MutableRecord" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < fields.Length; i++) owner.InjectFieldContext("Member" + i, fields[i], FieldAttributes.Public);
        return new GenericInstanceTypeAnalysisContext(owner, []);
    }
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private static LocalVariable Slot(int offset, int version = 0) => new("cell", new Register(null, $"stack_-{-offset:X}", version));
    private static Instruction Move(IOperand target, IOperand value, int width = 0, bool floating = false) => new(-1, OpCode.Move, target, value)
    {
        MemoryAccessSize = width,
        NativeMemoryAccess = width == 0 ? null : new(width, width <= 4 ? 32 : width == 16 ? 128 : 64, false, floating, false),
        IntegerMoveWidth = width == 0 ? 64 : 0
    };
    private sealed record Flow(MethodAnalysisContext Method, MethodAnalysisContext Callee, Instruction Call, LocalVariable Input,
        LocalVariable Alias, Instruction AliasCopy, Instruction Write, Instruction LaterWrite, List<Instruction> Loads, List<Instruction> Body,
        GenericInstanceTypeAnalysisContext Type, long FieldOffset, bool Nested);
    private Flow Build(bool nested, int size, int width, string kind = "float")
    {
        var t = _app.SystemTypes;
        var fields = nested ? new List<TypeAnalysisContext> { t.SystemInt64Type, Record(t.SystemSingleType, t.SystemSingleType), t.SystemStringType, t.SystemInt64Type }
            : new List<TypeAnalysisContext> { t.SystemSingleType, t.SystemSingleType, t.SystemInt64Type, t.SystemStringType, t.SystemInt64Type };
        if (size == 56) fields.AddRange([t.SystemInt64Type, t.SystemStringType, t.SystemDoubleType]);
        var type = Record([..fields]); Assert.That(TypeSizes.UnboxedSize(type, 8), Is.EqualTo(size));
        var owner = (InjectedTypeAnalysisContext)type.GenericType;
        var writtenType = kind == "integer" ? t.SystemInt64Type : kind == "reference" ? t.SystemStringType : t.SystemSingleType;
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static,
            type, writtenType, writtenType, t.SystemBooleanType);
        var callee = owner.InjectMethodContext("Observe", type, MethodAttributes.Public | MethodAttributes.Static, type, type);
        var args = method.Parameters.Select((p, i) => new LocalVariable(p.ParameterName, new Register(null, "X" + i), p.ParameterType)).ToArray();
        var alias1 = L("ALIAS1"); var alias = L("ALIAS2"); var copy = Move(alias, alias1);
        long fieldOffset = kind == "integer" ? nested ? 0 : 8 : kind == "reference" ? 16 : nested ? 12 : 4;
        var writeWidth = kind == "float" ? 4 : 8;
        var write = Move(new MemoryOperand(alias, null, fieldOffset, 0), args[1], writeWidth, kind == "float");
        var laterWrite = Move(new MemoryOperand(alias, null, fieldOffset, 0), args[2], writeWidth, kind == "float");
        var loads = new List<Instruction>(); var stores = new List<Instruction>(); var reloads = new List<Instruction>(); var finalStores = new List<Instruction>();
        for (var offset = 0; offset < size; offset += width)
        {
            var count = Math.Min(width, size - offset); var lane = L("LANE" + offset); var first = Slot(-256 + offset, 1); var second = L("RELOAD" + offset);
            loads.Add(Move(lane, new MemoryOperand(alias, null, offset, 0), count));
            stores.Add(Move(first, lane, count)); reloads.Add(Move(second, first, count)); finalStores.Add(Move(Slot(-128 + offset, 1), second, count));
        }
        // Non-monotonic load order mirrors scheduling without relying on a particular register sequence.
        loads.Reverse();
        var pointer = L("ARGUMENT"); var result = L("RESULT", type);
        var call = new Instruction(-1, OpCode.Call, callee, result, pointer, args[0]);
        List<Instruction> body = [Move(alias1, args[0]), copy, new(-1, OpCode.ConditionalJump, loads[0], args[3]), write,
            ..loads, laterWrite, ..stores, new(-1, OpCode.Jump, reloads[0]), ..reloads,
            Move(pointer, new AddressOf(Slot(-128, -1))), ..finalStores, call, new(-1, OpCode.Return, result)];
        method.ParameterOperands = args.Select(a => (IOperand)a.Register).ToList(); method.ParameterLocals = args.ToList(); method.AnalysisWarnings = [];
        var f = new Flow(method, callee, call, args[0], alias, copy, write, laterWrite, loads, body, type, fieldOffset, nested); Refresh(f); return f;
    }
    private static void Refresh(Flow f)
    {
        // CFG construction replaces instruction branch targets with blocks. Restore the concrete
        // target when rebuilding a mutated fixture, so refusal tests still exercise reachable calls.
        foreach (var instruction in f.Body)
            if (instruction.OpCode is OpCode.Jump or OpCode.ConditionalJump && instruction.Operands[0] is Block target)
                instruction.SetOperand(0, target.Instructions[0]);
        for (var i = 0; i < f.Body.Count; i++) f.Body[i].Index = i;
        f.Method.ControlFlowGraph = new ISILControlFlowGraph(f.Body);
        f.Method.Locals = f.Body.SelectMany(MatchContext.ReadLocals).Concat(f.Body.Select(i => i.Destination).OfType<LocalVariable>())
            .Concat(f.Method.ParameterLocals).Distinct().ToList();
    }
    private MethodInfo Emit(Flow f, bool current)
    {
        // The recovered field write must be visible before copy cleanup decides what is mutable.
        MetadataResolver.ResolveFieldOffsets(f.Method);
        for (var i = 0; i < 6; i++) DeadCodeEliminator.Run(f.Method);
        SsaSimplifier.Run(f.Method); SsaForm.Remove(f.Method); CopyCoalescer.Run(f.Method);
        Simplifier.Simplify(f.Method); DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Any(i => i.Operands.Any(o => o is MemoryOperand)), Is.False);
        var harness = new AggregateExecutionHarness(_app); var callee = harness.Method(f.Callee);
        callee.CilMethodBody = new CilMethodBody(); callee.CilMethodBody.Instructions.Add(current ? CilOpCodes.Ldarg_1 : CilOpCodes.Ldarg_0); callee.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        return harness.Emit(f.Method).GetMethod("Run")!;
    }
    [Test]
    public void UpdatedParameterAndEarlierValueSnapshotKeepSeparateStorage([Values(false, true)] bool nested,
        [Values(32, 56)] int size, [Values(8, 16)] int width, [Values(false, true)] bool current)
    {
        var f = Build(nested, size, width);
        Assert.That(FrameValueArgumentCopyRecovery.Run(f.Method), Is.True);
        Assert.That(f.Write.Operands[0], Is.TypeOf<FieldReference>());
        Assert.That(FrameValueArgumentCopyRecovery.Run(f.Method), Is.False);
        var run = Emit(f, current); var random = new Random(371 + size + width);
        for (var trial = 0; trial < 3000; trial++)
        {
            var input = Make(run.GetParameters()[0].ParameterType, random, trial); var initial = Leaves(input).ToArray();
            var before = Single(random, trial + 1); var after = Single(random, trial + 2); var skip = trial % 3 == 0;
            var result = run.Invoke(null, [input, before, after, skip])!; var actual = Leaves(result).ToArray();
            var changed = nested ? 2 : 1;
            for (var i = 0; i < actual.Length; i++)
                EqualLeaf(actual[i], i == changed ? current ? after : skip ? initial[i] : before : initial[i]);
            var preserved = Leaves(input).ToArray(); for (var i = 0; i < initial.Length; i++) EqualLeaf(preserved[i], initial[i]);
        }
    }
    [Test]
    public void IntegerAndReferenceWritesPreserveTheUpdatedWholeValue([Values("integer", "reference")] string kind,
        [Values(false, true)] bool nested, [Values(false, true)] bool current)
    {
        var f = Build(nested, 56, 8, kind);
        Assert.That(FrameValueArgumentCopyRecovery.Run(f.Method), Is.True);
        var run = Emit(f, current); var random = new Random(372);
        for (var trial = 0; trial < 3000; trial++)
        {
            var input = Make(run.GetParameters()[0].ParameterType, random, trial); var initial = Leaves(input).ToArray();
            object? before = kind == "integer" ? random.NextInt64(long.MinValue, long.MaxValue) : trial % 5 == 0 ? null : new string(("before" + trial).ToCharArray());
            object? after = kind == "integer" ? random.NextInt64(long.MinValue, long.MaxValue) : trial % 7 == 0 ? null : new string(("after" + trial).ToCharArray());
            var skip = trial % 3 == 0; var actual = Leaves(run.Invoke(null, [input, before, after, skip])).ToArray();
            var changed = kind == "reference" ? 3 : nested ? 0 : 2;
            for (var i = 0; i < actual.Length; i++) EqualLeaf(actual[i], i == changed ? current ? after : skip ? initial[i] : before : initial[i]);
            var preserved = Leaves(input).ToArray(); for (var i = 0; i < initial.Length; i++) EqualLeaf(preserved[i], initial[i]);
        }
    }

    [TestCase("missing-native")] [TestCase("unknown-width")] [TestCase("native-width")]
    [TestCase("ordered")] [TestCase("representation")] [TestCase("register-width")]
    [TestCase("partial-field")] [TestCase("cross-fields")] [TestCase("unknown-offset")]
    [TestCase("escaped")] [TestCase("narrow-alias")] [TestCase("memory-alias")]
    [TestCase("multiple-alias")] [TestCase("non-dominating-alias")] [TestCase("wrong-source-type")]
    public void UnprovedWritesCannotAuthorizeAnUpdatedValueSnapshot(string shape)
    {
        var f = Build(false, 32, 8); var write = f.Write;
        switch (shape)
        {
            case "missing-native": write.NativeMemoryAccess = null; break;
            case "unknown-width": write.MemoryAccessSize = 0; break;
            case "native-width": write.NativeMemoryAccess = new(8, 64, false, true, false); break;
            case "ordered": write.NativeMemoryAccess = new(4, 32, false, true, true); break;
            case "representation": write.NativeMemoryAccess = new(4, 32, false, false, false); break;
            case "register-width": write.NativeMemoryAccess = new(4, 64, false, true, false); break;
            case "partial-field": write.MemoryAccessSize = 2; write.NativeMemoryAccess = new(2, 32, false, true, false); break;
            case "cross-fields": write.MemoryAccessSize = 8; write.NativeMemoryAccess = new(8, 64, false, true, false); break;
            case "unknown-offset": write.SetOperand(0, new MemoryOperand(f.Alias, null, 100, 0)); break;
            case "escaped": f.Body.Insert(f.Body.IndexOf(write), new(-1, OpCode.CallVoid, new Immediate(1234), f.Alias)); break;
            case "narrow-alias": f.AliasCopy.IntegerMoveWidth = 32; break;
            case "memory-alias": f.AliasCopy.NativeMemoryAccess = new(8, 64, false, false, false); break;
            case "multiple-alias": f.Body.Insert(0, Move(f.Alias, new Immediate(0))); break;
            case "non-dominating-alias": f.Body.Remove(f.AliasCopy); f.Body.Insert(f.Body.IndexOf(write), f.AliasCopy); break;
            case "wrong-source-type": write.SetOperand(1, L("INTEGER", _app.SystemTypes.SystemInt32Type)); break;
        }
        Refresh(f); var old = f.Call.Operands[2];
        Assert.That(FrameValueArgumentCopyRecovery.Run(f.Method), Is.False);
        Assert.That(f.Call.Operands[2], Is.SameAs(old)); Assert.That(f.Write.Operands[0], Is.TypeOf<MemoryOperand>());
    }
    [TestCase("alias-integer")] [TestCase("object-as-string")] [TestCase("byref-as-string")] [TestCase("pointer-as-string")]
    public void NativeAddressOrIncompatibleReferenceBitsAreNotManagedFieldValues(string shape)
    {
        var f = Build(false, 56, 8, shape == "alias-integer" ? "integer" : "reference");
        var t = _app.SystemTypes;
        f.Write.SetOperand(1, shape switch
        {
            "alias-integer" => f.Alias,
            "object-as-string" => L("OBJECT", t.SystemObjectType),
            "byref-as-string" => L("BYREF", new ByRefTypeAnalysisContext(t.SystemStringType)),
            _ => L("POINTER", new PointerTypeAnalysisContext(t.SystemStringType))
        });
        Refresh(f);
        Assert.That(FrameValueArgumentCopyRecovery.Run(f.Method), Is.False);
        Assert.That(f.Write.Operands[0], Is.TypeOf<MemoryOperand>());
    }

    [TestCase(32, false)] [TestCase(16, false)] [TestCase(64, true)]
    public void NativeAddressCopyRejectionsSurviveEveryCopyCleanup(int width, bool memory)
    {
        var f = Build(false, 32, 8);
        f.AliasCopy.IntegerMoveWidth = width;
        if (memory) f.AliasCopy.NativeMemoryAccess = new(8, 64, false, false, false);
        Assert.That(FrameValueArgumentCopyRecovery.Run(f.Method), Is.False);
        SsaSimplifier.Run(f.Method);
        Assert.That(FrameValueArgumentCopyRecovery.Run(f.Method), Is.False);
        SsaForm.Remove(f.Method); CopyCoalescer.Run(f.Method); Simplifier.Simplify(f.Method);
        Assert.That(FrameValueArgumentCopyRecovery.Run(f.Method), Is.False);
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Contains(f.AliasCopy), Is.True);
        Assert.That(f.AliasCopy.IntegerMoveWidth, Is.EqualTo(width));
        Assert.That(f.AliasCopy.NativeMemoryAccess != null, Is.EqualTo(memory));
    }

    [TestCase("narrow-register")] [TestCase("partial-memory")] [TestCase("unknown-memory-width")]
    public void PartialDataLanesNeverBecomeCompleteValuesAfterCleanup(string shape)
    {
        var f = Build(false, 56, 8);
        var source = (LocalVariable)f.Loads[0].Operands[0]; var narrow = L("NARROW_LANE");
        var copy = Move(narrow, source); copy.IntegerMoveWidth = shape == "narrow-register" ? 32 : 64;
        if (shape == "partial-memory") { copy.MemoryAccessSize = 4; copy.NativeMemoryAccess = new(4, 32, false, false, false); }
        if (shape == "unknown-memory-width") copy.NativeMemoryAccess = new(8, 64, false, false, false);
        f.Body.Insert(f.Body.IndexOf(f.Loads[0]) + 1, copy);
        foreach (var instruction in f.Body.Where(i => i != copy && i is { OpCode: OpCode.Move, Operands: [LocalVariable, var value] } && value == source)) instruction.SetOperand(1, narrow);
        Refresh(f);
        Assert.That(FrameValueArgumentCopyRecovery.Run(f.Method), Is.False);
        SsaSimplifier.Run(f.Method);
        Assert.That(FrameValueArgumentCopyRecovery.Run(f.Method), Is.False);
        SsaForm.Remove(f.Method); CopyCoalescer.Run(f.Method); Simplifier.Simplify(f.Method);
        Assert.That(FrameValueArgumentCopyRecovery.Run(f.Method), Is.False);
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Contains(copy), Is.True);
        Assert.That(copy.Operands[1], Is.SameAs(source));
    }

    [Test]
    public void EarlierWholeValueCaptureIsNotAParameterAddressAlias()
    {
        var f = Build(false, 32, 8);
        var earlier = L("EARLIER_VALUE", f.Type);
        f.Body.Insert(0, new(-1, OpCode.Move, earlier, f.Input) { AggregateStoreSize = 32 });
        var field = f.Type.GenericType.Fields[1];
        var observed = L("EARLIER_FIELD", _app.SystemTypes.SystemSingleType);
        var read = new Instruction(-1, OpCode.Move, observed, new FieldReference(field, earlier, 4));
        f.Body.InsertRange(f.Body.IndexOf(f.Call) + 1,
            [read, new(-1, OpCode.Move, new FieldReference(field, (LocalVariable)f.Call.Operands[1], 4), observed)]);
        Refresh(f);
        Assert.That(FrameValueArgumentCopyRecovery.Run(f.Method), Is.True);
        Assert.That(((FieldReference)read.Operands[1]).Local, Is.SameAs(earlier));
        var run = Emit(f, false); var random = new Random(372);
        for (var trial = 0; trial < 3000; trial++)
        {
            var input = Make(run.GetParameters()[0].ParameterType, random, trial); var initial = Leaves(input).ToArray();
            var actual = Leaves(run.Invoke(null, [input, Single(random, trial + 1), Single(random, trial + 2), trial % 3 == 0])).ToArray();
            for (var i = 0; i < actual.Length; i++) EqualLeaf(actual[i], initial[i]);
            var preserved = Leaves(input).ToArray(); for (var i = 0; i < initial.Length; i++) EqualLeaf(preserved[i], initial[i]);
        }
    }

    private static float Single(Random random, int trial)
    {
        int[] edge = [0, int.MinValue, 0x7F800000, unchecked((int)0xFF800000), 0x7FC00001, 0x00800000, 1];
        return BitConverter.Int32BitsToSingle(trial % 3 == 0 ? edge[trial % edge.Length] : (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1));
    }
    private static object Make(Type type, Random random, int trial)
    {
        if (type == typeof(float)) return Single(random, trial);
        if (type == typeof(double)) return BitConverter.Int64BitsToDouble(random.NextInt64(long.MinValue, long.MaxValue));
        if (type == typeof(long)) return random.NextInt64(long.MinValue, long.MaxValue);
        if (type == typeof(string)) return trial % 7 == 0 ? null! : new string(("value" + trial).ToCharArray());
        var result = Activator.CreateInstance(type)!;
        foreach (var field in type.GetFields(BindingFlags.Public | BindingFlags.Instance)) field.SetValue(result, Make(field.FieldType, random, trial++));
        return result;
    }
    private static IEnumerable<object?> Leaves(object? value) => value == null || value is float or double or long or string ? [value]
        : value.GetType().GetFields(BindingFlags.Public | BindingFlags.Instance).SelectMany(f => Leaves(f.GetValue(value)));
    private static void EqualLeaf(object? actual, object? expected)
    {
        if (expected is float f) Assert.That(BitConverter.SingleToInt32Bits((float)actual!), Is.EqualTo(BitConverter.SingleToInt32Bits(f)));
        else if (expected is double d) Assert.That(BitConverter.DoubleToInt64Bits((double)actual!), Is.EqualTo(BitConverter.DoubleToInt64Bits(d)));
        else if (expected is long) Assert.That(actual, Is.EqualTo(expected));
        else Assert.That(actual, Is.SameAs(expected));
    }
}
