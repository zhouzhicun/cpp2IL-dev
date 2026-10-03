using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public static class StackCallObserver
{
    public static int Calls;
    public static object?[] Values = [];
    public static object? Result;
    public static Exception? Failure;
    public static object? Record(object?[] values)
    {
        Calls++; Values = values;
        if (Failure != null) throw Failure;
        return Result;
    }
}

public class RawStackArgumentRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static Register R(string name) => new(null, name);
    private InjectedTypeAnalysisContext Owner() => new(_app.Assemblies.First(), "Independent", "StackCalls" + Guid.NewGuid().ToString("N"), _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
    private TypeAnalysisContext Value(TypeAnalysisContext scalar, int count)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Payload" + Guid.NewGuid().ToString("N"), _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < count; i++) owner.InjectFieldContext("Part" + i, scalar, FieldAttributes.Public);
        return new GenericInstanceTypeAnalysisContext(owner, []);
    }
    private void Arm64(Action action)
    {
        var original = _app.InstructionSet;
        try { _app.InstructionSet = new NewArmV8InstructionSet(); action(); }
        finally { _app.InstructionSet = original; }
    }
    private static Instruction Store(int offset, IOperand source, int width, bool floating) => new(-1, OpCode.Move, new StackOffset(offset), source)
        { MemoryAccessSize = width, NativeMemoryAccess = new(width, width <= 4 ? 32 : 64, false, floating, false) };
    private sealed record Fixture(MethodAnalysisContext Caller, MethodAnalysisContext Callee, Instruction Call,
        List<Instruction> Body, TypeAnalysisContext[] Leaves, int[] Counts, List<Instruction> Stores, int FirstStackLeaf);

    private Fixture Build(string shape, string flow)
    {
        var t = _app.SystemTypes; var owner = Owner();
        TypeAnalysisContext[] types = shape switch
        {
            "reference" => [.. Enumerable.Repeat(t.SystemInt64Type, 8), t.SystemObjectType, t.SystemSingleType, t.SystemDoubleType],
            "narrow" => [.. Enumerable.Repeat(t.SystemInt64Type, 8), t.SystemInt32Type, t.SystemDoubleType, t.SystemInt64Type],
            "floating" => [.. Enumerable.Repeat(t.SystemSingleType, 8), t.SystemDoubleType, t.SystemInt32Type, t.SystemObjectType],
            "hfa32" => [.. Enumerable.Repeat(t.SystemSingleType, 7), Value(t.SystemSingleType, 3), t.SystemInt32Type, t.SystemSingleType],
            "hfa64" => [.. Enumerable.Repeat(t.SystemDoubleType, 6), Value(t.SystemDoubleType, 3), t.SystemInt64Type, t.SystemDoubleType],
            _ => [.. Enumerable.Repeat(t.SystemInt64Type, 7), Value(t.SystemInt64Type, 2), t.SystemInt64Type, t.SystemSingleType]
        };
        var counts = types.Select(type => type is GenericInstanceTypeAnalysisContext generic ? generic.GenericType.Fields.Count : 1).ToArray();
        var leaves = types.SelectMany(type => type is GenericInstanceTypeAnalysisContext generic ? generic.GenericType.Fields.Select(f => f.FieldType) : [type]).ToArray();
        // These positions are an independent oracle for the signatures above, including C.13 after a GP-pair spill.
        var firstStack = shape switch { "hfa32" or "pair" => 7, "hfa64" => 6, _ => 8 };
        var caller = owner.InjectMethodContext("Run", t.SystemObjectType, MethodAttributes.Static, [.. leaves, leaves[firstStack], t.SystemBooleanType]);
        var callee = owner.InjectMethodContext("Observe", t.SystemObjectType, MethodAttributes.Static, types);
        var input = Enumerable.Range(0, caller.Parameters.Count).Select(i => R("INPUT" + i)).ToArray(); caller.ParameterOperands = input.Cast<IOperand>().ToList(); caller.AnalysisWarnings = [];
        List<Instruction> body = [new(-1, OpCode.ShiftStack, new Immediate(-192))]; var stores = new List<Instruction>();
        var stackBase = flow == "tail" ? 192 : 0;
        var locations = new List<(bool Stack, bool Float, int Offset)>();
        switch (shape)
        {
            case "reference": for (var i = 0; i < 8; i++) locations.Add((false, false, i)); locations.AddRange([(true, false, 0), (false, true, 0), (false, true, 1)]); break;
            case "narrow": for (var i = 0; i < 8; i++) locations.Add((false, false, i)); locations.AddRange([(true, false, 0), (false, true, 0), (true, false, 8)]); break;
            case "floating": for (var i = 0; i < 8; i++) locations.Add((false, true, i)); locations.AddRange([(true, true, 0), (false, false, 0), (false, false, 1)]); break;
            case "hfa32": for (var i = 0; i < 7; i++) locations.Add((false, true, i)); locations.AddRange([(true, true, 0), (true, true, 4), (true, true, 8), (false, false, 0), (true, true, 16)]); break;
            case "hfa64": for (var i = 0; i < 6; i++) locations.Add((false, true, i)); locations.AddRange([(true, true, 0), (true, true, 8), (true, true, 16), (false, false, 0), (true, true, 24)]); break;
            default: for (var i = 0; i < 7; i++) locations.Add((false, false, i)); locations.AddRange([(true, false, 0), (true, false, 8), (true, false, 16), (false, true, 0)]); break;
        }
        for (var i = 0; i < leaves.Length; i++)
        {
            var location = locations[i];
            if (location.Stack)
            {
                var width = leaves[i] == t.SystemInt32Type || leaves[i] == t.SystemSingleType ? 4 : 8;
                var store = Store(stackBase + location.Offset, input[i], width, location.Float); stores.Add(store);
                if (flow != "branch" || i != firstStack) body.Add(store);
            }
            else body.Add(new(-1, OpCode.Move, R((location.Float ? "V" : "X") + location.Offset), input[i]));
        }
        var call = new Instruction(-1, flow == "tail" ? OpCode.IndirectJump : flow == "branch" ? OpCode.IndirectCall : OpCode.Call,
            new List<IOperand> { callee, R("X0") }.Concat(Enumerable.Range(0, 8).Select(i => (IOperand)R("X" + i)))
                .Concat(Enumerable.Range(0, 8).Select(i => (IOperand)R("V" + i))).ToList()) { CallArgumentLayout = CallArgumentLayout.NativeRegisters };
        if (flow == "branch")
        {
            var original = stores[0]; var other = Store(stackBase, input[^2], original.MemoryAccessSize, original.NativeMemoryAccess!.Floating);
            body.Add(new(-1, OpCode.ConditionalJump, other, input[^1])); body.Add(original); body.Add(new(-1, OpCode.Jump, call)); body.Add(other);
        }
        if (flow == "tail") body.Add(new(-1, OpCode.ShiftStack, new Immediate(192)));
        body.Add(call);
        if (flow != "tail") { body.Add(new(-1, OpCode.ShiftStack, new Immediate(192))); body.Add(new(-1, OpCode.Return, R("X0"))); }
        Refresh(caller, body);
        return new(caller, callee, call, body, leaves, counts, stores, firstStack);
    }
    private static void Refresh(MethodAnalysisContext caller, List<Instruction> body)
    {
        foreach (var instruction in body.Where(i => i.OpCode is OpCode.Jump or OpCode.ConditionalJump))
            if (instruction.Operands[0] is Block b) instruction.SetOperand(0, b.Instructions[0]);
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        caller.ControlFlowGraph = new(body);
    }
    private void Analyze(Fixture f, string flow)
    {
        Arm64(() =>
        {
            StackAnalyzer.Analyze(f.Caller);
            f.Caller.DominatorInfo = new(f.Caller.ControlFlowGraph!); SsaForm.Build(f.Caller); LocalVariables.CreateAll(f.Caller);
            LocalVariables.ResolveTypesAndFields(f.Caller); SsaSimplifier.Run(f.Caller); DeadCodeEliminator.Run(f.Caller);
            if (flow == "plain") RawHfaArgumentRecovery.Remap(f.Caller, f.Call, f.Callee);
            else
            {
                var block = f.Caller.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(f.Call));
                InterfaceDispatchRecovery.RewriteDispatch(f.Caller, f.Call, block, new(f.Callee, f.Call, block, f.Call, new("lookup", R("LOOKUP"))), []);
            }
            CallArgumentTrimmer.Run(f.Caller);
        });
    }

    [Test]
    public void ExecutedCallsReceiveEveryRegisterAndStackArgument([Values("reference", "narrow", "floating", "hfa32", "hfa64", "pair")] string shape,
        [Values("plain", "branch", "tail")] string flow)
    {
        var f = Build(shape, flow); Analyze(f, flow);
        Assert.That(f.Call.CallArgumentLayout, Is.EqualTo(CallArgumentLayout.Signature));
        Assert.That(f.Call.Operands.Count, Is.EqualTo(f.Callee.Parameters.Count + 2));
        HfaValueRecovery.Run(f.Caller); LocalVariables.PropagateTypes(f.Caller); SsaForm.Remove(f.Caller); CopyCoalescer.Run(f.Caller);
        Simplifier.Simplify(f.Caller); DeadCodeEliminator.Run(f.Caller); LocalVariables.RemoveUnused(f.Caller);
        var harness = new AggregateExecutionHarness(_app); var target = harness.Method(f.Callee); target.CilMethodBody = new CilMethodBody(); var il = target.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldc_I4, f.Callee.Parameters.Count); il.Add(CilOpCodes.Newarr, target.DeclaringModule!.CorLibTypeFactory.Object.Type);
        for (var p = 0; p < f.Callee.Parameters.Count; p++)
        {
            il.Add(CilOpCodes.Dup); il.Add(CilOpCodes.Ldc_I4, p); il.Add(CilOpCodes.Ldarg, target.Parameters[p]);
            if (f.Callee.Parameters[p].ParameterType.IsValueType) il.Add(CilOpCodes.Box, target.Signature!.ParameterTypes[p].ToTypeDefOrRef());
            il.Add(CilOpCodes.Stelem_Ref);
        }
        il.Add(CilOpCodes.Call, target.DeclaringModule.DefaultImporter.ImportMethod(typeof(StackCallObserver).GetMethod("Record")!)); il.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Caller).GetMethod("Run")!; var random = new Random(379);
        long[] edges = [0, long.MinValue, -1, long.MaxValue, int.MinValue, 0x7fc00042, 0x7f800000, 0x7ff8000000000042, 0x7ff0000000000000, 1];
        for (var trial = 0; trial < 3000; trial++)
        {
            object? Input(TypeAnalysisContext type, int lane)
            {
                var bits = trial < edges.Length ? edges[(trial + lane) % edges.Length] : random.NextInt64(long.MinValue, long.MaxValue);
                return type.FullName switch { "System.Single" => BitConverter.Int32BitsToSingle((int)bits), "System.Double" => BitConverter.Int64BitsToDouble(bits),
                    "System.Int32" => (int)bits, "System.Int64" => bits, _ => trial % 7 == 0 ? null : new object() };
            }
            var original = f.Leaves.Select((type, lane) => Input(type, lane)).ToArray(); var alternate = Input(f.Leaves[f.FirstStackLeaf], 3); var choose = trial % 2 == 0;
            var expected = original.ToArray(); if (flow == "branch" && choose) expected[f.FirstStackLeaf] = alternate;
            var failure = trial % 41 == 0 ? new InvalidOperationException("callee") : null; StackCallObserver.Calls = 0; StackCallObserver.Failure = failure; StackCallObserver.Result = new object();
            object? returned = null; Exception? caught = null;
            try { returned = run.Invoke(null, [.. original, alternate, choose]); } catch (TargetInvocationException e) { caught = e.InnerException; }
            Assert.That(caught, Is.SameAs(failure)); Assert.That(StackCallObserver.Calls, Is.EqualTo(1));
            Assert.That(StackCallObserver.Values.Length, Is.EqualTo(f.Counts.Length)); var at = 0;
            for (var p = 0; p < f.Counts.Length; p++)
            {
                var actual = f.Counts[p] == 1 ? new[] { StackCallObserver.Values[p] }
                    : StackCallObserver.Values[p]!.GetType().GetFields().OrderBy(field => field.Name).Select(field => field.GetValue(StackCallObserver.Values[p])).ToArray();
                foreach (var value in actual)
                {
                    if (f.Leaves[at].IsValueType) Assert.That(AggregateExecutionHarness.Bits(value!), Is.EqualTo(AggregateExecutionHarness.Bits(expected[at]!)), $"{shape}/{flow} lane {at}");
                    else Assert.That(value, Is.SameAs(expected[at])); at++;
                }
            }
            Assert.That(at, Is.EqualTo(expected.Length)); if (failure == null) Assert.That(returned, Is.SameAs(StackCallObserver.Result));
        }
    }

    [TestCase("missing")] [TestCase("narrow")] [TestCase("overlap")] [TestCase("ordered")] [TestCase("unknown-width")]
    [TestCase("wrong-register-width")] [TestCase("mismatched-width")] [TestCase("wrong-representation")]
    [TestCase("intervening-call")] [TestCase("unknown-write")] [TestCase("address-escape")] [TestCase("bypass")]
    public void UnprovedStackBytesNeverBecomeManagedArguments(string reason)
    {
        var f = Build("reference", "plain"); var store = f.Stores[0]; var callAt = f.Body.IndexOf(f.Call);
        switch (reason)
        {
            case "missing": f.Body.Remove(store); break;
            case "narrow": store.MemoryAccessSize = 4; store.NativeMemoryAccess = new(4, 32, false, false, false); break;
            case "overlap": f.Body.Insert(callAt, Store(4, R("POISON"), 4, false)); break;
            case "ordered": store.NativeMemoryAccess = store.NativeMemoryAccess! with { Ordered = true }; break;
            case "unknown-width": store.MemoryAccessSize = 0; store.NativeMemoryAccess = null; break;
            case "wrong-register-width": store.NativeMemoryAccess = store.NativeMemoryAccess! with { RegisterWidth = 32 }; break;
            case "mismatched-width": store.NativeMemoryAccess = store.NativeMemoryAccess! with { ByteCount = 4 }; break;
            case "wrong-representation": store.NativeMemoryAccess = store.NativeMemoryAccess! with { Floating = true }; break;
            case "intervening-call": f.Body.Insert(callAt, new(-1, OpCode.Call, new Immediate(123), R("UNUSED"))); break;
            case "unknown-write": f.Body.Insert(callAt, new(-1, OpCode.Move, new MemoryOperand { Base = R("POINTER") }, R("VALUE")) { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) }); break;
            case "address-escape": f.Body.Insert(callAt, new(-1, OpCode.Move, R("ESCAPED"), new AddressOf(new StackOffset(0)))); break;
            case "bypass": f.Body.Insert(f.Body.IndexOf(store), new(-1, OpCode.ConditionalJump, f.Call, R("INPUT" + (f.Caller.Parameters.Count - 1)))); break;
        }
        Refresh(f.Caller, f.Body);
        Arm64(() =>
        {
            StackAnalyzer.Analyze(f.Caller); f.Caller.DominatorInfo = new(f.Caller.ControlFlowGraph!); SsaForm.Build(f.Caller); LocalVariables.CreateAll(f.Caller);
            RawHfaArgumentRecovery.Remap(f.Caller, f.Call, f.Callee); CallArgumentTrimmer.Run(f.Caller);
        });
        Assert.That(f.Call.CallArgumentLayout, Is.EqualTo(CallArgumentLayout.NativeRegisters));
        Assert.That(f.Call.Operands.Count, Is.GreaterThanOrEqualTo(18));
        Assert.That(f.Caller.ControlFlowGraph!.Instructions.Any(i => i.OpCode is OpCode.PackFloatAggregate or OpCode.PackIntegerPair), Is.False);
    }

    [Test]
    public void RawPositionsCannotSupplySignatureTypesOrFloatConstants()
    {
        var t = _app.SystemTypes; var owner = Owner(); var caller = owner.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Static);
        var target = owner.InjectMethodContext("Observe", t.SystemVoidType, MethodAttributes.Static, t.SystemSingleType, new ByRefTypeAnalysisContext(t.SystemInt64Type));
        var wrong = new LocalVariable("wrong", R("X0")); var addressed = new LocalVariable("cell", R("CELL"));
        var operands = new List<IOperand> { target, wrong, new AddressOf(addressed) }; operands.AddRange(Enumerable.Repeat<IOperand>(new Immediate(7), 14));
        var call = new Instruction(0, OpCode.CallVoid, operands) { CallArgumentLayout = CallArgumentLayout.NativeRegisters };
        caller.ControlFlowGraph = new([call, new(1, OpCode.Return)]); caller.Locals = [wrong, addressed];
        Assert.That(CallPrototypeInferrer.Run(caller), Is.False); Assert.That(LocalVariables.TypeAddressedLocals(caller), Is.False);
        Assert.That(wrong.Type, Is.Null); Assert.That(addressed.Type, Is.Null);
        call.SetOperand(1, new Immediate(0)); FloatLiteralRecovery.Run(caller); Assert.That(call.Operands[1], Is.TypeOf<Immediate>());
        var context = InferenceContext.Build(caller); Assert.That(context.ReadByNonPhi.Contains(wrong), Is.False);
        var fp = new LocalVariable("fp", R("V7")); call.SetOperand(16, fp); context = InferenceContext.Build(caller);
        Assert.That(context.ReadByNonPhi.Contains(fp), Is.True);
    }

    [Test]
    public void HigherFrameContextStoresDoNotInventOutgoingArguments([Values(8, 16, 24)] int firstContextOffset, [Values(false, true)] bool conditional)
    {
        var t = _app.SystemTypes; var owner = Owner();
        var caller = owner.InjectMethodContext("Run", t.SystemObjectType, MethodAttributes.Static, t.SystemObjectType, t.SystemBooleanType);
        var producer = owner.InjectMethodContext("Produce", t.SystemObjectType, MethodAttributes.Static, t.SystemObjectType);
        caller.ParameterOperands = [R("INPUT"), R("CHOICE")]; caller.AnalysisWarnings = [];
        var produce = new Instruction(-1, OpCode.IndirectCall, new List<IOperand> { R("TARGET"), R("X0"), R("INPUT") }
            .Concat(Enumerable.Repeat<IOperand>(new Immediate(0), 15)).ToList()) { CallArgumentLayout = CallArgumentLayout.NativeRegisters };
        var raw = new Instruction(-1, OpCode.Call, new List<IOperand> { new Immediate(0x3330), R("X0") }
            .Concat(Enumerable.Repeat<IOperand>(new Immediate(0), 16)).ToList()) { CallArgumentLayout = CallArgumentLayout.NativeRegisters };
        var read = new Instruction(-1, OpCode.Move, R("RESULT"), new StackOffset(48));
        List<Instruction> body = [new(-1, OpCode.ShiftStack, new Immediate(-64)), produce, Store(48, R("X0"), 8, false),
            new(-1, OpCode.Move, R("X8"), new AddressOf(new StackOffset(48))),
            Store(firstContextOffset, new Immediate(0), 8, false), Store(firstContextOffset + 8, R("X8"), 8, false)];
        var contextScaffold = body.Skip(3).ToArray();
        if (conditional) body.Add(new(-1, OpCode.ConditionalJump, read, R("CHOICE")));
        body.AddRange([raw, read, new(-1, OpCode.ShiftStack, new Immediate(64)), new(-1, OpCode.Return, R("RESULT"))]);
        Refresh(caller, body);
        Arm64(() =>
        {
            StackAnalyzer.Analyze(caller); FramePointerDereference.Run(caller);
            caller.DominatorInfo = new(caller.ControlFlowGraph!); SsaForm.Build(caller); LocalVariables.CreateAll(caller);
            DeadCodeEliminator.Run(caller);
            // A later pass proves this helper has no observable body/stack arguments (e.g. runtime initialization).
            // Its speculative stack captures must not have erased a local through a false address escape in SSA.
            raw.OpCode = OpCode.Nop; raw.SetOperands();
            // The unused context has also been consumed by that recovery. No real consumer receives its address.
            foreach (var scaffold in contextScaffold) { scaffold.OpCode = OpCode.Nop; scaffold.SetOperands(); }
            DeadCodeEliminator.Run(caller);
            produce.OpCode = OpCode.Call; produce.SetOperand(0, producer); RawHfaArgumentRecovery.Remap(caller, produce, producer);
            CallArgumentTrimmer.Run(caller);
            LocalVariables.ResolveTypesAndFields(caller); SsaSimplifier.Run(caller); DeadCodeEliminator.Run(caller);
            SsaForm.Remove(caller); CopyCoalescer.Run(caller); LocalVariables.RemoveUnused(caller);
        });
        var harness = new AggregateExecutionHarness(_app); var binding = harness.Method(producer); binding.CilMethodBody = new CilMethodBody();
        binding.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); binding.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(caller).GetMethod("Run")!;
        for (var trial = 0; trial < 3000; trial++)
        {
            object? value = trial % 11 == 0 ? null : new object();
            Assert.That(run.Invoke(null, [value, trial % 2 == 0]), Is.SameAs(value));
        }
    }
}
