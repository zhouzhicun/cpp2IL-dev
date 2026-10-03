using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public static class RawCallObserver
{
    public static int Calls, Integer;
    public static float Single;
    public static double Double;
    public static long Long;
    public static object? Reference;
    public static Exception? Failure;
    public static object? Record(int integer, float single, object? reference, double number, long wide)
    {
        Calls++; Integer = integer; Single = single; Reference = reference; Double = number; Long = wide;
        if (Failure != null) throw Failure;
        return reference;
    }
}

public class RawCallArgumentLayoutTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static Register R(string name) => new(null, name);
    private InjectedTypeAnalysisContext Owner() => new(_app.Assemblies.First(), "Independent", "RawCalls" + Guid.NewGuid().ToString("N"), _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
    // Reflection lets the same test assembly execute against the frozen old Core: failures must describe
    // argument recovery, rather than aborting at a missing enum/property binding before analysis can run.
    private static void Layout(Instruction call, string name)
    {
        var property = typeof(Instruction).GetProperty("CallArgumentLayout");
        if (property != null) property.SetValue(call, Enum.Parse(property.PropertyType, name));
    }
    private static string? Layout(Instruction call) => typeof(Instruction).GetProperty("CallArgumentLayout")?.GetValue(call)?.ToString();
    private void Arm64(Action action)
    {
        var saved = _app.InstructionSet;
        try { _app.InstructionSet = new NewArmV8InstructionSet(); action(); }
        finally { _app.InstructionSet = saved; }
    }
    private static Instruction Raw(OpCode opcode, IOperand target, LocalVariable result, params IOperand[] banks)
    {
        var operands = new List<IOperand> { target };
        if (opcode != OpCode.CallVoid) operands.Add(result);
        operands.AddRange(banks);
        var call = new Instruction(-1, opcode, operands); Layout(call, "NativeRegisters"); return call;
    }
    private static IOperand[] Banks() => Enumerable.Range(0, 16).Select(i => (IOperand)new Immediate(700 + i)).ToArray();
    private static void Graph(MethodAnalysisContext caller, List<Instruction> body, LocalVariable[] parameters)
    {
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        caller.ControlFlowGraph = new(body); caller.ControlFlowGraph.MergeCallBlocks(); caller.AnalysisWarnings = [];
        caller.ParameterLocals = parameters.ToList(); caller.Locals = body.SelectMany(i => i.Operands).OfType<LocalVariable>().Concat(parameters).Distinct().ToList();
    }
    private static void Resolve(MethodAnalysisContext caller, Instruction call, MethodAnalysisContext callee, bool indirect)
    {
        if (indirect)
        {
            var block = caller.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(call));
            InterfaceDispatchRecovery.RewriteDispatch(caller, call, block, new(callee, call, block, call, new("lookup", R("LOOKUP"))), []);
        }
        else RawHfaArgumentRecovery.Remap(caller, call, callee);
        CallArgumentTrimmer.Run(caller);
    }
    private static void Cleanup(MethodAnalysisContext caller)
    {
        LocalVariables.PropagateTypes(caller); SsaForm.Remove(caller); CopyCoalescer.Run(caller);
        Simplifier.Simplify(caller); DeadCodeEliminator.Run(caller); LocalVariables.RemoveUnused(caller);
    }

    [Test]
    public void PositionSurvivesForwardedParametersAndCopies([Values("direct", "indirect", "void", "tail")] string kind, [Values(false, true)] bool copies)
    {
        var t = _app.SystemTypes; var owner = Owner();
        TypeAnalysisContext[] types = [t.SystemInt32Type, t.SystemSingleType, t.SystemObjectType, t.SystemDoubleType, t.SystemInt64Type];
        var caller = owner.InjectMethodContext("Run", t.SystemObjectType, MethodAttributes.Static, types);
        var callee = owner.InjectMethodContext("Observe", kind == "void" ? t.SystemVoidType : t.SystemObjectType, MethodAttributes.Static, types);
        string[] names = ["X2", "V6", "X0", "V0", "X7"];
        var parameters = caller.Parameters.Select((p, i) => new LocalVariable(p.ParameterName, R(names[i]), p.ParameterType)).ToArray();
        List<Instruction> body = []; IOperand[] values = parameters.Cast<IOperand>().ToArray();
        if (copies)
            for (var i = 0; i < parameters.Length; i++)
            {
                var copy = new LocalVariable("copy" + i, R(names[i]), types[i]);
                body.Add(new(-1, OpCode.Move, copy, parameters[i])); values[i] = copy;
            }
        var banks = Banks(); banks[0] = values[0]; banks[1] = values[2]; banks[2] = values[4]; banks[8] = values[1]; banks[9] = values[3];
        var result = new LocalVariable("result", R("X0"), t.SystemObjectType);
        var call = Raw(kind == "tail" ? OpCode.IndirectJump : kind is "indirect" or "void" ? OpCode.IndirectCall : OpCode.Call, callee, result, banks);
        body.Add(call); if (kind != "tail") body.Add(new(-1, OpCode.Return, kind == "void" ? parameters[2] : result));
        Graph(caller, body, parameters); Arm64(() => Resolve(caller, call, callee, kind != "direct"));
        Assert.That(call.Operands.Skip(kind == "void" ? 1 : 2), Is.EqualTo(values));
        var harness = new AggregateExecutionHarness(_app); var observer = harness.Method(callee); observer.CilMethodBody = new CilMethodBody();
        foreach (var p in observer.Parameters) observer.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, p);
        observer.CilMethodBody.Instructions.Add(CilOpCodes.Call, observer.DeclaringModule!.DefaultImporter.ImportMethod(typeof(RawCallObserver).GetMethod("Record")!));
        if (kind == "void") observer.CilMethodBody.Instructions.Add(CilOpCodes.Pop);
        observer.CilMethodBody.Instructions.Add(CilOpCodes.Ret); Cleanup(caller);
        var run = harness.Emit(caller).GetMethod("Run")!; var random = new Random(377);
        long[] bits = [0, long.MinValue, long.MaxValue, -1, 0x7ff0000000000000, 0x7ff8000000000042, 0x7f800000, 0x7fc00042, int.MinValue];
        for (var trial = 0; trial < 3000; trial++)
        {
            long Next() => trial < bits.Length ? bits[trial] : random.NextInt64(long.MinValue, long.MaxValue);
            var integer = (int)Next(); var single = BitConverter.Int32BitsToSingle((int)Next()); var number = BitConverter.Int64BitsToDouble(Next()); var wide = Next();
            object? reference = trial % 7 == 0 ? null : new object(); var failure = trial % 41 == 0 ? new InvalidOperationException("observer") : null;
            RawCallObserver.Calls = 0; RawCallObserver.Failure = failure; object? returned = null; Exception? caught = null;
            try { returned = run.Invoke(null, [integer, single, reference, number, wide]); } catch (TargetInvocationException e) { caught = e.InnerException; }
            Assert.That(caught, Is.SameAs(failure)); Assert.That(RawCallObserver.Calls, Is.EqualTo(1));
            Assert.That(RawCallObserver.Integer, Is.EqualTo(integer)); Assert.That(RawCallObserver.Long, Is.EqualTo(wide));
            Assert.That(BitConverter.SingleToInt32Bits(RawCallObserver.Single), Is.EqualTo(BitConverter.SingleToInt32Bits(single)));
            Assert.That(BitConverter.DoubleToInt64Bits(RawCallObserver.Double), Is.EqualTo(BitConverter.DoubleToInt64Bits(number)));
            Assert.That(RawCallObserver.Reference, Is.SameAs(reference)); if (failure == null) Assert.That(returned, Is.SameAs(reference));
        }
    }

    [Test]
    public void SsaPhiRetainsTheCallSlotDespiteAnotherRegisterName([Values(32, 64)] int width, [Values(false, true)] bool indirect)
    {
        var t = _app.SystemTypes; var type = width == 32 ? t.SystemSingleType : t.SystemDoubleType; var owner = Owner();
        var caller = owner.InjectMethodContext("Run", type, MethodAttributes.Static, t.SystemBooleanType, type, type);
        var callee = owner.InjectMethodContext("Identity", type, MethodAttributes.Static, type);
        caller.ParameterOperands = [R("X0"), R("V2"), R("V3")]; caller.AnalysisWarnings = [];
        var banks = Banks(); banks[8] = R("V6");
        var call = Raw(indirect ? OpCode.IndirectCall : OpCode.Call, callee, new("result", R("V0"), type), banks);
        // Raw native registers go through the actual SSA builder; the merged V6 value occupies the V0 call slot.
        call.SetOperand(1, R("V0"));
        var other = new Instruction(4, OpCode.Move, R("V6"), R("V3"));
        List<Instruction> body = [new(0, OpCode.ConditionalJump, other, R("X0")), new(1, OpCode.Move, R("V6"), R("V2")), new(2, OpCode.Jump, call), other, call, new(6, OpCode.Return, R("V0"))];
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        caller.ControlFlowGraph = new(body); caller.DominatorInfo = new(caller.ControlFlowGraph);
        SsaForm.Build(caller); LocalVariables.CreateAll(caller); LocalVariables.ResolveTypesAndFields(caller); SsaSimplifier.Run(caller); LocalVariables.PropagateTypes(caller);
        Assert.That(caller.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.Phi), Is.True);
        Arm64(() => Resolve(caller, call, callee, indirect));
        Assert.That(call.Operands.Count, Is.EqualTo(3)); Assert.That(call.Operands[2], Is.TypeOf<LocalVariable>());
        Assert.That(((LocalVariable)call.Operands[2]).Register.Name, Does.StartWith("V6"));
        var harness = new AggregateExecutionHarness(_app); var identity = harness.Method(callee); identity.CilMethodBody = new CilMethodBody();
        identity.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); identity.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        Cleanup(caller); var run = harness.Emit(caller).GetMethod("Run")!; var random = new Random(377 + width);
        long[] edges = [0, long.MinValue, -1, long.MaxValue, 0x7ff8000000000042, 0x7ff0000000000000, 0x7fc00042, int.MinValue];
        for (var trial = 0; trial < 3000; trial++)
        {
            object Value(int offset) { var bits = trial < edges.Length ? edges[(trial + offset) % edges.Length] : random.NextInt64(long.MinValue, long.MaxValue); return width == 32 ? (object)BitConverter.Int32BitsToSingle((int)bits) : BitConverter.Int64BitsToDouble(bits); }
            var first = Value(0); var second = Value(1); var choose = trial % 2 == 0;
            Assert.That(AggregateExecutionHarness.Bits(run.Invoke(null, [choose, first, second])!), Is.EqualTo(AggregateExecutionHarness.Bits(choose ? second : first)));
        }
    }

    [TestCase("gp")] [TestCase("fp")] [TestCase("hfa")] [TestCase("pair")]
    public void MissingStackArgumentsLeaveEveryRawOperandAndLaneIntact(string shape)
    {
        var t = _app.SystemTypes; var owner = Owner(); TypeAnalysisContext[] types;
        if (shape is "gp" or "fp") types = Enumerable.Repeat(shape == "gp" ? t.SystemInt64Type : t.SystemDoubleType, 9).ToArray();
        else
        {
            var value = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Aggregate" + Guid.NewGuid().ToString("N"), t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            for (var i = 0; i < (shape == "hfa" ? 3 : 2); i++) value.InjectFieldContext("part" + i, shape == "hfa" ? t.SystemSingleType : t.SystemInt64Type, FieldAttributes.Public);
            types = [.. Enumerable.Repeat(shape == "hfa" ? t.SystemSingleType : t.SystemInt64Type, 7), new GenericInstanceTypeAnalysisContext(value, [])];
        }
        var caller = owner.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Static);
        var callee = owner.InjectMethodContext("Observe", t.SystemVoidType, MethodAttributes.Static, types);
        var call = Raw(OpCode.CallVoid, callee, new("unused", R("X0")), Banks()); var before = call.Operands.ToArray();
        Graph(caller, [call, new(-1, OpCode.Return)], []); Arm64(() => RawHfaArgumentRecovery.Remap(caller, call, callee)); CallArgumentTrimmer.Run(caller);
        Assert.That(call.Operands, Is.EqualTo(before)); Assert.That(caller.ControlFlowGraph!.Instructions.Count(), Is.EqualTo(2)); Assert.That(caller.Locals, Is.Empty);
    }
    [TestCase(-1)] [TestCase(1)]
    public void IncompleteOrExtraBanksCannotBeConsumed(int change)
    {
        var caller = Owner().InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var call = Raw(OpCode.CallVoid, caller, new("unused", R("X0")), Banks());
        if (change < 0) call.RemoveOperandAt(call.Operands.Count - 1); else call.AddOperands([new Immediate(999)]);
        var before = call.Operands.ToArray(); Graph(caller, [call, new(-1, OpCode.Return)], []);
        Arm64(() => RawHfaArgumentRecovery.Remap(caller, call, caller)); CallArgumentTrimmer.Run(caller); Assert.That(call.Operands, Is.EqualTo(before));
    }
    [Test]
    public void OnlyTheUnusedHiddenMethodInfoMaySpill()
    {
        var callee = Owner().InjectMethodContext("Observe", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, Enumerable.Repeat(_app.SystemTypes.SystemInt64Type, 8).ToArray());
        var banks = Banks(); var call = Raw(OpCode.CallVoid, callee, new("unused", R("X0")), banks);
        new Arm64CallingConventionResolver().RemapRawArguments(call, callee);
        Assert.That(call.Operands.Skip(1), Is.EqualTo(banks.Take(8)));
    }
    [Test]
    public void SignatureArgumentsAreNeverMistakenForSixteenRawRegisters()
    {
        var callee = Owner().InjectMethodContext("Observe", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, _app.SystemTypes.SystemSingleType);
        var call = Raw(OpCode.CallVoid, callee, new("unused", R("X0")), Banks()); Layout(call, "Signature"); var before = call.Operands.ToArray();
        new Arm64CallingConventionResolver().RemapRawArguments(call, callee); Assert.That(call.Operands, Is.EqualTo(before));
    }
    [TestCase(false)] [TestCase(true)]
    public void LegacyUnmarkedLayoutAcceptsOnlyProvenForwardedParameter(bool parameter)
    {
        var local = new LocalVariable("forwarded", R("X2")); var call = Raw(OpCode.CallVoid, new Immediate(1), local, Banks());
        Layout(call, "Unspecified"); call.SetOperand(1, local);
        Assert.That(new Arm64CallingConventionResolver().HasRawArgumentLayout(call, _app, parameter ? [local] : []), Is.EqualTo(parameter));
    }
    [TestCase(OpCode.Call)] [TestCase(OpCode.CallVoid)] [TestCase(OpCode.IndirectCall)] [TestCase(OpCode.IndirectJump)] [TestCase(OpCode.Move)] [TestCase(OpCode.Nop)]
    public void LayoutLivesOnlyAsLongAsItsCall(OpCode opcode)
    {
        var call = Raw(OpCode.Call, new Immediate(1), new("result", R("X0")), Banks()); call.OpCode = opcode;
        Assert.That(Layout(call), Is.EqualTo(opcode is OpCode.Move or OpCode.Nop ? "Unspecified" : "NativeRegisters"));
    }
    [TestCase(0xD63F0100U)] [TestCase(0xD61F0100U)] [TestCase(0x94000040U)]
    public void NativeDecoderRecordsUnresolvedArgumentBanks(uint word)
    {
        var caller = Owner().InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var native = Disassembler.Disassemble(BitConverter.GetBytes(word), 0x9000).ToList(); List<Instruction> body = [];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], caller);
        var call = body.Single(i => i.IsCall || i.OpCode is OpCode.IndirectCall or OpCode.IndirectJump);
        Assert.That(Layout(call), Is.EqualTo("NativeRegisters")); Assert.That(call.Operands.Count, Is.EqualTo(call.OpCode == OpCode.CallVoid ? 17 : 18));
    }

    [TestCase("hfa")] [TestCase("pair")]
    public void SplitDispatchKeepsAndReconstructsEveryAggregateLane(string shape)
    {
        var t = _app.SystemTypes; var owner = Owner(); var scalar = shape == "hfa" ? t.SystemSingleType : t.SystemInt64Type;
        var definitionType = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "SplitValue" + Guid.NewGuid().ToString("N"), t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        var count = shape == "hfa" ? 3 : 2;
        for (var i = 0; i < count; i++) definitionType.InjectFieldContext("part" + i, scalar, FieldAttributes.Public);
        var value = new GenericInstanceTypeAnalysisContext(definitionType, []);
        var caller = owner.InjectMethodContext("Run", scalar, MethodAttributes.Static, [t.SystemBooleanType, .. Enumerable.Repeat(scalar, count)]);
        var first = owner.InjectMethodContext("First", scalar, MethodAttributes.Static, value);
        var last = owner.InjectMethodContext("Last", scalar, MethodAttributes.Static, value);
        var registerNames = Enumerable.Range(0, count).Select(i => (shape == "hfa" ? "V" : "X") + (5 + i)).ToArray();
        caller.ParameterOperands = [R("X0"), .. registerNames.Select(R)]; caller.AnalysisWarnings = [];
        var banks = Banks(); for (var i = 0; i < count; i++) banks[(shape == "hfa" ? 8 : 0) + i] = R(registerNames[i]);
        var resultName = shape == "hfa" ? "V0" : "X0";
        var call = Raw(OpCode.IndirectCall, R("X9"), new("result", R(resultName), scalar), banks); call.SetOperand(1, R(resultName)); call.Address = 0x9100;
        var other = new Instruction(3, OpCode.Move, R("X9"), new Immediate(2));
        List<Instruction> body = [new(0, OpCode.ConditionalJump, other, R("X0")), new(1, OpCode.Move, R("X9"), new Immediate(1)), new(2, OpCode.Jump, call), other, call, new(5, OpCode.Return, R(resultName))];
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        caller.ControlFlowGraph = new(body); caller.DominatorInfo = new(caller.ControlFlowGraph);
        SsaForm.Build(caller); LocalVariables.CreateAll(caller); LocalVariables.ResolveTypesAndFields(caller); LocalVariables.PropagateTypes(caller);
        var cfg = caller.ControlFlowGraph; var top = cfg.Instructions.Single(i => i.OpCode == OpCode.Phi && i.Destination is LocalVariable l && l.Register.Name.StartsWith("X9"));
        var definitions = cfg.Instructions.Where(i => i.Destination is LocalVariable).ToDictionary(i => (LocalVariable)i.Destination!, i => i);
        var homes = cfg.Blocks.SelectMany(b => b.Instructions.Select(i => (i, b))).ToDictionary(p => p.i, p => p.b);
        var keys = top.Operands.Skip(1).Cast<LocalVariable>().Select(l => definitions[l]).ToDictionary(i => i, i => i.Operands[1]);
        var block = homes[call];
        Arm64(() => Assert.That(DispatchSplitter.Split(caller, call, block, top, [top], [], keys, new() { [1] = first, [2] = last },
            target => new(target, top, block, top, (LocalVariable)top.Destination!), definitions, homes), Is.True));
        CallArgumentTrimmer.Run(caller);
        var calls = cfg.Instructions.Where(i => i.OpCode == OpCode.Call).ToArray(); Assert.That(calls.Length, Is.EqualTo(2));
        foreach (var clone in calls)
        {
            Assert.That(clone.Address, Is.EqualTo(0x9100)); Assert.That(clone.Operands.Count, Is.EqualTo(3));
            Assert.That(clone.Operands[2], Is.TypeOf<LocalVariable>()); Assert.That(((LocalVariable)clone.Operands[2]).Type, Is.SameAs(value));
        }
        var harness = new AggregateExecutionHarness(_app);
        foreach (var (target, field) in new[] { (first, 0), (last, count - 1) })
        {
            var definition = harness.Method(target); definition.CilMethodBody = new CilMethodBody();
            var parameterType = definition.DeclaringModule!.TopLevelTypes.Single(type => type.Fields.Any(f => f.Name == "part0"));
            definition.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
            definition.CilMethodBody.Instructions.Add(CilOpCodes.Ldfld, parameterType.Fields.Single(f => f.Name == "part" + field));
            definition.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        }
        HfaValueRecovery.Run(caller); Cleanup(caller);
        var run = harness.Emit(caller).GetMethod("Run")!; var random = new Random(378);
        for (var trial = 0; trial < 3000; trial++)
        {
            var choose = trial % 2 == 0;
            var values = Enumerable.Range(0, count).Select(i => { var bits = trial < 8 ? new long[] { 0, -1, long.MinValue, long.MaxValue, int.MinValue, 0x7fc00042, 0x7f800000, 1 }[(trial + i) % 8] : random.NextInt64(long.MinValue, long.MaxValue); return shape == "hfa" ? (object)BitConverter.Int32BitsToSingle((int)bits) : bits; }).ToArray();
            Assert.That(AggregateExecutionHarness.Bits(run.Invoke(null, [choose, .. values])!), Is.EqualTo(AggregateExecutionHarness.Bits(values[choose ? count - 1 : 0])));
        }
    }
}
