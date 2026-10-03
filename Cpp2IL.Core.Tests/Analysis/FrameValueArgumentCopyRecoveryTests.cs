using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameValueArgumentCopyRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private GenericInstanceTypeAnalysisContext Record(params TypeAnalysisContext[] fields)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Record" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < fields.Length; i++) owner.InjectFieldContext("Member" + i, fields[i], FieldAttributes.Public);
        return new GenericInstanceTypeAnalysisContext(owner, []);
    }
    private static LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private static LocalVariable Slot(int offset, int version = 0) => new("slot", new Register(null, $"stack_-{-offset:X}", version));
    private static Instruction Move(IOperand destination, IOperand source, int width = 0) => new(-1, OpCode.Move, destination, source) { MemoryAccessSize = width };
    private sealed record Fixture(MethodAnalysisContext Method, MethodAnalysisContext Callee, Instruction Call,
        LocalVariable Input, LocalVariable Alias, GenericInstanceTypeAnalysisContext Type, List<Instruction> Loads,
        List<Instruction> FirstStores, List<Instruction> SecondLoads, List<Instruction> Stores, Instruction Allocation,
        Instruction Address, Instruction Mutation, List<Instruction> Body);

    private Fixture Build(int size = 20, int width = 8, bool reverse = false, bool references = false)
    {
        var payload = Record(Enumerable.Repeat(_app.SystemTypes.SystemSingleType, size / 4 - 1).ToArray());
        var type = references ? Record(_app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemInt64Type, _app.SystemTypes.SystemStringType)
            : Record(_app.SystemTypes.SystemBooleanType, payload);
        var owner = (InjectedTypeAnalysisContext)type.GenericType;
        var method = owner.InjectMethodContext("Flow", type, MethodAttributes.Static, type, _app.SystemTypes.SystemBooleanType, type);
        var callee = owner.InjectMethodContext("Consume", type, MethodAttributes.Static, type);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "X0"), type);
        var condition = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "X1"), _app.SystemTypes.SystemBooleanType);
        var other = new LocalVariable(method.Parameters[2].ParameterName, new Register(null, "X2"), type);
        var alias = Local("ADDRESS_ALIAS"); var result = Local("RESULT", type); var pointer = Local("POINTER");
        var allocated = Local("ALLOCATED", _app.SystemTypes.SystemObjectType);
        var loads = new List<Instruction>(); var firstStores = new List<Instruction>(); var secondLoads = new List<Instruction>(); var stores = new List<Instruction>();
        for (var offset = 0; offset < size; offset += width)
        {
            var count = Math.Min(width, size - offset);
            var lane = Local("LANE" + offset); var frame = Slot(-256 + offset, 1); var copied = Local("RELOAD" + offset);
            loads.Add(Move(lane, new MemoryOperand(alias, null, offset, 0), count));
            firstStores.Add(Move(frame, lane, count));
            secondLoads.Add(Move(copied, frame, count));
            stores.Add(Move(Slot(-128 + offset, 1), copied, count));
        }
        var address = Move(pointer, new AddressOf(Slot(-128, -1)));
        var mutation = Move(new FieldReference(new ConcreteGenericFieldAnalysisContext(type.GenericType.Fields[0], type), input, 0), new Immediate(1));
        var allocation = new Instruction(-1, OpCode.Newobj, allocated, _app.SystemTypes.SystemObjectType);
        var call = new Instruction(-1, OpCode.Call, callee, result, pointer);
        List<Instruction> body = [Move(alias, input), ..(reverse ? loads.AsEnumerable().Reverse() : loads), mutation,
            ..firstStores, allocation, new(-1, OpCode.ConditionalJump, secondLoads[0], condition), Move(Local("UNRELATED"), new Immediate(7)),
            ..secondLoads, address, ..stores, call, new(-1, OpCode.Return, result)];
        method.ParameterOperands = [input.Register, condition.Register, other.Register]; method.ParameterLocals = [input, condition, other];
        method.AnalysisWarnings = [];
        var fixture = new Fixture(method, callee, call, input, alias, type, loads, firstStores, secondLoads, stores, allocation, address, mutation, body);
        Refresh(fixture); return fixture;
    }
    private static void Refresh(Fixture fixture)
    {
        for (var i = 0; i < fixture.Body.Count; i++) fixture.Body[i].Index = i;
        fixture.Method.ControlFlowGraph = new ISILControlFlowGraph(fixture.Body);
        fixture.Method.Locals = fixture.Body.SelectMany(i => MatchLocals(i)).Concat(fixture.Method.ParameterLocals).Distinct().ToList();
    }
    private static IEnumerable<LocalVariable> MatchLocals(Instruction instruction)
        => Cpp2IL.Core.Analysis.Patterns.MatchContext.ReadLocals(instruction).Concat(instruction.Destination is LocalVariable local ? [local] : []);

    [TestCase(20, 4, false)] [TestCase(20, 8, false)] [TestCase(20, 16, true)]
    [TestCase(24, 8, true)] [TestCase(32, 8, false)] [TestCase(40, 16, true)]
    [TestCase(64, 8, false, true)]
    public void ExecutedCallsReceiveTheOriginalCompleteSnapshotAcrossAllocationAndTwoFrames(int size, int width, bool reverse, bool pipeline = false)
    {
        var f = Build(size, width, reverse);
        if (pipeline)
        {
            f.Input.ParameterIndex = 0;
            f.Body[0].IntegerMoveWidth = 64;
            var previous = _app.InstructionSet;
            try
            {
                _app.InstructionSet = new Cpp2IL.Core.InstructionSets.NewArmV8InstructionSet();
                LocalVariables.ResolveTypesAndFields(f.Method);
            }
            finally { _app.InstructionSet = previous; }
        }
        else Assert.That(FrameValueArgumentCopyRecovery.Run(f.Method), Is.True);
        Assert.That(FrameValueArgumentCopyRecovery.Run(f.Method), Is.False);
        var snapshot = (LocalVariable)f.Call.Operands[2];
        Assert.That(snapshot.Type, Is.SameAs(f.Type));
        var capture = f.Method.ControlFlowGraph!.Instructions.Single(i => i.Destination == snapshot);
        Assert.That(capture.Operands[1], Is.SameAs(f.Input)); Assert.That(capture.AggregateStoreSize, Is.EqualTo(size));
        if (!pipeline) Assert.That(f.Loads.All(i => i.Operands[1] is MemoryOperand), Is.True, "Other uses of original lanes must remain intact");
        for (var i = 0; i < 4; i++) DeadCodeEliminator.Run(f.Method);
        SsaSimplifier.Run(f.Method);
        SsaForm.Remove(f.Method);
        CopyCoalescer.Run(f.Method);
        Simplifier.Simplify(f.Method);
        DeadCodeEliminator.Run(f.Method);
        LocalVariables.RemoveUnused(f.Method);
        var finalIsil = string.Join("\n", f.Method.ControlFlowGraph.Blocks.Select(b => $"b{b.ID} -> {string.Join(',', b.Successors.Select(s => s.ID))}:\n{string.Join('\n', b.Instructions)}"));
        Assert.That(f.Method.ControlFlowGraph.Instructions.Any(i => i.Operands.Any(o => o is MemoryOperand)), Is.False);
        var harness = new AggregateExecutionHarness(_app); var target = harness.Method(f.Callee);
        target.CilMethodBody = new CilMethodBody(); target.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); target.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Method).GetMethod("Flow")!; var random = new Random(324 + size + width);
        finalIsil += "\nCIL:\n" + string.Join("\n", f.Method.GetExtraData<AsmResolver.DotNet.MethodDefinition>("AsmResolverMethod")!.CilMethodBody!.Instructions);
        int[] edges = [0, -1, int.MinValue, int.MaxValue, 0x7FC00001, 0x7F800000, 1];
        for (var trial = 0; trial < 2000; trial++)
        {
            object[] leaves = [trial % 2 != 0, ..Enumerable.Range(0, size / 4 - 1).Select(i => (object)BitConverter.Int32BitsToSingle(
                trial % 3 == 0 ? edges[(trial + i) % edges.Length] : (int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1)))];
            var index = 0; var value = Make(run.GetParameters()[0].ParameterType, leaves, ref index);
            var actual = run.Invoke(null, [value, trial % 2 == 0, value]);
            Assert.That(Flatten(actual!).Select(Bits), Is.EqualTo(leaves.Select(Bits)), finalIsil);
            Assert.That(Flatten(value).Select(Bits), Is.EqualTo(leaves.Select(Bits)), "By-value input mutation cannot write the caller's object");
        }
    }

    [TestCase("missing_tail")] [TestCase("overlap_destination")] [TestCase("unknown_width")]
    [TestCase("native_mismatch")] [TestCase("mixed_source")] [TestCase("shifted_source")]
    [TestCase("unknown_call")] [TestCase("unknown_write")] [TestCase("ordered_load")] [TestCase("ordered_store")]
    [TestCase("write_between_reads")] [TestCase("source_write_before")] [TestCase("source_escape_before")]
    [TestCase("frame_interior_read")] [TestCase("overlap_source_frame")] [TestCase("bypass_frame")]
    [TestCase("bypass_read")] [TestCase("multiple_definition")] [TestCase("wrong_signature")]
    [TestCase("wrong_parameter_register")] [TestCase("pointer_parameter")]
    public void UnprovedCopiesRemainNativeWithoutInventingAValue(string kind)
    {
        var f = Build(); var body = f.Body; var between = body.IndexOf(f.Allocation);
        switch (kind)
        {
            case "missing_tail": body.Remove(f.Stores[^1]); break;
            case "overlap_destination": body.Insert(body.IndexOf(f.Call), Move(Slot(-126, 9), new Immediate(0), 2)); break;
            case "unknown_width": f.FirstStores[1].MemoryAccessSize = 0; break;
            case "native_mismatch": f.Loads[0].NativeMemoryAccess = new(4, 64, false, false, false); break;
            case "mixed_source": f.Loads[^1].SetOperand(1, new MemoryOperand(f.Method.ParameterLocals[2], null, 16, 0)); break;
            case "shifted_source": f.Loads[0].SetOperand(1, new MemoryOperand(f.Alias, null, 4, 0)); break;
            case "unknown_call": body.Insert(between, new(-1, OpCode.CallVoid, new Immediate(1234))); break;
            case "unknown_write": body.Insert(between, Move(new MemoryOperand(Local("UNKNOWN")), new Immediate(9), 8)); break;
            case "ordered_load": f.Loads[0].NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "ordered_store": f.Stores[0].NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "write_between_reads": body.Insert(body.IndexOf(f.Loads[1]), Move(new MemoryOperand(f.Alias), new Immediate(0), 4)); break;
            case "source_write_before": body.Insert(body.IndexOf(f.Loads[0]), Move(new MemoryOperand(f.Alias), new Immediate(0), 4)); break;
            case "source_escape_before": body.Insert(body.IndexOf(f.Loads[0]), new(-1, OpCode.CallVoid, new Immediate(1234), f.Alias)); break;
            case "frame_interior_read": f.SecondLoads[0].SetOperand(1, Slot(-252)); break;
            case "overlap_source_frame": body.Insert(between, Move(Slot(-252, 8), new Immediate(9), 4)); break;
            case "bypass_frame": body.Insert(body.IndexOf(f.FirstStores[0]), new(-1, OpCode.ConditionalJump, f.Allocation, f.Method.ParameterLocals[1])); break;
            case "bypass_read": body.Insert(body.IndexOf(f.Loads[0]), new(-1, OpCode.ConditionalJump, f.Mutation, f.Method.ParameterLocals[1])); break;
            case "multiple_definition": body.Insert(body.IndexOf(f.FirstStores[0]), Move(f.Loads[0].Operands[0], new Immediate(9))); break;
            case "wrong_signature": f.Method.Parameters[0].ParameterType = _app.SystemTypes.SystemObjectType; break;
            case "wrong_parameter_register": f.Method.ParameterOperands[0] = new Register(null, "X7"); break;
            case "pointer_parameter": f.Input.Type = new ByRefTypeAnalysisContext(f.Type); f.Method.Parameters[0].ParameterType = f.Input.Type; break;
        }
        Refresh(f); var original = f.Call.Operands[2];
        Assert.That(FrameValueArgumentCopyRecovery.Run(f.Method), Is.False);
        Assert.That(f.Call.Operands[2], Is.SameAs(original));
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Any(i => i.AggregateStoreSize != 0), Is.False);
    }

    [TestCase(8)] [TestCase(16)]
    public void MixedValueAndReferenceFieldsRetainTheirIdentityAfterCopyCleanup(int width)
    {
        var f = Build(24, width, true, true);
        Assert.That(FrameValueArgumentCopyRecovery.Run(f.Method), Is.True);
        for (var i = 0; i < 4; i++) DeadCodeEliminator.Run(f.Method);
        SsaSimplifier.Run(f.Method); SsaForm.Remove(f.Method); CopyCoalescer.Run(f.Method); Simplifier.Simplify(f.Method);
        DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        var harness = new AggregateExecutionHarness(_app); var target = harness.Method(f.Callee);
        target.CilMethodBody = new CilMethodBody(); target.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); target.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Method).GetMethod("Flow")!; var random = new Random(325);
        for (var trial = 0; trial < 2000; trial++)
        {
            object[] leaves = [random.NextInt64(long.MinValue, long.MaxValue), random.NextInt64(long.MinValue, long.MaxValue), new string(('a' + trial.ToString()).ToCharArray())];
            var index = 0; var value = Make(run.GetParameters()[0].ParameterType, leaves, ref index);
            var actual = Flatten(run.Invoke(null, [value, trial % 2 == 0, value])!).ToArray();
            Assert.That(actual.Take(2), Is.EqualTo(leaves.Take(2))); Assert.That(actual[2], Is.SameAs(leaves[2]));
            Assert.That(Flatten(value), Is.EqualTo(leaves));
        }
    }

    private static object Make(Type type, object[] values, ref int index)
    {
        if (type == typeof(bool) || type == typeof(float) || type == typeof(long) || type == typeof(string)) return values[index++];
        var value = Activator.CreateInstance(type)!;
        foreach (var field in type.GetFields(BindingFlags.Public | BindingFlags.Instance)) field.SetValue(value, Make(field.FieldType, values, ref index));
        return value;
    }
    private static IEnumerable<object> Flatten(object value) => value is bool or float or long or string ? [value]
        : value.GetType().GetFields(BindingFlags.Public | BindingFlags.Instance).SelectMany(f => Flatten(f.GetValue(value)!));
    private static int Bits(object value) => value is bool flag ? flag ? 1 : 0 : BitConverter.SingleToInt32Bits((float)value);
}
