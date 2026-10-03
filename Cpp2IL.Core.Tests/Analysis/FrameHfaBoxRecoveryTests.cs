using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameHfaBoxRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string n, TypeAnalysisContext? t = null) => new(n, new Register(null, n), t);
    private sealed record Flow(MethodAnalysisContext Method, Instruction Box, List<Instruction> Stores, Instruction Adjacent, TypeAnalysisContext ValueType);
    private Flow Build(int count, bool doubles, bool call, bool nested = false, bool fields = false)
    {
        var scalar = doubles ? _app.SystemTypes.SystemDoubleType : _app.SystemTypes.SystemSingleType;
        var width = doubles ? 8 : 4;
        TypeAnalysisContext Make(int members)
        {
            var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "FloatRecord" + Guid.NewGuid().ToString("N"),
                _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            for (var n = 0; n < members; n++) definition.InjectFieldContext("Member" + n, scalar, FieldAttributes.Public);
            return new GenericInstanceTypeAnalysisContext(definition, []);
        }
        var type = Make(count);
        if (nested)
        {
            var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "NestedRecord" + Guid.NewGuid().ToString("N"),
                _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            definition.InjectFieldContext("Nested", Make(count - 1), FieldAttributes.Public);
            definition.InjectFieldContext("Last", scalar, FieldAttributes.Public);
            type = new GenericInstanceTypeAnalysisContext(definition, []);
        }
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "BoxOwner" + Guid.NewGuid().ToString("N"), _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var field = owner.InjectFieldContext("Input", scalar, FieldAttributes.Public);
        var method = owner.InjectMethodContext("Capture", _app.SystemTypes.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static,
            fields ? [owner] : Enumerable.Repeat(scalar, count).ToArray());
        var inputs = method.Parameters.Select(p => L(p.ParameterName, p.ParameterType)).ToList();
        var result = L("result", _app.SystemTypes.SystemObjectType); var klass = L("klass", new RuntimeClassTypeAnalysisContext(type, owner.DeclaringAssembly));
        var addressSlot = L("stack_-80", scalar);
        var stores = new List<Instruction>();
        for (var i = 0; i < count; i++)
            stores.Add(new(-1, OpCode.Move, L($"stack_-{128 - i * width:X}", scalar), fields ? new FieldReference(field, inputs[0], 16) : inputs[i])
                { MemoryAccessSize = width, NativeMemoryAccess = new(width, width * 8, false, true, false), Address = (ulong)(0x1000 + 4 * i) });
        var adjacent = new Instruction(-1, OpCode.Move, L($"stack_-{128 - count * width:X}", scalar), inputs[0])
            { MemoryAccessSize = width, NativeMemoryAccess = new(width, width * 8, false, true, false) };
        var box = call ? new Instruction(-1, OpCode.Call, new StringLiteral("il2cpp_vm_object_box"), result, klass, new AddressOf(addressSlot))
            : new Instruction(-1, OpCode.Box, result, type, new AddressOf(addressSlot));
        var instructions = new List<Instruction> { new(-1, OpCode.Move, klass, type) };
        instructions.AddRange(stores); if (!fields) instructions.Add(adjacent);
        if (fields) instructions.Add(new(-1, OpCode.Move, new FieldReference(field, inputs[0], 16), new FloatLiteral(99)));
        instructions.Add(box); instructions.Add(new(-1, OpCode.Return, result));
        method.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        method.ParameterLocals = inputs; method.AnalysisWarnings = [];
        method.Locals = instructions.Select(i => i.Destination).OfType<LocalVariable>().Concat(inputs).Append(addressSlot).Distinct().ToList();
        return new(method, box, stores, adjacent, type);
    }

    [TestCase(2, false, false, false)] [TestCase(3, false, true, false)] [TestCase(4, false, true, true)]
    [TestCase(2, true, true, false)] [TestCase(3, true, false, true)] [TestCase(4, true, false, false)]
    public void BoxesAllMetadataLeavesAndPreservesFloatBits(int count, bool doubles, bool call, bool nested)
    {
        var f = Build(count, doubles, call, nested);
        var protectedOffsets = StackSlotAliasing.AddressedSlotOffsets(f.Method.ControlFlowGraph!, _app);
        var width = doubles ? 8 : 4;
        for (var i = 0; i < count; i++) Assert.That(protectedOffsets, Does.Contain(-128L + i * width));
        Assert.That(protectedOffsets, Does.Not.Contain(-128L + count * width));
        SsaSimplifier.Run(f.Method);
        Assert.That(f.Stores.All(i => i.OpCode == OpCode.Move), Is.True);
        Assert.That(FrameHfaBoxRecovery.Run(f.Method), Is.True);
        Assert.That(FrameHfaBoxRecovery.Run(f.Method), Is.False);
        Assert.That(HfaValueRecovery.Run(f.Method), Is.True);
        DeadCodeEliminator.Run(f.Method); SsaForm.Remove(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Capture")!;
        var random = new Random(777 + count);
        for (var test = 0; test < 100; test++)
        {
            var args = Enumerable.Range(0, count).Select(i => doubles
                ? (object)BitConverter.Int64BitsToDouble(test == 0 ? unchecked((long)0x8000000000000000UL) : random.NextInt64())
                : BitConverter.Int32BitsToSingle(test == 0 ? unchecked((int)0x80000000U) : random.Next())).ToArray();
            var restored = AggregateExecutionHarness.Flatten(run.Invoke(null, args)!).Select(AggregateExecutionHarness.Bits);
            Assert.That(restored, Is.EqualTo(args.Select(AggregateExecutionHarness.Bits)));
        }
    }

    [Test] public void CapturesFieldsAtTheirStoresBeforeLaterObjectMutation()
    {
        var f = Build(3, false, false, fields: true);
        Assert.That(FrameHfaBoxRecovery.Run(f.Method), Is.True);
        HfaValueRecovery.Run(f.Method); DeadCodeEliminator.Run(f.Method); SsaForm.Remove(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Capture")!;
        var owner = Activator.CreateInstance(run.GetParameters()[0].ParameterType)!;
        owner.GetType().GetField("Input")!.SetValue(owner, 3.25f);
        Assert.That(AggregateExecutionHarness.Flatten(run.Invoke(null, [owner])!), Is.EqualTo(new object[] { 3.25f, 3.25f, 3.25f }));
        Assert.That(owner.GetType().GetField("Input")!.GetValue(owner), Is.EqualTo(99f));
    }

    [TestCase("missing")] [TestCase("overlap")] [TestCase("ordered")]
    [TestCase("signed")] [TestCase("width")] [TestCase("type")] [TestCase("call")]
    public void IncompleteOrInterferedFrameDoesNotPartiallyRewriteBox(string failure)
    {
        var f = Build(3, false, false); var cfg = f.Method.ControlFlowGraph!;
        var block = cfg.Blocks.Single(b => b.Instructions.Contains(f.Box));
        switch (failure)
        {
            case "missing": f.Stores[1].OpCode = OpCode.Nop; f.Stores[1].SetOperands(); break;
            case "overlap": block.Instructions.Insert(block.Instructions.IndexOf(f.Box), new(-1, OpCode.Move, L("stack_-7B"), new Immediate(1)) { MemoryAccessSize = 1 }); break;
            case "ordered": f.Stores[1].NativeMemoryAccess = new(4, 32, false, true, true); break;
            case "signed": f.Stores[1].NativeMemoryAccess = new(4, 32, true, true, false); break;
            case "width": f.Stores[1].MemoryAccessSize = 8; break;
            case "type": f.Stores[1].SetOperand(1, L("integer", _app.SystemTypes.SystemInt32Type)); break;
            case "call": block.Instructions.Insert(block.Instructions.IndexOf(f.Box), new(-1, OpCode.CallVoid, new Immediate(77))); break;
        }
        var original = f.Box.Operands.ToArray();
        Assert.That(FrameHfaBoxRecovery.Run(f.Method), Is.False);
        Assert.That(f.Box.Operands, Is.EqualTo(original));
        Assert.That(cfg.Instructions.Any(i => i.OpCode == OpCode.PackFloatAggregate), Is.False);
    }
}
