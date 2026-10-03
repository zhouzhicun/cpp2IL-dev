using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class NestedPackedFieldStoreTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase("integer")] [TestCase("lane")]
    [TestCase("ordered")] [TestCase("register")]
    public void PartialFrameWordWritePreservesRemainingNestedFields(string scenario)
    {
        var t = _app.SystemTypes;
        // Use a closed metadata type: the recovery requires an authoritative size,
        // which an injected test-only type without RawSizes does not provide.
        var aggregate = MetadataQueryIndex.GetOrCreate(_app).FindType("UnityEngine.Ray")!;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "FrameWriter" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", aggregate, MethodAttributes.Public | MethodAttributes.Static, aggregate, t.SystemUInt64Type);
        var initial = new LocalVariable("initial", new(null, "P0"), aggregate) { ParameterIndex = 0 };
        var bits = new LocalVariable("bits", new(null, "P1"), t.SystemUInt64Type) { ParameterIndex = 1 };
        var frame = new LocalVariable("frame", new(null, scenario == "register" ? "X9" : "stack_-40_v2"), aggregate);
        var store = new Instruction(1, OpCode.Move, frame, bits) { Address = 0x1234, MemoryAccessSize = 8,
            NativeMemoryAccess = scenario == "lane" ? null : new(8, 64, false, false, scenario == "ordered"),
            NativeMemoryLane = scenario == "lane" ? new(16, 0, 8, false) : null };
        method.ParameterLocals = [initial, bits]; method.Locals = [initial, bits, frame]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([new(0, OpCode.Move, frame, initial), store, new(2, OpCode.Return, frame)]);
        var valid = scenario is "integer" or "lane";
        Assert.That(PackedFieldStoreRecovery.Run(method), Is.EqualTo(valid));
        if (!valid) { Assert.That(store.Operands[0], Is.SameAs(frame)); return; }
        Assert.That(PackedFieldStoreRecovery.Run(method), Is.False);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var random = new Random(835);
        for (var trial = 0; trial < 128; trial++)
        {
            var words = Enumerable.Range(0, 6).Select(_ => (uint)random.NextInt64(0, 1L << 32)).ToArray();
            var at = 0;
            var input = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType,
                words.Select(w => (object)BitConverter.Int32BitsToSingle(unchecked((int)w))).ToArray(), ref at);
            var replacement = trial == 0 ? 0x7fc1234580000000UL : (ulong)random.NextInt64() | (ulong)random.Next(2) << 63;
            var output = run.Invoke(null, [input, replacement])!;
            for (var i = 0; i < 6; i++)
            {
                var nested = output.GetType().GetField(i < 3 ? "m_Origin" : "m_Direction")!.GetValue(output)!;
                var scalar = (float)nested.GetType().GetField(new[] { "x", "y", "z" }[i % 3])!.GetValue(nested)!;
                Assert.That(unchecked((uint)BitConverter.SingleToInt32Bits(scalar)),
                    Is.EqualTo(i < 2 ? (uint)(replacement >> (i * 32)) : words[i]));
            }
        }
    }

    [TestCase(0, false)] [TestCase(8, false)] [TestCase(0, true)] [TestCase(8, true)]
    public void PackedWriteChangesBothNestedComponentsAndPreservesOtherFields(int subOffset, bool lane)
    {
        var t = _app.SystemTypes;
        var vector = MetadataQueryIndex.GetOrCreate(_app).FindType("UnityEngine.Vector4")!;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Container" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        owner.Fields.Add(new InjectedFieldAnalysisContext("before", t.SystemInt32Type, FieldAttributes.Public, owner, 16));
        owner.Fields.Add(new InjectedFieldAnalysisContext("vector", vector, FieldAttributes.Public, owner, 24));
        owner.Fields.Add(new InjectedFieldAnalysisContext("after", t.SystemInt32Type, FieldAttributes.Public, owner, 40));
        var method = owner.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, owner, t.SystemInt64Type);
        var receiver = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "OBJECT"), owner);
        var source = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "BITS"), t.SystemInt64Type);
        var store = new Instruction(0, OpCode.Move, new MemoryOperand(receiver, null, 24 + subOffset), source)
        { MemoryAccessSize = 8, NativeMemoryAccess = lane ? null : new(8, 64, false, false, false), NativeMemoryLane = lane ? new(16, subOffset, 8, false) : null };
        method.ControlFlowGraph = new ISILControlFlowGraph([store, new(1, OpCode.Return)]);
        method.ParameterLocals = [receiver, source]; method.Locals = [receiver, source]; method.AnalysisWarnings = [];
        Assert.That(PackedFieldStoreRecovery.Run(method), Is.True);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var generated = run.GetParameters()[0].ParameterType;
        var instance = Activator.CreateInstance(generated)!;
        var nested = generated.GetField("vector")!;
        var fields = nested.FieldType.GetFields(BindingFlags.Public | BindingFlags.Instance);
        var value = Activator.CreateInstance(nested.FieldType)!;
        for (var i = 0; i < 4; i++) fields[i].SetValue(value, (float)(10 + i));
        nested.SetValue(instance, value); generated.GetField("before")!.SetValue(instance, 123); generated.GetField("after")!.SetValue(instance, 456);
        var bits = unchecked((long)0x3F80000080000000UL); // negative zero, then one
        run.Invoke(null, [instance, bits]);
        var actual = nested.GetValue(instance)!;
        for (var i = 0; i < 4; i++)
            Assert.That(BitConverter.SingleToInt32Bits((float)fields[i].GetValue(actual)!),
                Is.EqualTo(i == subOffset / 4 ? unchecked((int)0x80000000) : i == subOffset / 4 + 1 ? 0x3F800000 : BitConverter.SingleToInt32Bits(10 + i)));
        Assert.That(generated.GetField("before")!.GetValue(instance), Is.EqualTo(123));
        Assert.That(generated.GetField("after")!.GetValue(instance), Is.EqualTo(456));
    }
}
