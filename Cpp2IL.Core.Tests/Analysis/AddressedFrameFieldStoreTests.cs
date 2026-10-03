using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class AddressedFrameFieldStoreTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private sealed record Flow(MethodAnalysisContext Method, Instruction Address, Instruction[] Stores, LocalVariable First);
    private Flow Build(bool wide, bool extracted = false)
    {
        var t = _app.SystemTypes; var scalar = wide ? t.SystemDoubleType : t.SystemSingleType; var size = wide ? 8 : 4;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "AddressedFields" + Guid.NewGuid().ToString("N"), t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        var fields = Enumerable.Range(0, 4).Select(i => owner.InjectFieldContext("F" + i, scalar, FieldAttributes.Public)).ToArray();
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static, type, type);
        LocalVariable L(string name, string register, TypeAnalysisContext localType, int version = 0) => new(name, new Register(null, register, version), localType);
        var args = method.Parameters.Select((p, i) => L(p.ParameterName, "ARG" + i, p.ParameterType)).ToArray();
        var frame = L("frame", "stack_-40", type, 1); var pointer = L("pointer", "POINTER", new ByRefTypeAnalysisContext(type));
        var cells = Enumerable.Range(0, 4).Select(i => L("cell" + i, "stack_-" + (64 - i * size).ToString("X"), scalar, 2)).ToArray();
        var result = L("result", "RESULT", type);
        var address = new Instruction(1, OpCode.Move, pointer, new AddressOf(frame));
        var stores = cells.Select((cell, i) => new Instruction(i + 2, OpCode.Move, cell, new FieldReference(fields[i], args[1], i * size))
            { MemoryAccessSize = size, NativeMemoryAccess = new(size, size * 8, false, true, false) }).ToArray();
        method.ControlFlowGraph = new ISILControlFlowGraph([
            new(0, OpCode.Move, frame, args[0]) { AggregateStoreSize = size * 4 }, address, ..stores,
            new(7, OpCode.Move, result, new MemoryOperand(pointer)) { MemoryAccessSize = size * 4 }, new(8, OpCode.Return, result)]);
        method.ParameterLocals = args.ToList(); method.Locals = [..args, frame, pointer, ..cells, result]; method.AnalysisWarnings = [];
        if (extracted)
        {
            var block = method.ControlFlowGraph.Blocks.Single(b => b.Instructions.Contains(address));
            for (var i = 0; i < 4; i++)
            {
                var lane = new LocalVariable("lane" + i, new Register(null, "LANE" + i)); method.Locals.Add(lane);
                block.Instructions.Insert(block.Instructions.IndexOf(address), new(-1, OpCode.ExtractFloatAggregate, lane, type, args[1], new Immediate(i)));
                stores[i].SetOperand(1, lane);
            }
        }
        return new(method, address, stores, cells[0]);
    }

    [Test]
    public void AddressPreparedBeforeScalarStoresReadsAllNewComponents([Values(false, true)] bool wide, [Values(false, true)] bool extracted)
    {
        var f = Build(wide, extracted); StructSlotFieldTyping.Run(f.Method);
        Assert.That(f.Stores.All(i => i.Operands[0] is FieldReference), Is.True);
        HfaValueRecovery.Run(f.Method); LocalVariables.ResolveTypesAndFields(f.Method);
        PointerStoreFolding.Run(f.Method); DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!; var random = new Random(367);
        for (var trial = 0; trial < 3000; trial++)
        {
            var a = Activator.CreateInstance(run.GetParameters()[0].ParameterType)!; var b = Activator.CreateInstance(a.GetType())!;
            var expected = new long[4]; var original = new long[4];
            for (var i = 0; i < 4; i++)
            {
                expected[i] = wide ? random.NextInt64(long.MinValue, long.MaxValue) : random.Next(int.MinValue, int.MaxValue);
                original[i] = wide ? random.NextInt64(long.MinValue, long.MaxValue) : random.Next(int.MinValue, int.MaxValue);
                object Number(long bits) => wide ? (object)BitConverter.Int64BitsToDouble(bits) : BitConverter.Int32BitsToSingle((int)bits);
                a.GetType().GetField("F" + i)!.SetValue(a, Number(original[i])); b.GetType().GetField("F" + i)!.SetValue(b, Number(expected[i]));
            }
            var actual = run.Invoke(null, [a, b])!;
            for (var i = 0; i < 4; i++)
            {
                long Bits(object value) => wide ? BitConverter.DoubleToInt64Bits((double)value) : BitConverter.SingleToInt32Bits((float)value);
                Assert.That(Bits(actual.GetType().GetField("F" + i)!.GetValue(actual)!), Is.EqualTo(expected[i]));
                Assert.That(Bits(a.GetType().GetField("F" + i)!.GetValue(a)!), Is.EqualTo(original[i]));
            }
        }
    }

    [TestCase("no-address")] [TestCase("address-after-store")] [TestCase("unknown-width")]
    [TestCase("wrong-width")] [TestCase("ordered")] [TestCase("integer-bits")] [TestCase("other-type")]
    public void UnprovedScalarRootWritesKeepTheirOwnStorage(string shape)
    {
        var f = Build(false); var store = f.Stores[0]; var block = f.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(store));
        switch (shape)
        {
            case "no-address": f.Address.OpCode = OpCode.Nop; f.Address.SetOperands(); break;
            case "address-after-store": block.Instructions.Remove(f.Address); block.Instructions.Insert(block.Instructions.IndexOf(store) + 1, f.Address); break;
            case "unknown-width": store.NativeMemoryAccess = null; break;
            case "wrong-width": store.MemoryAccessSize = 8; store.NativeMemoryAccess = new(8, 64, false, true, false); break;
            case "ordered": store.NativeMemoryAccess = new(4, 32, false, true, true); break;
            case "integer-bits": store.NativeMemoryAccess = new(4, 32, false, false, false); break;
            case "other-type": store.SetOperand(1, new LocalVariable("other", new Register(null, "OTHER"), _app.SystemTypes.SystemInt32Type)); break;
        }
        StructSlotFieldTyping.Run(f.Method);
        Assert.That(store.Operands[0], Is.SameAs(f.First));
    }
}
