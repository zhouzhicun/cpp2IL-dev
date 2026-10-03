using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameWordArgumentTests
{
    [TestCase("valid")] [TestCase("untyped")] [TestCase("packed_float")]
    [TestCase("missing")] [TestCase("clobber")] [TestCase("unknown_call")] [TestCase("ordered")]
    public void CapturedWordsPopulateNestedFieldsThroughAnEarlierAddress(string scenario)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        GenericInstanceTypeAnalysisContext Shape(params TypeAnalysisContext[] members)
        {
            var shape = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Words" + Guid.NewGuid().ToString("N"),
                t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            for (var i = 0; i < members.Length; i++) shape.InjectFieldContext("F" + i, members[i], FieldAttributes.Public);
            return new(shape, []);
        }
        var triple = Shape(t.SystemSingleType, t.SystemSingleType, t.SystemSingleType);
        var aggregate = Shape(triple, triple);
        var pair = Shape(t.SystemSingleType, t.SystemSingleType);
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "WordCaller" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var callee = owner.InjectMethodContext("Identity", aggregate, MethodAttributes.Static | MethodAttributes.Public, aggregate);
        var method = owner.InjectMethodContext("Run", aggregate, MethodAttributes.Static | MethodAttributes.Public,
            scenario == "packed_float" ? pair : t.SystemUInt64Type, t.SystemUInt64Type, t.SystemUInt64Type);
        var args = method.Parameters.Select((p, i) => new LocalVariable("p" + i, new(null, "P" + i), p.ParameterType) { ParameterIndex = i }).ToArray();
        var old = new LocalVariable("old", new(null, "stack_-80_v0"));
        var pointer = new LocalVariable("pointer", new(null, "X0"), new ByRefTypeAnalysisContext(aggregate));
        var result = new LocalVariable("result", new(null, "RESULT"), aggregate);
        List<Instruction> body = [new(0, OpCode.Move, pointer, new AddressOf(old))];
        method.ParameterLocals = [..args]; method.Locals = [..args, old, pointer, result]; method.AnalysisWarnings = [];
        var stores = new List<Instruction>();
        for (var i = 0; i < (scenario == "missing" ? 2 : 3); i++)
        {
            var slot = new LocalVariable("word" + i, new(null, $"stack_-{0x80 - i * 8:X}_v1"), scenario == "untyped" ? null : t.SystemUInt64Type);
            IOperand source = args[i];
            if (i == 0 && scenario == "packed_float")
            {
                var packed = new LocalVariable("packed", new(null, "V0")); method.Locals.Add(packed);
                var address = new LocalVariable("sourceAddress", new(null, "X9"), new ByRefTypeAnalysisContext(pair)); method.Locals.Add(address);
                body.Add(new(-1, OpCode.Move, address, new AddressOf(args[0])));
                body.Add(new(-1, OpCode.Move, packed, new MemoryOperand(address))
                    { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, false) });
                source = packed;
            }
            var store = new Instruction(-1, OpCode.Move, slot, source)
                { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, scenario == "ordered") };
            body.Add(store); stores.Add(store); method.Locals.Add(slot);
        }
        if (scenario == "clobber")
        {
            var partial = new LocalVariable("partial", new(null, "stack_-7C_v2"), t.SystemUInt32Type); method.Locals.Add(partial);
            body.Add(new(-1, OpCode.Move, partial, new Immediate(1)) { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) });
        }
        if (scenario == "unknown_call") body.Add(new(-1, OpCode.IndirectCall, new Immediate(0x1000), new Immediate(0), pointer));
        var call = new Instruction(-1, OpCode.Call, callee, result, pointer);
        body.Add(call); body.Add(new(-1, OpCode.Return, result));
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ControlFlowGraph = new(body);
        if (scenario == "packed_float")
        {
            Assert.That(PackedFloatSnapshotRecovery.Run(method), Is.True);
            Assert.That(stores[0].OpCode, Is.EqualTo(OpCode.Move), "Address readers must retain a complete native frame write.");
            Assert.That(stores[0].MemoryAccessSize, Is.EqualTo(8));
        }
        var beforeLocals = method.Locals.Count;
        var valid = scenario is "valid" or "untyped" or "packed_float";
        Assert.That(FrameStructArgumentRecovery.Run(method), Is.EqualTo(valid));
        Assert.That(FrameStructArgumentRecovery.Run(method), Is.False);
        if (!valid)
        {
            Assert.That(call.Operands[2], Is.SameAs(pointer));
            Assert.That(method.Locals.Count, Is.EqualTo(beforeLocals)); return;
        }
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var harness = new AggregateExecutionHarness(app);
        var identity = harness.Method(callee); identity.CilMethodBody = new CilMethodBody();
        identity.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); identity.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(method).GetMethod("Run")!;
        var random = new Random(622);
        for (var trial = 0; trial < 128; trial++)
        {
            var words = trial == 0 ? new uint[] { 0x80000000, 0x7fc12345, 0xffc54321, 1, 0x7f800000, 0xff800000 }
                : Enumerable.Range(0, 6).Select(_ => (uint)random.NextInt64(0, 1L << 32)).ToArray();
            var raw = Enumerable.Range(0, 3).Select(i => (ulong)words[i * 2] | (ulong)words[i * 2 + 1] << 32).ToArray();
            object first = raw[0];
            if (scenario == "packed_float")
            {
                var at = 0;
                first = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType,
                    [BitConverter.Int32BitsToSingle(unchecked((int)words[0])), BitConverter.Int32BitsToSingle(unchecked((int)words[1]))], ref at);
            }
            var value = run.Invoke(null, [first, raw[1], raw[2]])!;
            for (var i = 0; i < 6; i++)
            {
                var nested = value.GetType().GetField("F" + i / 3)!.GetValue(value)!;
                var scalar = (float)nested.GetType().GetField("F" + i % 3)!.GetValue(nested)!;
                Assert.That(unchecked((uint)BitConverter.SingleToInt32Bits(scalar)), Is.EqualTo(words[i]));
            }
        }
    }
}
