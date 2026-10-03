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

public class FrameStructPaddingArgumentTests
{
    [TestCase("valid")] [TestCase("source_overwritten")]
    [TestCase("unknown_bool")] [TestCase("cross_next_field")] [TestCase("late_missing")]
    [TestCase("floating_source")] [TestCase("floating_source_overwritten")]
    public void MixedReferencesIntegersAndBooleanUseOnlyTheirMetadataBytes(string evidence)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var definition = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "MixedPadding" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        definition.InjectFieldContext("First", t.SystemObjectType, FieldAttributes.Public);
        definition.InjectFieldContext("Flag", t.SystemBooleanType, FieldAttributes.Public);
        if (evidence == "cross_next_field") definition.InjectFieldContext("Adjacent", t.SystemInt32Type, FieldAttributes.Public);
        definition.InjectFieldContext("Second", t.SystemObjectType, FieldAttributes.Public);
        definition.InjectFieldContext("Count", t.SystemInt32Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(definition, []);
        Assert.That(GenericInstanceFieldLayout.Layout(type, 8).Select(f => f.Offset),
            Is.EqualTo(evidence == "cross_next_field" ? new long[] { 0, 8, 12, 16, 24 } : new long[] { 0, 8, 16, 24 }));
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "MixedConsumer" + Guid.NewGuid().ToString("N"),
            t.SystemObjectType, TypeAttributes.Public);
        var callee = owner.InjectMethodContext("Identity", type, MethodAttributes.Public | MethodAttributes.Static, type);
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static,
            t.SystemObjectType, t.SystemUInt64Type, t.SystemObjectType, t.SystemUInt64Type);
        var args = method.Parameters.Select((p, i) => new LocalVariable(p.ParameterName, new(null, "P" + i), p.ParameterType)
            { ParameterIndex = i }).ToArray();
        LocalVariable Local(string name, TypeAnalysisContext? localType, string? register = null) => new(name, new(null, register ?? name), localType);
        var old = Local("old", t.SystemObjectType, "stack_-100_v0");
        var pointer = Local("pointer", new ByRefTypeAnalysisContext(type));
        var first = Local("first", t.SystemObjectType, "stack_-100_v1");
        var flag = Local("flag", evidence is "unknown_bool" or "floating_source" or "floating_source_overwritten" ? null : t.SystemUInt64Type, "stack_-F8_v1");
        var second = Local("second", t.SystemObjectType, "stack_-F0_v1");
        var count = Local("count", t.SystemUInt64Type, "stack_-E8_v1");
        var referenceSnapshot = Local("referenceSource", t.SystemObjectType);
        var integerSnapshot = Local("integerSource", t.SystemUInt64Type);
        var floatingSnapshot = Local("floatingSource", null);
        var result = Local("result", type);
        Instruction Store(LocalVariable destination, IOperand source, int width = 8) => new(-1, OpCode.Move, destination, source)
            { MemoryAccessSize = width, NativeMemoryAccess = new(width, width * 8, false, false, false) };
        var instructions = new List<Instruction>
        {
            new(-1, OpCode.Move, pointer, new AddressOf(old)),
            new(-1, OpCode.Move, referenceSnapshot, args[0]), new(-1, OpCode.Move, integerSnapshot, args[3]),
            Store(first, referenceSnapshot), Store(flag, evidence == "floating_source" ? new FloatLiteral(1.0f)
                : evidence == "floating_source_overwritten" ? floatingSnapshot : args[1]),
            Store(second, args[2])
        };
        if (evidence == "floating_source_overwritten")
        {
            instructions.Insert(3, new(-1, OpCode.Move, floatingSnapshot, new FloatLiteral(1.0f)));
            instructions.Add(new(-1, OpCode.Move, floatingSnapshot, new Immediate(0)));
        }
        if (evidence != "late_missing") instructions.Add(Store(count, integerSnapshot));
        if (evidence == "source_overwritten") instructions.AddRange([
            new(-1, OpCode.Move, referenceSnapshot, args[2]), new(-1, OpCode.Move, integerSnapshot, new Immediate(0))]);
        var call = new Instruction(-1, OpCode.Call, callee, result, pointer);
        instructions.Add(call); instructions.Add(new(-1, OpCode.Return, result));
        for (var i = 0; i < instructions.Count; i++) instructions[i].Index = i;
        method.ControlFlowGraph = new(instructions); method.ParameterLocals = args.ToList();
        method.Locals = instructions.SelectMany(i => i.Operands).OfType<LocalVariable>().Append(old).Distinct().ToList();
        method.AnalysisWarnings = [];
        var originalLocals = method.Locals.Count;
        var valid = evidence is not ("late_missing" or "floating_source" or "floating_source_overwritten");
        Assert.That(FrameStructArgumentRecovery.Run(method), Is.EqualTo(valid));
        if (!valid)
        {
            Assert.That(call.Operands[2], Is.SameAs(pointer));
            Assert.That(method.Locals.Count, Is.EqualTo(originalLocals), "An uncommitted projection must not leak locals into the next pass.");
            Assert.That(FrameStructArgumentRecovery.Run(method), Is.False);
            Assert.That(method.Locals.Count, Is.EqualTo(originalLocals));
            return;
        }
        Assert.That(FrameStructArgumentRecovery.Run(method), Is.False);
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var harness = new AggregateExecutionHarness(app);
        var target = harness.Method(callee); target.CilMethodBody = new CilMethodBody();
        target.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); target.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(method).GetMethod("Run")!;
        foreach (var booleanBits in new ulong[] { 0, 1, 0x100, 0xABCDEF01_23450000, 0xFF000001_00000080 })
        foreach (var integerBits in new ulong[] { 0, 0xFFFFFFFF_00000001, 0x76543210_80000000, 0x12345678_FFFFFFFF })
        {
            var firstObject = new object(); var secondObject = new object();
            var value = run.Invoke(null, [firstObject, booleanBits, secondObject, integerBits])!;
            var reflected = value.GetType();
            Assert.That(reflected.GetField("First")!.GetValue(value), Is.SameAs(firstObject));
            Assert.That(reflected.GetField("Second")!.GetValue(value), Is.SameAs(secondObject));
            Assert.That(reflected.GetField("Flag")!.GetValue(value), Is.EqualTo((booleanBits & 255) != 0));
            if (evidence == "cross_next_field")
                Assert.That(reflected.GetField("Adjacent")!.GetValue(value), Is.EqualTo(unchecked((int)(booleanBits >> 32))));
            Assert.That(reflected.GetField("Count")!.GetValue(value), Is.EqualTo(unchecked((int)(uint)integerBits)));
        }
    }
}
