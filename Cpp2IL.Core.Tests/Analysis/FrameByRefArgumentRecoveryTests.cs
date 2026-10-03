using System;
using AsmResolver.DotNet.Signatures;
using System.Linq;
using System.Reflection;
using System.Collections.Generic;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameByRefArgumentRecoveryTests
{
    [TestCase(false, "valid")] [TestCase(true, "valid")]
    [TestCase(false, "field_initializer")] [TestCase(true, "field_initializer")]
    [TestCase(false, "same_type")] [TestCase(true, "same_type")]
    [TestCase(false, "same_type_view")]
    [TestCase(false, "unknown_literal")] [TestCase(true, "unknown_literal")]
    [TestCase(false, "unknown_narrow_move")] [TestCase(false, "unknown_memory_move")]
    [TestCase(false, "missing")] [TestCase(false, "clobber_before")]
    [TestCase(false, "clobber_after")] [TestCase(false, "overwrite_after")]
    [TestCase(false, "second_ref_call")] [TestCase(false, "escaped_address")]
    [TestCase(false, "padding")] [TestCase(false, "ordered")]
    [TestCase(false, "truncated_address")] [TestCase(false, "native_pointer_load")]
    [TestCase(false, "alternate_ssa_escape")] [TestCase(false, "interior_escape")]
    [TestCase(false, "narrow_source")]
    [TestCase(false, "unaligned_read")] [TestCase(false, "duplicate_ref")]
    [TestCase(false, "unknown_after")]
    public void ReusedFrameRegionUsesTheRefWritebackNotItsOldSsaSnapshot(bool pairRead, string evidence)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes; var assembly = app.Assemblies.First();
        var suffix = Guid.NewGuid().ToString("N");
        var oldDefinition = new InjectedTypeAnalysisContext(assembly, "Independent", "OldValue" + suffix, t.SystemValueTypeType,
            TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < 4; i++) oldDefinition.InjectFieldContext("Old" + i, t.SystemSingleType, FieldAttributes.Public);
        var oldType = new GenericInstanceTypeAnalysisContext(oldDefinition, []);
        var newDefinition = new InjectedTypeAnalysisContext(assembly, "Independent", "NewValue" + suffix, t.SystemValueTypeType,
            TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < 3; i++) newDefinition.InjectFieldContext("Member" + i, t.SystemSingleType, FieldAttributes.Public);
        if (evidence == "padding") newDefinition.InjectFieldContext("Tail", t.SystemByteType, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(newDefinition, []);
        var owner = new InjectedTypeAnalysisContext(assembly, "Independent", "Mutator" + suffix, t.SystemObjectType, TypeAttributes.Public);
        var callee = owner.InjectMethodContext("Mutate", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static,
            new ByRefTypeAnalysisContext(type), t.SystemSingleType);
        var unknown = owner.InjectMethodContext("Opaque", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static);
        var method = owner.InjectMethodContext("Run", t.SystemSingleType, MethodAttributes.Public | MethodAttributes.Static,
            t.SystemUInt64Type, t.SystemSingleType, t.SystemSingleType);
        LocalVariable Local(string name, TypeAnalysisContext? localType, string? register = null) => new(name, new(null, register ?? name), localType);
        var input = Local(method.Parameters[0].ParameterName, t.SystemUInt64Type) ; input.ParameterIndex = 0;
        var high = Local(method.Parameters[1].ParameterName, t.SystemSingleType); high.ParameterIndex = 1;
        var delta = Local(method.Parameters[2].ParameterName, t.SystemSingleType); delta.ParameterIndex = 2;
        var storageType = evidence is "same_type" or "same_type_view" or "unknown_literal" or "unknown_narrow_move" or "unknown_memory_move" ? type : oldType;
        var old = Local("old", storageType, "stack_-40_v1");
        var first = Local("first", t.SystemUInt64Type, "stack_-40_v2");
        var third = Local("third", t.SystemSingleType, "stack_-38_v2");
        var pointer = Local("pointer", new ByRefTypeAnalysisContext(storageType));
        var a = Local("a", t.SystemSingleType); var b = Local("b", t.SystemSingleType); var c = Local("c", t.SystemSingleType);
        var pair = Local("pair", t.SystemUInt64Type); var lowWord = Local("lo", t.SystemUInt32Type); var highWord = Local("hi", t.SystemUInt32Type);
        var sum = Local("sum", t.SystemSingleType); var result = Local("result", t.SystemSingleType);
        Instruction Native(LocalVariable destination, IOperand source, int width, bool floating) => new(-1, OpCode.Move, destination, source)
        { Address = 0x8000, MemoryAccessSize = width, NativeMemoryAccess = new(width, width * 8, false, floating, evidence == "ordered") };
        if (evidence == "duplicate_ref") callee = owner.InjectMethodContext("MutateAliased", t.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, new ByRefTypeAnalysisContext(type), new ByRefTypeAnalysisContext(type));
        var call = new Instruction(-1, OpCode.CallVoid, callee, pointer, evidence == "duplicate_ref" ? pointer : delta);
        var instructions = new List<Instruction> { new(-1, OpCode.Move, old, new Immediate(0)),
            // Address construction is deliberately before the new region's native stores.
            new(-1, OpCode.Move, pointer, new AddressOf(old))
            { IntegerMoveWidth = evidence == "truncated_address" ? 32 : 64,
                NativeMemoryAccess = evidence == "native_pointer_load" ? new(8, 64, false, false, false) : null },
            Native(first, evidence == "narrow_source" ? high : input, 8, true) };
        if (evidence.StartsWith("unknown_", StringComparison.Ordinal) && evidence != "unknown_after")
        {
            var untyped = Local("untypedBits", null);
            var bits = (ulong)(uint)BitConverter.SingleToInt32Bits(17.25f) << 32 | (uint)BitConverter.SingleToInt32Bits(-11.5f);
            instructions[^1].SetOperand(1, untyped);
            instructions.Insert(instructions.Count - 1, new(-1, OpCode.Move, untyped, new Immediate(unchecked((long)bits)))
            { IntegerMoveWidth = evidence == "unknown_narrow_move" ? 32 : 64,
                NativeMemoryAccess = evidence == "unknown_memory_move" ? new(8, 64, false, false, false) : null });
        }
        if (evidence != "missing")
        {
            var initializeThird = Native(third, high, 4, true);
            if (evidence == "field_initializer") initializeThird.SetOperand(0,
                new FieldReference(GenericInstanceFieldLayout.Layout(oldType, 8).Single(f => f.Offset == 8).Field, old, 8));
            instructions.Add(initializeThird);
        }
        if (evidence == "clobber_before") instructions.Add(new(-1, OpCode.CallVoid, unknown));
        if (evidence == "escaped_address") instructions.Add(new(-1, OpCode.Move, new MemoryOperand(delta), pointer));
        if (evidence is "alternate_ssa_escape" or "interior_escape")
        {
            var aliasSlot = Local("otherSlot", oldType, "stack_-40_v0");
            var escaped = Local("escaped", new ByRefTypeAnalysisContext(oldType));
            instructions.Add(new(-1, OpCode.Move, escaped, new AddressOf(evidence == "interior_escape"
                ? new FieldReference(oldDefinition.Fields[1], aliasSlot, 4) : aliasSlot)));
            instructions.Add(new(-1, OpCode.Move, new MemoryOperand(delta), escaped));
        }
        instructions.Add(call);
        if (evidence == "clobber_after") instructions.Add(new(-1, OpCode.CallVoid, unknown));
        if (evidence == "unknown_after") instructions.Add(new(-1, OpCode.NotImplemented, new StringLiteral("unknown native effect")));
        if (evidence == "second_ref_call") instructions.Add(new(-1, OpCode.CallVoid, callee, pointer, delta));
        if (evidence == "overwrite_after") instructions.Add(Native(first, new Immediate(0), 8, true));
        if (pairRead)
        {
            instructions.Add(Native(pair, first, 8, true));
            instructions.AddRange([new(-1, OpCode.ExtractIntegerWord, lowWord, t.SystemUInt32Type, pair, new Immediate(0)),
                new(-1, OpCode.ExtractIntegerWord, highWord, t.SystemUInt32Type, pair, new Immediate(4)),
                new(-1, OpCode.BitCast, a, t.SystemSingleType, lowWord, t.SystemUInt32Type),
                new(-1, OpCode.BitCast, b, t.SystemSingleType, highWord, t.SystemUInt32Type)]);
        }
        else
        {
            var second = Local("second", t.SystemSingleType, "stack_-3C_v2");
            IOperand Source(long offset, IOperand raw) => evidence == "same_type_view"
                ? new FieldReference(GenericInstanceFieldLayout.Layout(type, 8).Single(f => f.Offset == offset).Field, old, (int)offset) : raw;
            instructions.Add(Native(a, Source(0, evidence == "unaligned_read" ? Local("unaligned", t.SystemUInt32Type, "stack_-3E_v2") : first), 4, true));
            instructions.Add(Native(b, Source(4, second), 4, true));
        }
        instructions.AddRange([Native(c, evidence == "same_type_view"
            ? new FieldReference(GenericInstanceFieldLayout.Layout(type, 8).Single(f => f.Offset == 8).Field, old, 8) : third, 4, true),
            new(-1, OpCode.Add, sum, a, b) { FloatingArithmeticWidth = 32 },
            new(-1, OpCode.Add, result, sum, c) { FloatingArithmeticWidth = 32 }, new(-1, OpCode.Return, result)]);
        for (var i = 0; i < instructions.Count; i++) instructions[i].Index = i;
        method.ControlFlowGraph = new(instructions);
        method.ParameterLocals = [input, high, delta];
        method.Locals = instructions.SelectMany(i => i.Operands).OfType<LocalVariable>().Append(old).Distinct().ToList();
        method.AnalysisWarnings = [];
        var originalAddress = call.Operands[1];
        var valid = evidence is "valid" or "field_initializer" or "same_type" or "same_type_view" or "unknown_literal";
        Assert.That(FrameByRefArgumentRecovery.Run(method), Is.EqualTo(valid));
        if (!valid)
        { Assert.That(call.Operands[1], Is.SameAs(originalAddress)); return; }
        Assert.That(call.Operands[1], Is.TypeOf<AddressOf>());
        Assert.That(old.Type, Is.SameAs(storageType), "Earlier storage lifetime must retain its own layout.");
        Assert.That(FrameByRefArgumentRecovery.Run(method), Is.False, "The new managed storage is not another native frame candidate.");
        IntegerWordExtractionRecovery.Run(method);
        MetadataResolver.ResolveFieldOffsets(method);
        PackedFloatSnapshotRecovery.Run(method);
        IntegerWordExtractionRecovery.Run(method);
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var harness = new AggregateExecutionHarness(app); var target = harness.Method(callee);
        var definition = (TypeDefinition)harness.Signature(type).ToTypeDefOrRef();
        target.CilMethodBody = new CilMethodBody(); var il = target.CilMethodBody.Instructions;
        foreach (var field in definition.Fields)
        {
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldfld, field);
            il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Add); il.Add(CilOpCodes.Stfld, field);
        }
        il.Add(CilOpCodes.Ret);
        var run = harness.Emit(method).GetMethod("Run")!;
        foreach (var x in new[] { -123.5f, -0f, 0f, 1f, 234f })
        foreach (var y in new[] { -75f, 0f, 2.5f })
        foreach (var z in new[] { -4f, 0f, 88.5f })
        {
            var bits = (ulong)(uint)BitConverter.SingleToInt32Bits(y) << 32 | (uint)BitConverter.SingleToInt32Bits(x);
            const float adjustment = 17.5f;
            var expectedX = evidence == "unknown_literal" ? -11.5f : x;
            var expectedY = evidence == "unknown_literal" ? 17.25f : y;
            Assert.That(run.Invoke(null, [bits, z, adjustment]), Is.EqualTo((expectedX + adjustment) + (expectedY + adjustment) + (z + adjustment)));
        }
    }
}
