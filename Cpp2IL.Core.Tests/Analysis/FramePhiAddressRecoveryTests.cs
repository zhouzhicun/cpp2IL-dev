using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FramePhiAddressRecoveryTests
{
    private sealed record Fixture(ApplicationAnalysisContext App, MethodAnalysisContext Method,
        Instruction Store, Instruction Load, IOperand OriginalRead, Instruction? InterveningWrite);

    // The first diamond chooses either a frame base or null. The second tests the same
    // SSA boolean: the null value is used only on the path that instead takes a direct
    // field address. Thus both feasible inputs of the final phi name base + 32.
    private static Fixture Build(string variant)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var types = app.SystemTypes;
        var layout = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "ConditionalStorage" + Guid.NewGuid().ToString("N"),
            types.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < 4; i++) layout.InjectFieldContext("Prefix" + i, types.SystemInt64Type, FieldAttributes.Public);
        layout.InjectFieldContext("Payload", types.SystemObjectType, FieldAttributes.Public);
        var valueType = new GenericInstanceTypeAnalysisContext(layout, []);
        Assert.That(GenericInstanceFieldLayout.Layout(valueType, 8).Last().Offset, Is.EqualTo(32));
        var method = layout.InjectMethodContext("Flow", types.SystemObjectType, MethodAttributes.Public | MethodAttributes.Static,
            types.SystemBooleanType, types.SystemObjectType, types.SystemObjectType, types.SystemBooleanType);
        var arguments = method.Parameters.Select((p, i) => new LocalVariable(p.ParameterName, new(null, "P" + i), p.ParameterType)
            { ParameterIndex = i }).ToArray();
        var locals = new List<LocalVariable>(arguments);
        LocalVariable Local(string name, TypeAnalysisContext? type, string? register = null)
        {
            var local = new LocalVariable(name, new(null, register ?? name), type); locals.Add(local); return local;
        }
        var storage = Local("storage", valueType, "stack_-80_v0");
        var field = Local("previousField", types.SystemObjectType, "stack_-60_v0");
        var adjacent = Local("adjacentField", types.SystemObjectType, "stack_-58_v0");
        var condition0 = Local("condition0", types.SystemBooleanType);
        var condition1 = Local("condition1", types.SystemBooleanType);
        var cmpValue = Local("cmpValue", types.SystemInt64Type);
        var predicate = Local("predicate", types.SystemBooleanType);
        var nullPointer = Local("nullPointer", types.SystemIntPtrType);
        var framePointer = Local("framePointer", types.SystemIntPtrType);
        var basePhi = Local("basePhi", types.SystemIntPtrType);
        var direct = Local("direct", types.SystemIntPtrType);
        var derived = Local("derived", types.SystemIntPtrType);
        var selected = Local("selected", types.SystemIntPtrType);
        var loaded = Local("loaded", types.SystemObjectType);
        Instruction Native(IOperand destination, IOperand source) => new(-1, OpCode.Move, destination, source)
            { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
        var store = Native(new MemoryOperand(selected), arguments[2]);
        var load = Native(loaded, field);
        var start = new Block(); var nullBranch = new Block(); var baseBranch = new Block();
        var baseJoin = new Block(); var directBranch = new Block(); var derivedBranch = new Block(); var finalJoin = new Block();
        var cfg = new ISILControlFlowGraph([]);
        cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, start, nullBranch, baseBranch, baseJoin, directBranch, derivedBranch, finalJoin, cfg.ExitBlock];
        void Link(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }
        Link(cfg.EntryBlock, start); Link(start, nullBranch); Link(start, baseBranch);
        Link(nullBranch, baseJoin); Link(baseBranch, baseJoin);
        Link(baseJoin, directBranch); Link(baseJoin, derivedBranch);
        Link(directBranch, finalJoin); Link(derivedBranch, finalJoin); Link(finalJoin, cfg.ExitBlock);
        start.Instructions = [Native(field, arguments[1]), new(-1, OpCode.Move, predicate, arguments[0]),
            new(-1, OpCode.CheckEqual, condition0, predicate, new Immediate(0)) { IntegerComparisonWidth = 32 },
            new(-1, OpCode.ConditionalJump, baseBranch, condition0)];
        if (variant is "cmp_zero" or "cmp_nonzero" or "cmp_width_mismatch")
        {
            start.Instructions.Insert(2, new(-1, OpCode.Subtract, cmpValue, predicate,
                new Immediate(variant == "cmp_nonzero" ? 1 : 0)) { IntegerArithmeticWidth = 32 });
            start.Instructions[3].SetOperand(1, cmpValue);
        }
        if (variant == "flags_across_call")
            start.Instructions.Insert(start.Instructions.Count - 1, new(-1, OpCode.CallVoid, new Immediate(0x234568)));
        nullBranch.Instructions = [new(-1, OpCode.Move, nullPointer, new Immediate(0)), new(-1, OpCode.Jump, baseJoin)];
        var take = new Instruction(-1, OpCode.Move, framePointer, new AddressOf(storage));
        if (variant == "truncated_pointer") take.IntegerMoveWidth = 32;
        baseBranch.Instructions = [take, new(-1, OpCode.Jump, baseJoin)];
        baseJoin.Instructions = [new(-1, OpCode.Phi, basePhi, nullPointer, framePointer)];
        if (variant == "overwritten_condition") baseJoin.Instructions.Add(new(-1, OpCode.Move, predicate, arguments[3]));
        baseJoin.Instructions.Add(new(-1, OpCode.CheckEqual, condition1,
            variant == "different_condition" ? arguments[3] : predicate, new Immediate(0))
            { IntegerComparisonWidth = variant == "cmp_width_mismatch" ? 64 : 32 });
        baseJoin.Instructions.Add(new(-1, OpCode.ConditionalJump, derivedBranch, condition1));
        directBranch.Instructions = [new(-1, OpCode.Move, direct, new AddressOf(variant == "different_offset" ? adjacent : field)),
            new(-1, OpCode.Jump, finalJoin)];
        derivedBranch.Instructions = [new(-1, OpCode.Add, derived, basePhi, new Immediate(32)) { IntegerArithmeticWidth = 64 },
            new(-1, OpCode.Jump, finalJoin)];
        finalJoin.Instructions = [new(-1, OpCode.Phi, selected, direct, derived)];
        if (variant is "pointer_x8_call" or "pointer_x22_call" or "pointer_x30_call")
            finalJoin.Instructions.Add(new(-1, OpCode.CallVoid, new Immediate(0x234560)));
        if (variant == "overwritten_pointer") finalJoin.Instructions.Add(new(-1, OpCode.Move, selected, new Immediate(0)));
        if (variant == "ordered_store") store.NativeMemoryAccess = new(8, 64, false, false, true);
        finalJoin.Instructions.Add(store);
        Instruction? interveningWrite = null;
        if (variant == "unknown_after_store")
            finalJoin.Instructions.Add(new(-1, OpCode.CallVoid, new Immediate(0x123456), new AddressOf(field)));
        if (variant == "overwrite_after_store")
            finalJoin.Instructions.Add(interveningWrite = Native(Local("laterField", types.SystemObjectType, "stack_-60_v1"), arguments[1]));
        finalJoin.Instructions.AddRange([load, new(-1, OpCode.Return, loaded)]);
        if (variant == "loop")
        {
            Link(finalJoin, baseJoin);
            finalJoin.Instructions.Insert(finalJoin.Instructions.Count - 1, new(-1, OpCode.ConditionalJump, baseJoin, arguments[0]));
        }
        var index = 0;
        for (var b = 0; b < cfg.Blocks.Count; b++)
        {
            cfg.Blocks[b].ID = b;
            foreach (var instruction in cfg.Blocks[b].Instructions) instruction.Index = index++;
            cfg.Blocks[b].CalculateBlockType();
        }
        // Feed the production entry point actual native registers. Both branch writes
        // target one physical register; SsaForm, not this fixture, creates their phis.
        Register NativeRegister(LocalVariable local)
        {
            if (local == nullPointer || local == framePointer || local == basePhi) return new(null, "BASE");
            if (local == direct || local == derived || local == selected) return new(null, variant switch
            {
                "pointer_x8_call" => "X8", "pointer_x22_call" => "X22", "pointer_x30_call" => "X30", _ => "SELECTED"
            });
            if (local == predicate && variant == "flags_across_call") return new(null, "X22");
            if (FrameSlots.OffsetOf(local) is { } offset) return new(null, offset < 0 ? $"stack_-{-offset:X}" : $"stack_{offset:X}");
            return local.Register.Copy();
        }
        IOperand NativeOperand(IOperand operand) => operand switch
        {
            LocalVariable local => NativeRegister(local),
            AddressOf address => new AddressOf(NativeOperand(address.Target)),
            MemoryOperand memory => new MemoryOperand(memory.Base == null ? null : NativeOperand(memory.Base),
                memory.Index == null ? null : NativeOperand(memory.Index), memory.Addend, memory.Scale),
            _ => operand
        };
        foreach (var instruction in cfg.Instructions)
        {
            if (instruction.OpCode == OpCode.Phi) { instruction.OpCode = OpCode.Nop; instruction.SetOperands(); continue; }
            for (var i = 0; i < instruction.Operands.Count; i++) instruction.SetOperand(i, NativeOperand(instruction.Operands[i]));
        }
        method.ControlFlowGraph = cfg; method.DominatorInfo = new(cfg);
        method.ParameterOperands = arguments.Select(a => (IOperand)NativeRegister(a)).ToList();
        method.ParameterLocals = []; method.Locals = []; method.AnalysisWarnings = [];
        SsaForm.Build(method);
        return new(app, method, store, load, load.Operands[1], interveningWrite);
    }

    [TestCase("valid")] [TestCase("cmp_zero")]
    public void RepeatedPredicateProvesBothFeasibleAddressesAndPreservesObjectIdentity(string variant)
    {
        var fixture = Build(variant);
        Assert.That(FramePhiAddressRecovery.Run(fixture.Method), Is.True);
        Assert.That(fixture.Store.Operands[0], Is.TypeOf<Register>());
        var stored = (Register)fixture.Store.Operands[0];
        Assert.That(FrameSlots.OffsetOf(stored), Is.EqualTo(-96));
        Assert.That(fixture.Load.Operands[1], Is.EqualTo(stored), "The real native read must observe the pointer store, not the old SSA null/value.");
        Assert.That(FramePhiAddressRecovery.Run(fixture.Method), Is.False);
        LocalVariables.CreateAll(fixture.Method); LocalVariables.ResolveTypesAndFields(fixture.Method);
        DeadCodeEliminator.Run(fixture.Method); SsaForm.Remove(fixture.Method);
        DeadCodeEliminator.Run(fixture.Method); LocalVariables.RemoveUnused(fixture.Method);
        var flow = new AggregateExecutionHarness(fixture.App).Emit(fixture.Method).GetMethod("Flow")!;
        foreach (var select in new[] { false, true })
        foreach (var irrelevant in new[] { false, true })
        {
            var oldValue = new object(); var actualValue = new object();
            Assert.That(flow.Invoke(null, [select, oldValue, actualValue, irrelevant]), Is.SameAs(actualValue));
            Assert.That(flow.Invoke(null, [select, oldValue, null, irrelevant]), Is.Null);
        }
    }

    [TestCase("different_offset")] [TestCase("different_condition")] [TestCase("overwritten_condition")]
    [TestCase("overwritten_pointer")] [TestCase("truncated_pointer")] [TestCase("ordered_store")] [TestCase("loop")]
    [TestCase("cmp_nonzero")] [TestCase("cmp_width_mismatch")]
    [TestCase("flags_across_call")]
    public void InconsistentOrUnstableAddressEvidencePreservesNativeStore(string variant)
    {
        var fixture = Build(variant); var original = fixture.Store.Operands.ToArray();
        var locals = fixture.Method.Locals.Count;
        Assert.That(FramePhiAddressRecovery.Run(fixture.Method), Is.False);
        Assert.That(fixture.Store.Operands, Is.EqualTo(original));
        Assert.That(fixture.Load.Operands[1], Is.EqualTo(fixture.OriginalRead));
        Assert.That(fixture.Method.Locals.Count, Is.EqualTo(locals));
    }

    [TestCase("unknown_after_store")] [TestCase("overwrite_after_store")]
    public void LaterMemoryEffectsPreventAStaleReadFromReusingTheEarlierPointerStore(string variant)
    {
        var fixture = Build(variant);
        Assert.That(FramePhiAddressRecovery.Run(fixture.Method), Is.True, "The destination proof remains valid; SSA must preserve the later write or address escape.");
        Assert.That(fixture.Store.Operands[0], Is.TypeOf<Register>());
        Assert.That(fixture.Load.Operands[1], Is.Not.EqualTo(fixture.Store.Operands[0]));
        if (fixture.InterveningWrite != null)
            Assert.That(fixture.Load.Operands[1], Is.EqualTo(fixture.InterveningWrite.Operands[0]));
    }

    [TestCase("pointer_x8_call", false)] [TestCase("pointer_x22_call", true)] [TestCase("pointer_x30_call", false)]
    public void UnknownNativeCallPreservesOnlyCalleeSavedAddressRegisters(string variant, bool survives)
    {
        var fixture = Build(variant);
        var original = fixture.Store.Operands[0];
        Assert.That(FramePhiAddressRecovery.Run(fixture.Method), Is.EqualTo(survives));
        if (survives)
        {
            Assert.That(fixture.Store.Operands[0], Is.TypeOf<Register>());
            Assert.That(fixture.Load.Operands[1], Is.EqualTo(fixture.Store.Operands[0]));
        }
        else Assert.That(fixture.Store.Operands[0], Is.EqualTo(original));
    }
}
