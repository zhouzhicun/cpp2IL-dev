using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class BranchValueArgumentRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private static LocalVariable Slot(int offset) => new("slot", new Register(null, $"stack_-{-offset:X}"));
    private static Instruction Move(IOperand to, IOperand from, int width = 0) => new(-1, OpCode.Move, to, from) { MemoryAccessSize = width };
    private sealed record Flow(MethodAnalysisContext Method, MethodAnalysisContext Callee, Block Field, Block Array, Block Merge,
        Instruction Call, Instruction Phi, List<Instruction> FieldLoads, List<Instruction> Stores);

    private Flow Build(bool reverseEdges = false, bool mutate = false, bool nested = false)
    {
        var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Value" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        if (nested)
        {
            var pairDefinition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Pair" + Guid.NewGuid().ToString("N"),
                _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            pairDefinition.InjectFieldContext("First", _app.SystemTypes.SystemSingleType, FieldAttributes.Public);
            pairDefinition.InjectFieldContext("Second", _app.SystemTypes.SystemSingleType, FieldAttributes.Public);
            var pair = new GenericInstanceTypeAnalysisContext(pairDefinition, []);
            for (var i = 0; i < 8; i++) definition.InjectFieldContext("Part" + i, pair, FieldAttributes.Public);
        }
        else for (var i = 0; i < 16; i++) definition.InjectFieldContext("Part" + i, _app.SystemTypes.SystemSingleType, FieldAttributes.Public);
        var value = new GenericInstanceTypeAnalysisContext(definition, []);
        var holderDefinition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Holder" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        holderDefinition.InjectFieldContext("Data", value, FieldAttributes.Public);
        var holder = new GenericInstanceTypeAnalysisContext(holderDefinition, []);
        var arrayType = new SzArrayTypeAnalysisContext(value);
        var method = definition.InjectMethodContext("Choose", value, MethodAttributes.Public | MethodAttributes.Static,
            _app.SystemTypes.SystemBooleanType, holder, arrayType, _app.SystemTypes.SystemInt32Type);
        var callee = definition.InjectMethodContext("Consume", value, MethodAttributes.Public | MethodAttributes.Static, value);
        var choose = L("choose", _app.SystemTypes.SystemBooleanType); var owner = L("owner", holder);
        var array = L("array", arrayType); var index = L("index", _app.SystemTypes.SystemInt32Type);
        var length = L("length", index.Type); var ok = L("ok", choose.Type);
        var check = new Block(); var guard = new Block(); var fieldBlock = new Block(); var arrayBlock = new Block(); var merge = new Block();
        var failure = new Block { Instructions = [new(-1, OpCode.Throw, new Immediate(0))] };
        check.Instructions.Add(new(-1, OpCode.ConditionalJump, fieldBlock, choose));
        guard.Instructions.AddRange([Move(length, new ArrayLength(array)),
            new(-1, OpCode.CheckLessUnsigned, ok, index, length) { IntegerComparisonWidth = 32 },
            new(-1, OpCode.ConditionalJump, arrayBlock, ok)]);
        var root = GenericInstanceFieldLayout.Layout(holder, 8).Single();
        var fields = GenericInstanceFieldLayout.Layout(value, 8).ToArray();
        var field = new FieldReference(root.Field, owner, (int)root.Offset);
        var bytes = L("bytes", _app.SystemTypes.SystemInt64Type); var pointer = L("pointer");
        arrayBlock.Instructions.AddRange([new(-1, OpCode.Multiply, bytes, index, new Immediate(64)) { IntegerArithmeticWidth = 64 },
            new(-1, OpCode.Add, pointer, array, bytes) { IntegerArithmeticWidth = 64 }]);
        List<Instruction> fieldLoads = [], fieldStores = [], arrayStores = [];
        for (var offset = 0; offset < 64; offset += 8)
        {
            var address = L("member" + offset, new ByRefTypeAnalysisContext(value));
            var lane = L("fieldLane" + offset); var arrayLane = L("arrayLane" + offset);
            fieldBlock.Instructions.Add(Move(address, new AddressOf(field)));
            var read = Move(lane, new FieldReference(fields[offset / (nested ? 8 : 4)].Field, address, offset), 8);
            fieldBlock.Instructions.Add(read); fieldLoads.Add(read);
            arrayBlock.Instructions.Add(Move(arrayLane, new MemoryOperand(pointer, addend: 32 + offset), 8));
            fieldStores.Add(Move(Slot(-256 + offset), lane, 8)); arrayStores.Add(Move(Slot(-128 + offset), arrayLane, 8));
        }
        fieldBlock.Instructions.AddRange(fieldStores); arrayBlock.Instructions.AddRange(arrayStores);
        if (mutate) fieldBlock.Instructions.Add(Move(field, new ArrayAccess(array, index)));
        fieldBlock.Instructions.Add(new(-1, OpCode.Jump, merge)); arrayBlock.Instructions.Add(new(-1, OpCode.Jump, merge));
        var selected = L("selected", value); var result = L("result", value);
        IOperand[] choices = [new AddressOf(Slot(-256)), new AddressOf(Slot(-128))];
        if (reverseEdges) System.Array.Reverse(choices);
        var phi = new Instruction(-1, OpCode.Phi, selected, choices[0], choices[1]);
        var call = new Instruction(-1, OpCode.Call, callee, result, selected);
        merge.Instructions.AddRange([phi, call, new(-1, OpCode.Return, result)]);
        var cfg = new ISILControlFlowGraph([]); cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, check, guard, fieldBlock, arrayBlock, merge, failure, cfg.ExitBlock];
        for (var i = 0; i < cfg.Blocks.Count; i++) cfg.Blocks[i].ID = i;
        void Link(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        Link(cfg.EntryBlock, check); Link(check, fieldBlock); Link(check, guard); Link(guard, arrayBlock); Link(guard, failure);
        if (reverseEdges) { Link(arrayBlock, merge); Link(fieldBlock, merge); } else { Link(fieldBlock, merge); Link(arrayBlock, merge); }
        Link(merge, cfg.ExitBlock); Link(failure, cfg.ExitBlock);
        method.ControlFlowGraph = cfg; method.ParameterLocals = [choose, owner, array, index];
        method.ParameterOperands = method.ParameterLocals.Select(l => (IOperand)l.Register).ToList(); method.AnalysisWarnings = [];
        for (var i = 0; i < method.ParameterLocals.Count; i++) method.ParameterLocals[i].Name = method.Parameters[i].ParameterName;
        method.Locals = cfg.Instructions.SelectMany(i => MatchContext.ReadLocals(i).Concat(i.Destination is LocalVariable l ? [l] : [])).Distinct().ToList();
        return new(method, callee, fieldBlock, arrayBlock, merge, call, phi, fieldLoads, fieldStores);
    }

    [TestCase(false, false)] [TestCase(true, false)] [TestCase(false, true)]
    [TestCase(false, false, true)] [TestCase(true, false, true)] [TestCase(false, true, true)]
    [TestCase(false, false, true, true)] [TestCase(true, false, true, true)] [TestCase(false, true, true, true)]
    [TestCase(false, false, false, false, true)] [TestCase(true, true, false, false, true)]
    public void BranchValuesExecuteWithoutReadingTheOtherBranch(bool reverse, bool mutate, bool rawFields = false, bool typeResolution = false, bool nested = false)
    {
        var f = Build(reverse, mutate, nested);
        if (rawFields)
        {
            var owner = f.Method.ParameterLocals[1];
            var alias = L("ownerAlias", owner.Type); f.Method.Locals.Add(alias);
            f.Field.Instructions.Insert(0, Move(alias, owner));
            var root = GenericInstanceFieldLayout.Layout(owner.Type!, 8).Single();
            for (var n = 0; n < f.FieldLoads.Count; n++)
            {
                // Mix resolved fields with raw lanes that cross inner scalar fields, using
                // different SSA aliases of the same metadata-backed reference owner.
                if (n % 3 != 0) f.FieldLoads[n].SetOperand(1,
                    new MemoryOperand(n % 2 == 0 ? alias : owner, addend: root.Offset + n * 8));
            }
        }
        var oldInputs = f.Phi.Operands.ToArray();
        if (typeResolution) LocalVariables.ResolveTypesAndFields(f.Method);
        else Assert.That(AggregateArrayLoadRecovery.Run(f.Method), Is.True);
        Assert.That(f.Phi.Operands, Is.EqualTo(oldInputs), "Preserve pointer consumers");
        Assert.That(f.Call.Operands[2], Is.Not.SameAs(f.Phi.Destination));
        for (var i = 0; i < 4; i++) DeadCodeEliminator.Run(f.Method);
        SsaSimplifier.Run(f.Method); SsaForm.Remove(f.Method); CopyCoalescer.Run(f.Method); Simplifier.Simplify(f.Method);
        DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        var harness = new AggregateExecutionHarness(_app); var target = harness.Method(f.Callee);
        target.CilMethodBody = new CilMethodBody(); target.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0); target.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Method).GetMethod("Choose")!; var holderType = run.GetParameters()[1].ParameterType;
        var valueType = run.GetParameters()[2].ParameterType.GetElementType()!;
        for (var n = 0; n < 100; n++)
        {
            var a = Enumerable.Range(0, 16).Select(i => (object)(float)(n * 100 + i)).ToArray();
            var b = Enumerable.Range(0, 16).Select(i => (object)(float)(-n * 100 - i - 1)).ToArray();
            var ai = 0; var bi = 0; var first = AggregateExecutionHarness.Make(valueType, a, ref ai); var second = AggregateExecutionHarness.Make(valueType, b, ref bi);
            var holder = Activator.CreateInstance(holderType)!; holderType.GetField("Data")!.SetValue(holder, first);
            var array = System.Array.CreateInstance(valueType, 1); array.SetValue(second, 0);
            Assert.That(AggregateExecutionHarness.Flatten(run.Invoke(null, [true, holder, mutate ? array : null, 0])!), Is.EqualTo(a));
            Assert.That(AggregateExecutionHarness.Flatten(run.Invoke(null, [false, null, array, 0])!), Is.EqualTo(b));
        }
    }

    [TestCase("gap")] [TestCase("outside")] [TestCase("ordered")]
    [TestCase("owner_redefined")] [TestCase("signed")]
    public void RawFieldLanesRequireOneCompleteStableMetadataRegion(string kind)
    {
        var f = Build(); var owner = f.Method.ParameterLocals[1];
        var root = GenericInstanceFieldLayout.Layout(owner.Type!, 8).Single();
        for (var n = 0; n < f.FieldLoads.Count; n++)
            f.FieldLoads[n].SetOperand(1, new MemoryOperand(owner, addend: root.Offset + n * 8));
        switch (kind)
        {
            case "gap": f.FieldLoads[3].MemoryAccessSize = 4; break;
            case "outside": f.FieldLoads[^1].SetOperand(1, new MemoryOperand(owner, addend: root.Offset + 64)); break;
            case "ordered": f.FieldLoads[3].NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "signed": f.FieldLoads[3].NativeMemoryAccess = new(8, 64, true, false, false); break;
            case "owner_redefined":
                f.Field.Instructions.Insert(f.Field.Instructions.IndexOf(f.FieldLoads[3]), Move(owner, new Immediate(0))); break;
        }
        var original = f.Call.Operands[2];
        Assert.That(AggregateArrayLoadRecovery.Run(f.Method), Is.False);
        Assert.That(f.Call.Operands[2], Is.SameAs(original));
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Any(i => i.AggregateStoreSize > 0), Is.False);
    }

    [TestCase("missing_lane")] [TestCase("overlap")] [TestCase("unknown_effect")]
    [TestCase("merge_call")] [TestCase("field_offset")] [TestCase("ordered")]
    public void IncompleteEdgeProofDoesNotPartiallyRewritePhi(string kind)
    {
        var f = Build(); var original = f.Call.Operands[2];
        switch (kind)
        {
            case "missing_lane": f.Field.Instructions.Remove(f.Stores[0]); break;
            case "overlap": f.Field.Instructions.Insert(f.Field.Instructions.Count - 1, Move(Slot(-252), new Immediate(1), 4)); break;
            case "unknown_effect": f.Field.Instructions.Insert(f.Field.Instructions.Count - 1, new(-1, OpCode.CallVoid, new Immediate(7))); break;
            case "merge_call": f.Merge.Instructions.Insert(1, new(-1, OpCode.CallVoid, new Immediate(7))); break;
            case "field_offset": ((FieldReference)f.FieldLoads[0].Operands[1]).Offset = 4; break;
            case "ordered": f.FieldLoads[0].NativeMemoryAccess = new(8, 64, false, false, true); break;
        }
        Assert.That(AggregateArrayLoadRecovery.Run(f.Method), Is.False);
        Assert.That(f.Call.Operands[2], Is.SameAs(original));
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Any(i => i.AggregateStoreSize > 0), Is.False);
    }
}
