using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using OpCode = Cpp2IL.Core.ISIL.OpCode;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameAddressableStorageTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static Register R(string name) => new(null, name);
    private static Instruction Move(int address, IOperand destination, IOperand source, int width) =>
        new(address, OpCode.Move, destination, source) { MemoryAccessSize = width, NativeMemoryAccess = new(width, 64, false, false, false) };
    private InjectedTypeAnalysisContext Owner() => new(_app.Assemblies.First(), "Independent", "AddressableFrame", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);

    private (MethodAnalysisContext Method, List<Instruction> Body, Instruction Call) Fixture(TypeAnalysisContext type, int width)
    {
        var owner = Owner();
        var target = owner.InjectMethodContext("Read", type, MethodAttributes.Public | MethodAttributes.Static, new ByRefTypeAnalysisContext(type));
        var method = owner.InjectMethodContext("Flow", type, MethodAttributes.Public | MethodAttributes.Static);
        var call = new Instruction(3, OpCode.Call, target, R("X0"), R("X0"));
        List<Instruction> body = [Move(0, R("stack_-20"), new Immediate(0), width),
            new(1, OpCode.Move, R("X0"), new AddressOf(R("stack_-20"))),
            Move(2, R("stack_-20"), new Immediate(42), width), call, new(4, OpCode.Return, R("X0"))];
        method.ControlFlowGraph = new ISILControlFlowGraph(body);
        return (method, body, call);
    }

    [TestCase("System.Byte", 1)] [TestCase("System.Int16", 2)]
    [TestCase("System.Int32", 4)] [TestCase("System.Int64", 8)]
    [TestCase("System.Single", 4)] [TestCase("System.Double", 8)]
    public void WholeTypedCellsKeepOneStorageIdentityAcrossAddressCreationAndLaterStores(string typeName, int width)
    {
        var type = _app.AllTypes.First(t => t.FullName == typeName);
        var (method, body, call) = Fixture(type, width);
        FramePointerDereference.Run(method);
        Assert.That(FrameAddressableStorage.Find(method), Is.EquivalentTo(new[] { R("stack_-20").Number }));
        var uses = method.GetExtraData<Dictionary<(Instruction, int), long>>(FramePointerDereference.CallFrameAddressesKey)!;
        Assert.That(uses.Keys.Where(k => ReferenceEquals(k.Item1, call)).Select(k => k.Item2), Is.EqualTo(new[] { 2 }), "the call result is a definition, not another pointer argument");
        method.DominatorInfo = new(method.ControlFlowGraph!); SsaForm.Build(method);
        Assert.That(body[0].Operands[0], Is.EqualTo(body[2].Operands[0]));
        Assert.That(((AddressOf)body[1].Operands[1]).Target, Is.EqualTo(body[2].Operands[0]));
        Assert.That(((Register)body[0].Operands[0]).Version, Is.EqualTo(-1));
        Assert.That(((Register)call.Operands[1]).Version, Is.GreaterThan(0), "ordinary register values still enter SSA");
    }

    [TestCase("partial")] [TestCase("unknown_width")] [TestCase("ordered")] [TestCase("conflicting_width")]
    [TestCase("inside_overlap")] [TestCase("earlier_overlap")] [TestCase("unknown_call")]
    [TestCase("by_value")] [TestCase("different_type")]
    [TestCase("return_pointer")] [TestCase("store_pointer")]
    [TestCase("other_opaque_address")] [TestCase("earlier_unknown_width")] [TestCase("untyped_address")]
    public void IncompleteExtentsAndOpaqueAliasesKeepTheExistingRepresentation(string kind)
    {
        var (method, body, call) = Fixture(_app.SystemTypes.SystemInt32Type, 4);
        var extra = new List<Instruction>();
        switch (kind)
        {
            case "partial": body[2].MemoryAccessSize = 2; body[2].NativeMemoryAccess = new(2, 64, false, false, false); break;
            case "unknown_width": body[2].MemoryAccessSize = 0; body[2].NativeMemoryAccess = null; break;
            case "ordered": body[2].NativeMemoryAccess = new(4, 64, false, false, true); break;
            case "conflicting_width": body[2].NativeMemoryAccess = new(8, 64, false, false, false); break;
            case "inside_overlap": extra.Add(Move(10, R("stack_-1E"), new Immediate(0), 2)); break;
            case "earlier_overlap": extra.Add(Move(10, R("stack_-24"), new Immediate(0), 8)); break;
            case "earlier_unknown_width": extra.Add(Move(10, R("stack_-24"), new Immediate(0), 0)); break;
            case "untyped_address": extra.Add(new(10, OpCode.Move, R("X1"), new AddressOf(R("stack_-40")))); break;
            case "unknown_call": call.SetOperand(0, new Immediate(0x1000)); break;
            case "by_value": call.SetOperand(0, Owner().InjectMethodContext("Value", _app.SystemTypes.SystemInt32Type, MethodAttributes.Static, _app.SystemTypes.SystemInt32Type)); break;
            case "different_type":
                body[1].SetOperand(0, R("X19")); call.SetOperand(2, R("X19"));
                extra.Add(new(10, OpCode.Move, R("X1"), new AddressOf(R("stack_-20"))));
                extra.Add(new(11, OpCode.CallVoid, Owner().InjectMethodContext("Float", _app.SystemTypes.SystemVoidType, MethodAttributes.Static,
                    new ByRefTypeAnalysisContext(_app.SystemTypes.SystemSingleType)), R("X1"))); break;
            case "return_pointer": extra.Add(new(10, OpCode.Return, R("X0"))); break;
            case "store_pointer": extra.Add(Move(10, R("stack_-40"), R("X0"), 8)); break;
            case "other_opaque_address":
                extra.Add(new(10, OpCode.Move, R("X1"), new AddressOf(R("stack_-40"))));
                extra.Add(new(11, OpCode.CallVoid, new Immediate(0x1000), R("X1"))); break;
        }
        body.InsertRange(2, extra);
        method.ControlFlowGraph = new ISILControlFlowGraph(body);
        FramePointerDereference.Run(method);
        Assert.That(FrameAddressableStorage.Find(method), Is.Empty);
    }

    [TestCase("stack_-24", false)] [TestCase("stack_-28", true)]
    public void AddressOnlyTypedRegionsNeedProvenDisjointExtents(string otherSlot, bool disjoint)
    {
        var (method, body, call) = Fixture(_app.SystemTypes.SystemInt32Type, 4);
        body[1].SetOperand(0, R("X19")); call.SetOperand(2, R("X19"));
        var other = Owner().InjectMethodContext("ReadLong", _app.SystemTypes.SystemVoidType, MethodAttributes.Static,
            new ByRefTypeAnalysisContext(_app.SystemTypes.SystemInt64Type));
        body.Insert(2, new(10, OpCode.CallVoid, other, new AddressOf(R(otherSlot))));
        method.ControlFlowGraph = new ISILControlFlowGraph(body); FramePointerDereference.Run(method);
        Assert.That(FrameAddressableStorage.Find(method).Contains(R("stack_-20").Number), Is.EqualTo(disjoint));
    }

    [TestCase(false)] [TestCase(true)]
    public void BranchesAndLoopsWriteMemoryCellsWithoutInventingValuePhis(bool loop)
    {
        var (method, body, call) = Fixture(_app.SystemTypes.SystemInt32Type, 4);
        body[1].SetOperand(0, R("X19")); call.SetOperand(2, R("X19"));
        var store = body[2];
        body.Insert(2, new(10, OpCode.ConditionalJump, body[3], R("condition")));
        if (loop) body.Insert(body.Count - 1, new(11, OpCode.ConditionalJump, store, R("again")));
        method.ControlFlowGraph = new ISILControlFlowGraph(body); FramePointerDereference.Run(method);
        method.DominatorInfo = new(method.ControlFlowGraph); SsaForm.Build(method);
        Assert.That(method.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.Phi && i.Operands[0] is Register r && r.Number == R("stack_-20").Number), Is.False);
        Assert.That(body[0].Operands[0], Is.EqualTo(store.Operands[0]));
    }

    [Test]
    public void ReanalysisDoesNotReuseRemovedAddressContracts()
    {
        var (method, body, _) = Fixture(_app.SystemTypes.SystemInt32Type, 4);
        FramePointerDereference.Run(method); Assert.That(FrameAddressableStorage.Find(method), Is.Not.Empty);
        method.ControlFlowGraph = new ISILControlFlowGraph([body[0], body[2], body[4]]);
        FramePointerDereference.Run(method); Assert.That(FrameAddressableStorage.Find(method), Is.Empty);
    }

    [TestCase(false)] [TestCase(true)]
    public void AJoinCannotEraseThePossibleOriginsOfAnOpaquePointerUse(bool otherIsFrame)
    {
        var owner = Owner(); var i32 = _app.SystemTypes.SystemInt32Type;
        var read = owner.InjectMethodContext("Read", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, new ByRefTypeAnalysisContext(i32));
        var wide = owner.InjectMethodContext("Wide", _app.SystemTypes.SystemVoidType, MethodAttributes.Static,
            new ByRefTypeAnalysisContext(_app.SystemTypes.SystemInt64Type));
        var method = owner.InjectMethodContext("Flow", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var alternate = new Instruction(10, OpCode.Move, R("X19"), otherIsFrame ? new AddressOf(R("stack_-40")) : new Immediate(0));
        var joined = new Instruction(11, OpCode.CallVoid, wide, R("X19"));
        List<Instruction> body = [Move(0, R("stack_-20"), new Immediate(1), 4), Move(1, R("stack_-40"), new Immediate(2), 4),
            new(2, OpCode.CallVoid, read, new AddressOf(R("stack_-20"))), new(3, OpCode.CallVoid, read, new AddressOf(R("stack_-40"))),
            new(4, OpCode.Move, R("X19"), new AddressOf(R("stack_-20"))), new(5, OpCode.ConditionalJump, alternate, R("choose")),
            new(6, OpCode.Jump, joined), alternate, joined, new(12, OpCode.Return)];
        method.ControlFlowGraph = new ISILControlFlowGraph(body); FramePointerDereference.Run(method);
        Assert.That(FrameAddressableStorage.Find(method), Is.Empty, "known earlier Int32 uses do not bound a wider use after the pointer merge");
    }

    [TestCase("System.Int64", 8)] [TestCase("System.Single", 4)] [TestCase("System.Double", 8)]
    public void ExecutedWholeCellMutationPreservesScalarBitsAndSnapshots(string typeName, int width)
    {
        var type = _app.AllTypes.First(t => t.FullName == typeName); var owner = Owner();
        var target = owner.InjectMethodContext("Mutate", type, MethodAttributes.Public | MethodAttributes.Static,
            new ByRefTypeAnalysisContext(type), new ByRefTypeAnalysisContext(type), type, type);
        var method = owner.InjectMethodContext("Flow", type, MethodAttributes.Public | MethodAttributes.Static, type, type, type);
        var initial = R("initial"); var written = R("written"); var changed = R("changed"); var slot = R("stack_-20");
        List<Instruction> body = [Move(0, slot, initial, width), new(1, OpCode.Move, R("X19"), new AddressOf(slot)),
            Move(2, R("snapshot"), slot, width), Move(3, slot, written, width),
            new(4, OpCode.Call, target, R("result"), R("X19"), new AddressOf(slot), changed, R("snapshot")),
            Move(5, R("after"), slot, width), new(6, OpCode.Return, R("after"))];
        method.ControlFlowGraph = new ISILControlFlowGraph(body); method.ParameterOperands = [initial, written, changed];
        FramePointerDereference.Run(method); Assert.That(FrameAddressableStorage.Find(method), Does.Contain(slot.Number));
        method.DominatorInfo = new(method.ControlFlowGraph); SsaForm.Build(method); LocalVariables.CreateAll(method);
        LocalVariables.ResolveTypesAndFields(method); SsaSimplifier.Run(method); DeadCodeEliminator.Run(method);
        SsaForm.Remove(method); CopyCoalescer.Run(method); Simplifier.Simplify(method); LocalVariables.RemoveUnused(method);
        var harness = new AggregateExecutionHarness(_app); var callee = harness.Method(target);
        var fields = new[] { "Seen", "Old", "Alias" }.Select(name => new FieldDefinition(name,
            AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Static,
            new FieldSignature(harness.Signature(type)))).ToArray();
        foreach (var field in fields) harness.Owner.Fields.Add(field);
        var signature = harness.Signature(type).ToTypeDefOrRef();
        callee.CilMethodBody = new(); var il = callee.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldobj, signature); il.Add(CilOpCodes.Stsfld, fields[0]);
        il.Add(CilOpCodes.Ldarg_3); il.Add(CilOpCodes.Stsfld, fields[1]);
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Stobj, signature);
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldobj, signature); il.Add(CilOpCodes.Dup); il.Add(CilOpCodes.Stsfld, fields[2]); il.Add(CilOpCodes.Ret);
        var emitted = harness.Emit(method); var run = emitted.GetMethod("Flow")!;
        var random = new Random(296); var edge = new long[] { 0, long.MinValue, long.MaxValue, -1, 1, 0x7ff0000000000000, 0x7ff8000000000021, 0x7f800000, 0x7fc00021, int.MinValue };
        object Value(int trial)
        {
            var bits = trial < edge.Length ? edge[trial] : BitConverter.ToInt64(Enumerable.Range(0, 8).Select(_ => (byte)random.Next(256)).ToArray());
            if (typeName == "System.Single") return BitConverter.Int32BitsToSingle(unchecked((int)bits));
            if (typeName == "System.Double") return BitConverter.Int64BitsToDouble(bits);
            return bits;
        }
        for (var trial = 0; trial < 3000; trial++)
        {
            var old = Value(trial); var next = Value(trial + 1); var replacement = Value(trial + 2);
            Assert.That(AggregateExecutionHarness.Bits(run.Invoke(null, [old, next, replacement])!), Is.EqualTo(AggregateExecutionHarness.Bits(replacement)));
            foreach (var (name, expected) in new[] { ("Seen", next), ("Old", old), ("Alias", replacement) })
                Assert.That(AggregateExecutionHarness.Bits(emitted.GetField(name)!.GetValue(null)!), Is.EqualTo(AggregateExecutionHarness.Bits(expected)), name);
        }
    }

    [Test]
    public void ExecutedIlPreservesOldSnapshotsAndAliasedByRefMutationAfterAddressSetup()
    {
        var i32 = _app.SystemTypes.SystemInt32Type; var owner = Owner();
        var target = owner.InjectMethodContext("Mutate", i32, MethodAttributes.Public | MethodAttributes.Static,
            new ByRefTypeAnalysisContext(i32), new ByRefTypeAnalysisContext(i32), i32);
        var method = owner.InjectMethodContext("Flow", i32, MethodAttributes.Public | MethodAttributes.Static, i32, i32, i32);
        var a = R("inputA"); var b = R("inputB"); var replacement = R("inputC"); var slot = R("stack_-20");
        List<Instruction> body = [Move(0, slot, a, 4), new(1, OpCode.Move, R("X19"), new AddressOf(slot)),
            Move(2, R("snapshot"), slot, 4), Move(3, slot, b, 4),
            new(4, OpCode.Call, target, R("result"), R("X19"), new AddressOf(slot), replacement),
            Move(5, R("after"), slot, 4), new(6, OpCode.Add, R("sum"), R("result"), R("after")),
            new(7, OpCode.Add, R("sum2"), R("sum"), R("snapshot")), new(8, OpCode.Return, R("sum2"))];
        method.ControlFlowGraph = new ISILControlFlowGraph(body); method.ParameterOperands = [a, b, replacement];
        FramePointerDereference.Run(method); Assert.That(FrameAddressableStorage.Find(method), Does.Contain(slot.Number));
        method.DominatorInfo = new(method.ControlFlowGraph); SsaForm.Build(method); LocalVariables.CreateAll(method);
        LocalVariables.ResolveTypesAndFields(method); SsaSimplifier.Run(method); DeadCodeEliminator.Run(method);
        SsaForm.Remove(method); CopyCoalescer.Run(method); Simplifier.Simplify(method); LocalVariables.RemoveUnused(method);
        var harness = new AggregateExecutionHarness(_app); var callee = harness.Method(target); var module = harness.Owner.DeclaringModule!;
        var seen = new FieldDefinition("Seen", AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Static,
            new FieldSignature(module.CorLibTypeFactory.Int32)); harness.Owner.Fields.Add(seen);
        callee.CilMethodBody = new(); var il = callee.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Stsfld, seen);
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_2); il.Add(CilOpCodes.Stind_I4);
        il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Ldind_I4); il.Add(CilOpCodes.Ret);
        var emitted = harness.Emit(method); var run = emitted.GetMethod("Flow")!; var observed = emitted.GetField("Seen")!;
        var random = new Random(294);
        for (var trial = 0; trial < 6000; trial++)
        {
            int Next() => unchecked((int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1));
            int old = Next(), written = Next(), changed = Next();
            Assert.That(run.Invoke(null, [old, written, changed]), Is.EqualTo(unchecked(old + changed + changed)), "snapshot must stay old, both aliases must see the mutation");
            Assert.That(observed.GetValue(null), Is.EqualTo(written), "callee must read the store after address setup");
        }
    }
}
