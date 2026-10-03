using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class TypeHierarchySharedPredicateTests
{
    private ApplicationAnalysisContext _app = null!;
    private RuntimeLayoutContract? _previousLayout;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    [SetUp] public void SaveLayout() => _previousLayout = RuntimeLayoutContract.Get(_app);
    [TearDown] public void RestoreLayout() => _app.PutExtraData(RuntimeLayoutContract.ContextKey, _previousLayout!);
    private static LocalVariable L(string name, TypeAnalysisContext type) => new(name, new Register(null, name), type);

    [TestCase(false, false, 0x12C)] [TestCase(false, true, 0x130)]
    [TestCase(true, false, 0x130)] [TestCase(true, true, 0x12C)]
    public void SharedFlagAndBranchResultsExecuteWithTheirOriginalSense(bool equalBranch, bool swappedFlag, int depthOffset)
    {
        RuntimeLayoutContract.Attach(_app, new Dictionary<string, int>
            { ["Il2CppClass.typeHierarchy"] = 0xC8, ["Il2CppClass.typeHierarchyDepth"] = depthOffset });
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "HierarchyOwner" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var target = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "HierarchyTarget" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Choose", t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, t.SystemObjectType);
        var subject = L(method.Parameters[0].ParameterName, t.SystemObjectType); subject.ParameterIndex = 0;
        var klass = L("klass", new RuntimeClassTypeAnalysisContext(t.SystemObjectType, owner.DeclaringAssembly));
        var targetClass = L("targetClass", new RuntimeClassTypeAnalysisContext(target, owner.DeclaringAssembly));
        var depth = L("depth", t.SystemByteType); var targetDepth = L("targetDepth", t.SystemByteType);
        var isNull = L("isNull", t.SystemBooleanType); var shortDepth = L("shortDepth", t.SystemBooleanType);
        var table = L("table", t.SystemUInt64Type); var shifted = L("shifted", t.SystemUInt64Type);
        var address = L("address", t.SystemUInt64Type); var entry = L("entry", t.SystemUInt64Type);
        var eq = L("sharedEqual", t.SystemBooleanType); var ne = L("sharedUnequal", t.SystemBooleanType);
        var branchValue = L("branchValue", t.SystemBooleanType); var copiedCondition = L("copiedCondition", t.SystemBooleanType);
        var marker = L("marker", t.SystemInt32Type); var eqBits = L("eqBits", t.SystemInt32Type);
        var neBits = L("neBits", t.SystemInt32Type); var sum = L("sum", t.SystemInt32Type); var result = L("result", t.SystemInt32Type);
        var nullBlock = new Block(); var guard = new Block(); var check = new Block(); var yes = new Block(); var no = new Block(); var join = new Block();
        var stop = new Block { Instructions = [new(-1, OpCode.Return, new Immediate(0))] };
        var tooShort = new Block { Instructions = [new(-1, OpCode.Return, new Immediate(220))] };
        nullBlock.Instructions = [new(-1, OpCode.CheckEqual, isNull, subject, new Immediate(0)), new(-1, OpCode.ConditionalJump, stop, isNull)];
        guard.Instructions = [new(-1, OpCode.Move, klass, new MemoryOperand(subject)), new(-1, OpCode.Move, targetClass, target),
            new(-1, OpCode.Move, depth, new MemoryOperand(klass, addend: depthOffset)), new(-1, OpCode.Move, targetDepth, new MemoryOperand(targetClass, addend: depthOffset)),
            new(-1, OpCode.CheckLessUnsigned, shortDepth, depth, targetDepth), new(-1, OpCode.ConditionalJump, tooShort, shortDepth)];
        var eqCheck = new Instruction(-1, OpCode.CheckEqual, eq, swappedFlag ? targetClass : entry, swappedFlag ? entry : targetClass) { Address = 0x1040 };
        var neCheck = new Instruction(-1, OpCode.CheckNotEqual, ne, entry, targetClass) { Address = 0x1040 };
        check.Instructions = [new(-1, OpCode.Move, table, new MemoryOperand(klass, addend: 0xC8)),
            new(-1, OpCode.ShiftLeft, shifted, targetDepth, new Immediate(3)), new(-1, OpCode.Add, address, table, shifted),
            new(-1, OpCode.Move, entry, new MemoryOperand(address, addend: -8)), eqCheck, neCheck,
            new(-1, equalBranch ? OpCode.CheckEqual : OpCode.CheckNotEqual, branchValue, entry, targetClass) { Address = 0x1040 },
            new(-1, OpCode.Move, copiedCondition, branchValue), new(-1, OpCode.ConditionalJump, equalBranch ? yes : no, copiedCondition)];
        yes.Instructions = [new(-1, OpCode.Jump, join)]; no.Instructions = [new(-1, OpCode.Jump, join)];
        join.Instructions = [new(-1, OpCode.Phi, marker, new Immediate(100), new Immediate(200)),
            new(-1, OpCode.Multiply, eqBits, eq, new Immediate(10)), new(-1, OpCode.Multiply, neBits, ne, new Immediate(20)),
            new(-1, OpCode.Add, sum, eqBits, neBits), new(-1, OpCode.Add, result, sum, marker), new(-1, OpCode.Return, result)];
        var cfg = method.ControlFlowGraph = new ISILControlFlowGraph([]);
        cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, nullBlock, guard, check, yes, no, join, stop, tooShort, cfg.ExitBlock];
        void Link(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        Link(cfg.EntryBlock, nullBlock); Link(nullBlock, stop); Link(nullBlock, guard); Link(guard, tooShort); Link(guard, check);
        Link(check, yes); Link(check, no); Link(yes, join); Link(no, join); Link(join, cfg.ExitBlock); Link(stop, cfg.ExitBlock); Link(tooShort, cfg.ExitBlock);
        for (var i = 0; i < cfg.Blocks.Count; i++) { cfg.Blocks[i].ID = i; cfg.Blocks[i].CalculateBlockType(); }
        method.ParameterLocals = [subject]; method.AnalysisWarnings = [];
        TypeHierarchyCheckRecovery.Run(method);
        var test = cfg.Instructions.Single(i => i.OpCode == OpCode.IsInst);
        Assert.That(eqCheck.OpCode, Is.EqualTo(OpCode.CheckNotEqual));
        Assert.That(neCheck.OpCode, Is.EqualTo(OpCode.CheckEqual));
        Assert.That(eqCheck.Address, Is.EqualTo(0x1040UL));
        Assert.That(check.Instructions.IndexOf(test), Is.LessThan(check.Instructions.IndexOf(eqCheck)));
        Assert.That(cfg.Instructions.SelectMany(i => i.Operands).OfType<MemoryOperand>(), Is.Empty);
        TypeHierarchyCheckRecovery.Run(method);
        Assert.That(cfg.Instructions.Count(i => i.OpCode == OpCode.IsInst), Is.EqualTo(1));
        method.Locals = cfg.Instructions.Select(i => i.Destination).OfType<LocalVariable>().Distinct().ToList();
        SsaForm.Remove(method); LocalVariables.RemoveUnused(method);
        var emitted = new AggregateExecutionHarness(_app).Emit(method);
        var targetType = emitted.Assembly.GetType(((LocalVariable)test.Destination!).Type!.FullName)!;
        var run = emitted.GetMethod("Choose")!;
        Assert.That(run.Invoke(null, [Activator.CreateInstance(targetType)]), Is.EqualTo(110));
        Assert.That(run.Invoke(null, [new object()]), Is.EqualTo(220));
        Assert.That(run.Invoke(null, [null]), Is.EqualTo(0));
    }
}
