using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class CollectionAddSafetyTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext type) => new(name, new Register(null, name), type);

    [TestCase("valid_guard", true)] [TestCase("valid_predecessor", true)]
    [TestCase("different_items", false)] [TestCase("branch_local", false)]
    [TestCase("unproved_version", false)] [TestCase("wrong_increment", false)]
    [TestCase("version_before_exception_edge", false)] [TestCase("version_observer", false)]
    [TestCase("unknown_version_input", false)] [TestCase("missing_version", false)]
    [TestCase("native_exception_region", false)]
    public void OnlyDeleteAddBranchesWhenTheirValueAndVersionEffectArePreserved(string scenario, bool recover)
    {
        var integer = _app.SystemTypes.SystemInt32Type;
        var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "System.Collections.Generic", "List`1", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        definition.GenericParameters.Add(new GenericParameterTypeAnalysisContext("T", 0, LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, definition));
        var type = new GenericInstanceTypeAnalysisContext(definition, [integer]);
        var arrayType = new SzArrayTypeAnalysisContext(integer);
        var sizeField = definition.InjectFieldContext("_size", integer, FieldAttributes.Public);
        var versionField = definition.InjectFieldContext("_version", integer, FieldAttributes.Public);
        var itemsField = definition.InjectFieldContext("_items", arrayType, FieldAttributes.Public);
        definition.InjectMethodContext("Add", _app.SystemTypes.SystemVoidType, MethodAttributes.Public, integer);
        var resize = definition.InjectMethodContext("AddWithResize", _app.SystemTypes.SystemVoidType, MethodAttributes.Public, integer);
        var method = definition.InjectMethodContext("Exercise", _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, type, integer);
        var list = L("list", type);var item = L("item", integer);var other = L("other", integer);
        var items = L("items", arrayType);var bump = L("bump", integer);var next = L("next", integer);var check = L("check", _app.SystemTypes.SystemBooleanType);
        var size = new FieldReference(sizeField, list, 16);var version = new FieldReference(versionField, list, 20);
        var addVersion = new Instruction(1, OpCode.Add, bump, version, new Immediate(scenario == "wrong_increment" ? 2 : 1));
        var storeVersion = new Instruction(2, OpCode.Move, version, scenario == "unproved_version" ? new Immediate(1) : bump);
        var guard = new Block { Instructions = [addVersion, storeVersion, new(3, OpCode.Move, items, new FieldReference(itemsField, list, 8)),
            new(4, OpCode.CheckLessUnsigned, check, size, new ArrayLength(items))] };
        var arrayStore = new Instruction(7, OpCode.Move, new ArrayAccess(items, size), item);
        var fast = new Block { Instructions = [new(5, OpCode.Add, next, size, new Immediate(1)), new(6, OpCode.Move, size, next), arrayStore] };
        var slow = new Block { Instructions = [new(9, OpCode.CallVoid, resize, list, scenario == "different_items" ? other : item)] };
        var merge = new Block { Instructions = [new(11, OpCode.Return)] };
        guard.Instructions.Add(new(10, OpCode.ConditionalJump, fast, check));
        fast.Instructions.Add(new(8, OpCode.Jump, merge));slow.Instructions.Add(new(10, OpCode.Jump, merge));
        var cfg = new ISILControlFlowGraph([]);cfg.EntryBlock.Successors.Clear();cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, guard, fast, slow, merge, cfg.ExitBlock];
        void Link(Block a, Block b) { a.Successors.Add(b);b.Predecessors.Add(a); }
        Link(guard, fast);Link(guard, slow);Link(fast, merge);Link(slow, merge);Link(merge, cfg.ExitBlock);
        if (scenario is "valid_predecessor" or "version_before_exception_edge")
        {
            guard.Instructions.Remove(addVersion);guard.Instructions.Remove(storeVersion);
            var before = new Block { Instructions = [addVersion, storeVersion, new(12, OpCode.Jump, guard)] };
            cfg.Blocks.Insert(1, before);Link(cfg.EntryBlock, before);Link(before, guard);
            if (scenario == "version_before_exception_edge")
            {
                before.Instructions[^1] = new(12, OpCode.ConditionalJump, guard, check);
                var failure = new Block { Instructions = [new(13, OpCode.Throw, item)] };
                cfg.Blocks.Add(failure);Link(before, failure);Link(failure, cfg.ExitBlock);
            }
        }
        else Link(cfg.EntryBlock, guard);
        if (scenario == "branch_local") slow.Instructions.Insert(0, new(8, OpCode.Move, item, other));
        if (scenario == "version_observer") guard.Instructions.Insert(1, new(1, OpCode.CallVoid, resize, list, item));
        if (scenario == "unknown_version_input") guard.Instructions.Remove(addVersion);
        if (scenario == "missing_version") { guard.Instructions.Remove(addVersion);guard.Instructions.Remove(storeVersion); }
        for (var i = 0; i < cfg.Blocks.Count; i++) { cfg.Blocks[i].ID = i;cfg.Blocks[i].CalculateBlockType(); }
        method.ControlFlowGraph = cfg;method.Locals = [list, item, other, items, bump, next, check];method.ParameterLocals = [list, item];method.AnalysisWarnings = [];
        if (scenario == "native_exception_region") method.NativeUnwindInfo = new Cpp2IL.Core.Utils.ElfUnwindIndex.Frame(
            0,0x1000,0x1100,0x2000,[new(0x1020,0x1024,0x1080,0)],null);
        CollectionIdiomRecovery.Run(method);
        Assert.That(cfg.Instructions.Any(i => i.IsCall && i.Operands[0] is MethodAnalysisContext { Name: "Add" }), Is.EqualTo(recover));
        if (recover)
        {
            Assert.That(cfg.Blocks, Does.Not.Contain(fast));Assert.That(cfg.Blocks, Does.Not.Contain(slow));
            Assert.That(storeVersion.OpCode, Is.EqualTo(OpCode.Nop));
        }
        else
        {
            Assert.That(cfg.Blocks, Does.Contain(fast));Assert.That(cfg.Blocks, Does.Contain(slow));
            Assert.That(arrayStore.OpCode, Is.EqualTo(OpCode.Move));
            if (scenario != "missing_version") Assert.That(storeVersion.OpCode, Is.EqualTo(OpCode.Move));
        }
    }
}
