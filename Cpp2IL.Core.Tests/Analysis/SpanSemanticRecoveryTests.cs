using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;
public class SpanSemanticRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase("valid", true)]
    [TestCase("signed_guard", false)]
    [TestCase("wrong_bound", false)]
    [TestCase("different_start", false)]
    [TestCase("side_effect", false)]
    [TestCase("interleaved_write", false)]
    [TestCase("extra_use", false)]
    [TestCase("nested_use", false)]
    [TestCase("other_owner", false)]
    [TestCase("stale_pointer", false)]
    [TestCase("stale_length", false)]
    [TestCase("unknown_throw", false)]
    [TestCase("extra_entry", false)]
    public void SliceRequiresCompleteDataFlowAndBoundsProof(string variant, bool expected)
    {
        var (method, guard, failed, compute, stores, pointerStore, lengthStore, add, subtract, field, lengthField, pointerRead, lengthRead) = Fixture();
        switch (variant)
        {
            case "signed_guard": guard.Instructions[2].OpCode = OpCode.CheckGreater; break;
            case "wrong_bound": guard.Instructions[2].SetOperand(2, new Immediate(15)); break;
            case "different_start": subtract.SetOperand(2, new Immediate(16)); break;
            case "side_effect": compute.Instructions.Insert(0, new(-1, OpCode.CallVoid, method)); break;
            case "interleaved_write": stores.Instructions.Insert(1, new(-1, OpCode.Move, new MemoryOperand(new Register(null, "X7")), new Immediate(0))); break;
            case "extra_use": stores.Instructions.Add(new(-1, OpCode.Return, add.Destination!)); break;
            case "nested_use": stores.Instructions.Add(new(-1, OpCode.Move, new LocalVariable("observed", new Register(null, "observed")), new MemoryOperand(add.Destination))); break;
            case "other_owner":
                var other = new LocalVariable("other", new Register(null, "other"), field.Local.Type);
                stores.Instructions.Insert(0, new(-1, OpCode.Move, lengthField.Local, new AddressOf(new FieldReference(field.Field, other, field.Offset))));
                break;
            case "stale_pointer": compute.Instructions.Remove(pointerRead); guard.Instructions.Insert(0, pointerRead); break;
            case "stale_length":
                var stale = new LocalVariable("stale", new Register(null, "stale"), _app.SystemTypes.SystemInt32Type);
                method.ControlFlowGraph!.EntryBlock.Instructions.Add(new(-1, OpCode.Move, stale, lengthField));
                subtract.SetOperand(1, stale); break;
            case "unknown_throw": failed.Instructions[0].SetOperand(0, method); break;
            case "extra_entry": method.ControlFlowGraph!.EntryBlock.Successors.Add(compute); compute.Predecessors.Add(method.ControlFlowGraph.EntryBlock); break;
        }
        var before = string.Join("\n", method.ControlFlowGraph!.Instructions);
        Assert.That(SpanSemanticRecovery.RecoverSlices(method), Is.EqualTo(expected));
        if (!expected) { Assert.That(string.Join("\n", method.ControlFlowGraph.Instructions), Is.EqualTo(before)); return; }
        Assert.That(add.OpCode, Is.EqualTo(OpCode.Call));
        Assert.That(((MethodAnalysisContext)add.Operands[0]).Name, Is.EqualTo("Slice"));
        Assert.That(pointerStore.Operands[0], Is.SameAs(field));
        Assert.That(lengthStore.OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(failed.Instructions[0].OpCode, Is.EqualTo(OpCode.CallVoid), "preserve exception path");
        Assert.That(SpanSemanticRecovery.RecoverSlices(method), Is.False);
    }

    [Test] public void LengthReadsBecomeGetterCallsButWritesRemainWrites()
    {
        var (method, _, _, _, _, _, lengthStore, _, _, _, _, _, _) = Fixture();
        Assert.That(SpanSemanticRecovery.RecoverLengths(method), Is.True);
        Assert.That(method.ControlFlowGraph!.Instructions.Any(i => i.IsCall && i.Operands[0] is MethodAnalysisContext { Name: "get_Length" }), Is.True);
        Assert.That(lengthStore.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(lengthStore.Operands[0], Is.TypeOf<FieldReference>());
        Assert.That(SpanSemanticRecovery.RecoverLengths(method), Is.False);
    }

    private (MethodAnalysisContext Method, Block Guard, Block Failed, Block Compute, Block Stores, Instruction PointerStore, Instruction LengthStore,
        Instruction Add, Instruction Subtract, FieldReference Span, FieldReference Length, Instruction PointerRead, Instruction LengthRead) Fixture()
    {
        InjectedTypeAnalysisContext Type(string ns, string name, bool value = false) => new(_app.Assemblies.First(), ns, name,
            value ? _app.SystemTypes.SystemValueTypeType : _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
        var definition = Type("System", "Span`1", true);
        definition.GenericParameters.Add(new GenericParameterTypeAnalysisContext("T", 0, LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, definition));
        var spanType = new GenericInstanceTypeAnalysisContext(definition, [_app.SystemTypes.SystemByteType]);
        definition.InjectMethodContext("Slice", spanType, MethodAttributes.Public, _app.SystemTypes.SystemInt32Type);
        definition.InjectMethodContext("get_Length", _app.SystemTypes.SystemInt32Type, MethodAttributes.Public);
        var wrapper = Type("System", "ByReference`1", true);
        var pointer = definition.InjectFieldContext("_pointer", wrapper, FieldAttributes.Public);
        var value = wrapper.InjectFieldContext("_value", _app.SystemTypes.SystemIntPtrType, FieldAttributes.Public);
        var length = definition.InjectFieldContext("_length", _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        var owner = Type("Tests", "Writer");
        var field = owner.InjectFieldContext("buffer", spanType, FieldAttributes.Public);
        var method = owner.InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var span = new FieldReference(field, Local("writer", owner), 16);
        var spanAddress = Local("span", new ByRefTypeAnalysisContext(spanType));
        var pointerAddress = Local("pointer", new ByRefTypeAnalysisContext(wrapper));
        var lengthField = new FieldReference(length, spanAddress, 8);
        var pointerField = new FieldReference(value, pointerAddress, 0);
        var oldLength = Local("oldLength", _app.SystemTypes.SystemInt32Type);
        var oldPointer = Local("oldPointer", _app.SystemTypes.SystemIntPtrType);
        var newPointer = Local("newPointer", _app.SystemTypes.SystemIntPtrType);
        var newLength = Local("newLength", _app.SystemTypes.SystemInt32Type);
        var condition = Local("condition", _app.SystemTypes.SystemBooleanType);
        var lengthRead = new Instruction(1, OpCode.Move, oldLength, lengthField);
        var pointerRead = new Instruction(6, OpCode.Move, oldPointer, pointerField);
        var add = new Instruction(8, OpCode.Add, newPointer, oldPointer, new Immediate(17));
        var subtract = new Instruction(7, OpCode.Subtract, newLength, oldLength, new Immediate(17));
        var pointerStore = new Instruction(10, OpCode.Move, pointerField, newPointer);
        var lengthStore = new Instruction(11, OpCode.Move, lengthField, newLength);
        var stores = new Block { ID = 5, Instructions = [pointerStore, lengthStore, new(12, OpCode.Return)] };
        var compute = new Block { ID = 4, Instructions = [new(5, OpCode.Move, pointerAddress, new AddressOf(new FieldReference(pointer, spanAddress, 0))), pointerRead, subtract, add, new(9, OpCode.Jump, stores)] };
        var thrower = Type("System", "ThrowHelper").InjectMethodContext("ThrowArgumentOutOfRangeException", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var failed = new Block { ID = 3, Instructions = [new(4, OpCode.CallVoid, thrower), new(-1, OpCode.Jump, compute)] };
        var guard = new Block { ID = 2, Instructions = [new(0, OpCode.Move, spanAddress, new AddressOf(span)), lengthRead,
            new(2, OpCode.CheckGreaterUnsigned, condition, oldLength, new Immediate(16)), new(3, OpCode.ConditionalJump, compute, condition)] };
        var cfg = new ISILControlFlowGraph([]); cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        void Link(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }
        Link(cfg.EntryBlock, guard); Link(guard, compute); Link(guard, failed); Link(failed, compute); Link(compute, stores); Link(stores, cfg.ExitBlock);
        cfg.Blocks.AddRange([guard, failed, compute, stores]); method.ControlFlowGraph = cfg;
        return (method, guard, failed, compute, stores, pointerStore, lengthStore, add, subtract, span, lengthField, pointerRead, lengthRead);
    }
}
