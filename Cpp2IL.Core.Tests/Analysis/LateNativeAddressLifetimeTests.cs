using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

[NonParallelizable]
public class LateNativeAddressLifetimeTests
{
    private ApplicationAnalysisContext _app = null!;

    [SetUp]
    public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private static LocalVariable L(string name, TypeAnalysisContext? type = null)
        => new(name, new Register(null, name), type);

    private InjectedTypeAnalysisContext Owner(bool value = false)
        => new(_app.Assemblies.First(), "Independent", "AddressLifetime" + Guid.NewGuid().ToString("N"),
            value ? _app.SystemTypes.SystemValueTypeType : _app.SystemTypes.SystemObjectType, TypeAttributes.Public);

    private InjectedMethodAnalysisContext Method()
    {
        var method = Owner().InjectMethodContext("Run", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static);
        method.ParameterLocals = [];
        method.AnalysisWarnings = [];
        return method;
    }

    private IOperand ManagedRoot(string kind, MethodAnalysisContext method, out LocalVariable storage)
    {
        var integer = _app.SystemTypes.SystemInt32Type;
        switch (kind)
        {
            case "field":
            case "static-field":
            {
                var owner = Owner();
                var field = new InjectedFieldAnalysisContext("cell", integer,
                    FieldAttributes.Public | (kind == "static-field" ? FieldAttributes.Static : 0),
                    owner, kind == "static-field" ? 0 : 2 * _app.Binary.PointerSizeBytes);
                owner.Fields.Add(field);
                storage = L("owner", owner);
                method.ParameterLocals.Add(storage);
                return new AddressOf(new FieldReference(field, storage, field.Offset));
            }
            case "array":
                storage = L("array", new SzArrayTypeAnalysisContext(integer));
                method.ParameterLocals.Add(storage);
                return new AddressOf(new ArrayAccess(storage, new Immediate(1)));
            case "byref":
            case "address-of-byref":
                storage = L("referent", new ByRefTypeAnalysisContext(integer));
                method.ParameterLocals.Add(storage);
                return kind == "byref" ? storage : new AddressOf(storage);
            case "value-this":
            case "address-of-value-this":
                // A value-type receiver can be an interior address into a boxed
                // value, a field or an array element. It is not a local struct copy.
                storage = L("this", Owner(true));
                storage.IsThis = true;
                method.ParameterLocals.Add(storage);
                return kind == "value-this" ? storage : new AddressOf(storage);
            default:
                throw new ArgumentOutOfRangeException(nameof(kind), kind, null);
        }
    }

    private Instruction Move(IOperand destination, IOperand source)
        => new(-1, OpCode.Move, destination, source)
        {
            IntegerMoveWidth = _app.Binary.PointerSizeBytes * 8,
            Address = 0x1000,
        };

    private Instruction Offset(LocalVariable destination, IOperand source, bool subtract = false)
        => new(-1, subtract ? OpCode.Subtract : OpCode.Add, destination, source, new Immediate(4))
        {
            IntegerArithmeticWidth = _app.Binary.PointerSizeBytes * 8,
            Address = 0x1004,
        };

    private Instruction Safepoint()
    {
        var target = Owner().InjectMethodContext("ManagedCallMayCollect", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static);
        return new(-1, OpCode.CallVoid, target) { CallArgumentLayout = CallArgumentLayout.Signature, Address = 0x1008 };
    }

    private Instruction Read(LocalVariable destination, LocalVariable address)
        => new(-1, OpCode.Move, destination, new MemoryOperand(address))
        {
            MemoryAccessSize = 4,
            NativeMemoryAccess = new(4, 32, false, false, false),
            Address = 0x100C,
        };

    private static void Locals(MethodAnalysisContext method)
    {
        var instructions = method.ControlFlowGraph!.Instructions.ToArray();
        for (var i = 0; i < instructions.Length; i++) instructions[i].Index = i;
        method.Locals = instructions.SelectMany(i => i.Operands.SelectMany(OperandLocals.Read))
            .Concat(method.ParameterLocals).Distinct().ToList();
    }

    private static void Body(MethodAnalysisContext method, params Instruction[] instructions)
    {
        method.ControlFlowGraph = new(instructions.ToList());
        Locals(method);
    }

    private static void Edge(Block from, Block to)
    {
        from.Successors.Add(to);
        to.Predecessors.Add(from);
    }

    private static void Graph(MethodAnalysisContext method, params Block[] blocks)
    {
        var cfg = method.ControlFlowGraph = new([]);
        cfg.EntryBlock.Successors.Clear();
        cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, .. blocks, cfg.ExitBlock];
        for (var i = 0; i < cfg.Blocks.Count; i++)
        {
            cfg.Blocks[i].ID = i;
            cfg.Blocks[i].CalculateBlockType();
        }
        Edge(cfg.EntryBlock, blocks[0]);
        Edge(blocks[^1], cfg.ExitBlock);
    }

    [TestCase("field")]
    [TestCase("static-field")]
    [TestCase("array")]
    [TestCase("byref")]
    [TestCase("address-of-byref")]
    [TestCase("value-this")]
    [TestCase("address-of-value-this")]
    public void ManagedInteriorAddressChainRemainsManagedAcrossACollectingCall(string kind)
    {
        var method = Method();
        var root = ManagedRoot(kind, method, out var storage);
        var originalType = storage.Type;
        var address = L("address");
        var copy = L("copy");
        var advanced = L("advanced");
        var loaded = L("loaded", _app.SystemTypes.SystemInt32Type);
        var call = Safepoint();
        Body(method, Move(address, root), Move(copy, address), Offset(advanced, copy), call,
            Read(loaded, advanced), new(-1, OpCode.Return));

        Assert.That(call.IsCall, Is.True, "the interior address stays live over a managed safepoint");
        Assert.That(LateNativeAddressTyping.Run(method), Is.False);
        Assert.Multiple(() =>
        {
            Assert.That(address.Type, Is.Null);
            Assert.That(copy.Type, Is.Null);
            Assert.That(advanced.Type, Is.Null);
            Assert.That(storage.Type, Is.SameAs(originalType));
            Assert.That(loaded.Type, Is.SameAs(_app.SystemTypes.SystemInt32Type));
        });
        Assert.That(LateNativeAddressTyping.Run(method), Is.False);
    }

    [TestCase("field")]
    [TestCase("static-field")]
    [TestCase("array")]
    [TestCase("byref")]
    [TestCase("address-of-byref")]
    [TestCase("value-this")]
    [TestCase("address-of-value-this")]
    public void EarlyArithmeticCannotEraseTheManagedRootBeforeLifetimeAnalysis(string kind)
    {
        var method = Method();
        var root = ManagedRoot(kind, method, out var storage);
        var originalType = storage.Type;
        foreach (var subtract in new[] { false, true })
        {
            var result = L(subtract ? "back" : "forward");
            var arithmetic = Offset(result, root, subtract);
            Assert.That(PointerArithmeticInferrer.Infer(arithmetic, method), Is.False,
                "a byte offset does not pin or convert a managed interior address");
            Assert.That(result.Type, Is.Null);
            Assert.That(storage.Type, Is.SameAs(originalType));
        }
    }

    [TestCase("field", false)]
    [TestCase("field", true)]
    [TestCase("array", false)]
    [TestCase("array", true)]
    [TestCase("byref", false)]
    [TestCase("byref", true)]
    [TestCase("address-of-value-this", false)]
    [TestCase("address-of-value-this", true)]
    public void NativeIncomingEdgeDoesNotHideAManagedPhiIncomingEdge(string kind, bool reverse)
    {
        var method = Method();
        var heapRoot = ManagedRoot(kind, method, out var storage);
        var originalType = storage.Type;
        var nativeRoot = L("nativeRoot", _app.SystemTypes.SystemIntPtrType);
        method.ParameterLocals.Add(nativeRoot);
        var nativeCopy = L("nativeCopy");
        var heapCopy = L("heapCopy");
        var joined = L("joined");
        var advanced = L("advanced");
        var start = new Block();
        var native = new Block();
        var heap = new Block();
        var join = new Block();
        start.Instructions = [new(-1, OpCode.ConditionalJump, heap, new Immediate(1))];
        native.Instructions = [Move(nativeCopy, nativeRoot), new(-1, OpCode.Jump, join)];
        heap.Instructions = [Move(heapCopy, heapRoot), new(-1, OpCode.Jump, join)];
        join.Instructions = [new(-1, OpCode.Phi, joined, reverse ? heapCopy : nativeCopy, reverse ? nativeCopy : heapCopy),
            Offset(advanced, joined), Safepoint(), Read(L("loaded", _app.SystemTypes.SystemInt32Type), advanced),
            new(-1, OpCode.Return)];
        Graph(method, start, native, heap, join);
        Edge(start, native);
        Edge(start, heap);
        if (reverse) { Edge(heap, join); Edge(native, join); }
        else { Edge(native, join); Edge(heap, join); }
        Locals(method);

        Assert.That(LateNativeAddressTyping.Run(method), Is.True, "the independent native edge remains valid");
        Assert.Multiple(() =>
        {
            Assert.That(nativeCopy.Type, Is.SameAs(_app.SystemTypes.SystemIntPtrType));
            Assert.That(heapCopy.Type, Is.Null);
            Assert.That(joined.Type, Is.Null, "every phi incoming edge needs a non-moving root");
            Assert.That(advanced.Type, Is.Null);
            Assert.That(storage.Type, Is.SameAs(originalType));
        });
        Assert.That(LateNativeAddressTyping.Run(method), Is.False);
    }

    [TestCase("field")]
    [TestCase("array")]
    [TestCase("byref")]
    [TestCase("address-of-value-this")]
    public void ALoopCannotTurnAManagedInteriorAddressIntoANativeRoot(string kind)
    {
        var method = Method();
        var root = ManagedRoot(kind, method, out var storage);
        var originalType = storage.Type;
        var first = L("first");
        var pointer = L("pointer");
        var next = L("next");
        var pre = new Block();
        var header = new Block();
        var body = new Block();
        var exit = new Block();
        pre.Instructions = [Move(first, root), new(-1, OpCode.Jump, header)];
        header.Instructions = [new(-1, OpCode.Phi, pointer, first, next),
            new(-1, OpCode.ConditionalJump, exit, new Immediate(0))];
        body.Instructions = [Safepoint(), Offset(next, pointer), new(-1, OpCode.Jump, header)];
        exit.Instructions = [Read(L("loaded", _app.SystemTypes.SystemInt32Type), pointer), new(-1, OpCode.Return)];
        Graph(method, pre, header, body, exit);
        Edge(pre, header);
        Edge(body, header);
        Edge(header, body);
        Edge(header, exit);
        Locals(method);

        Assert.That(LateNativeAddressTyping.Run(method), Is.False);
        Assert.Multiple(() =>
        {
            Assert.That(first.Type, Is.Null);
            Assert.That(pointer.Type, Is.Null);
            Assert.That(next.Type, Is.Null);
            Assert.That(storage.Type, Is.SameAs(originalType));
        });
    }

    [TestCase(false)]
    [TestCase(true)]
    public void PrimitiveLocalStorageIsAStableRootAcrossCalls(bool addressInArithmetic)
    {
        var method = Method();
        var storage = L("primitiveCell", _app.SystemTypes.SystemInt64Type);
        var address = L("address");
        var advanced = L("advanced");
        var copied = L("copied");
        var take = addressInArithmetic ? Offset(address, new AddressOf(storage)) : Move(address, new AddressOf(storage));
        if (addressInArithmetic) take.SetOperand(2, new Immediate(0));
        Body(method, new(-1, OpCode.Move, storage, new Immediate(42)), take, Move(copied, address),
            Safepoint(), Offset(advanced, copied), Read(L("loaded", _app.SystemTypes.SystemInt32Type), advanced),
            new(-1, OpCode.Return));

        if (addressInArithmetic)
        {
            Assert.That(PointerArithmeticInferrer.Infer(take, method), Is.True);
            Assert.That(address.Type, Is.SameAs(_app.SystemTypes.SystemIntPtrType));
        }
        Assert.That(LateNativeAddressTyping.Run(method), Is.True);
        foreach (var pointer in new[] { address, copied, advanced })
            Assert.That(pointer.Type, Is.SameAs(_app.SystemTypes.SystemIntPtrType));
        Assert.That(storage.Type, Is.SameAs(_app.SystemTypes.SystemInt64Type), "taking its address does not retype the stored value");
        Assert.That(LateNativeAddressTyping.Run(method), Is.False);
    }

    [Test]
    public void NativePointerValueReadFromAFieldIsNotTheAddressOfThatField()
    {
        var method = Method();
        var owner = Owner();
        var field = new InjectedFieldAnalysisContext("nativeAllocation", _app.SystemTypes.SystemIntPtrType,
            FieldAttributes.Public, owner, 2 * _app.Binary.PointerSizeBytes);
        owner.Fields.Add(field);
        var receiver = L("receiver", owner);
        method.ParameterLocals.Add(receiver);
        var value = new FieldReference(field, receiver, field.Offset);
        var copiedValue = L("copiedValue");
        var advancedValue = L("advancedValue");
        var fieldAddress = L("fieldAddress");
        var advancedAddress = L("advancedAddress");
        Body(method, Move(copiedValue, value), Move(fieldAddress, new AddressOf(value)),
            Safepoint(), Offset(advancedValue, copiedValue), Offset(advancedAddress, fieldAddress),
            Read(L("fromAllocation", _app.SystemTypes.SystemInt32Type), advancedValue),
            Read(L("fromManagedCell", _app.SystemTypes.SystemInt32Type), advancedAddress), new(-1, OpCode.Return));

        Assert.That(LateNativeAddressTyping.Run(method), Is.True);
        Assert.Multiple(() =>
        {
            Assert.That(copiedValue.Type, Is.SameAs(_app.SystemTypes.SystemIntPtrType));
            Assert.That(advancedValue.Type, Is.SameAs(_app.SystemTypes.SystemIntPtrType));
            Assert.That(fieldAddress.Type, Is.Null, "IntPtr-valued fields still occupy managed storage");
            Assert.That(advancedAddress.Type, Is.Null);
            Assert.That(receiver.Type, Is.SameAs(owner));
        });
    }
}
