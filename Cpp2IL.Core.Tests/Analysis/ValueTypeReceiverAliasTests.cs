using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ValueTypeReceiverAliasTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Load() => app = TestGameLoader.LoadSimple2019Game();

    [TestCase(6, false, true)] [TestCase(4, false, false)] [TestCase(3, true, false)]
    [TestCase(6, false, true, true)]
    public void IndirectParameterCopiesAliasTheByValueParameterStorage(int count, bool floating, bool expected, bool forward = false)
    {
        var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "Parameter" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < count; i++) owner.InjectFieldContext("F" + i, floating ? t.SystemDoubleType : t.SystemInt32Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var method = owner.InjectMethodContext("Modify", type, MethodAttributes.Public | MethodAttributes.Static, type);
        var parameter = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "X0"), type) { ParameterIndex = 0 };
        var alias = new LocalVariable("alias", new Register(null, "X19"));
        var copy = new Instruction(0, OpCode.Move, alias, parameter) { IntegerMoveWidth = 64, Address = 0x2000 };
        var store = new Instruction(1, OpCode.Move, new MemoryOperand(alias, addend: 4), new Immediate(71))
            { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) };
        method.ControlFlowGraph = new([copy, store, new(2, OpCode.Return, parameter)]);
        method.Locals = [parameter, alias]; method.ParameterLocals = [parameter]; method.AnalysisWarnings = [];
        var callee = owner.InjectMethodContext("Identity", type, MethodAttributes.Public | MethodAttributes.Static, type);
        if (forward)
        {
            var returned = new LocalVariable("returned", new Register(null, "RETURNED"), type);
            method.Locals.Add(returned);
            method.ControlFlowGraph = new([copy, store,
                new(2, OpCode.Call, callee, returned, new MemoryOperand(alias)) { CallArgumentLayout = CallArgumentLayout.Signature, Address = 0x2010 },
                new(3, OpCode.Return, returned)]);
        }
        var previous = app.InstructionSet;
        try
        {
            app.InstructionSet = new NewArmV8InstructionSet();
            Assert.That(ValueTypeReceiverAliasRecovery.Run(method), Is.EqualTo(expected));
        }
        finally { app.InstructionSet = previous; }
        if (!expected) { Assert.That(alias.Type, Is.Null); return; }
        LocalVariables.ResolveTypesAndFields(method);
        Assert.That(store.Operands[0], Is.TypeOf<FieldReference>());
        var harness = new AggregateExecutionHarness(app);
        if (forward)
        {
            Assert.That(method.ControlFlowGraph.Instructions.Single(i => i.Address == 0x2010).Operands[2], Is.TypeOf<MemoryOperand>());
            var identity = harness.Method(callee);
            identity.CilMethodBody = new AsmResolver.DotNet.Code.Cil.CilMethodBody();
            identity.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ldarg_0);
            identity.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ret);
        }
        var run = harness.Emit(method).GetMethod("Modify")!;
        var runtimeType = run.GetParameters()[0].ParameterType;
        var input = Activator.CreateInstance(runtimeType)!;
        foreach (var field in runtimeType.GetFields()) field.SetValue(input, 123);
        var actual = run.Invoke(null, [input])!;
        Assert.That(AggregateExecutionHarness.Flatten(actual), Is.EqualTo(new object[] { 123, 71, 123, 123, 123, 123 }));
        Assert.That(AggregateExecutionHarness.Flatten(input), Is.EqualTo(Enumerable.Repeat<object>(123, 6)));
    }

    [TestCase("valid", true)] [TestCase("truncated", false)] [TestCase("load", false)]
    [TestCase("unknown_width", false)] [TestCase("multiple_writes", false)]
    [TestCase("bypass", false)] [TestCase("address_taken", false)] [TestCase("receiver_redefined", false)]
    [TestCase("value_snapshot", false)]
    [TestCase("pretyped", true)] [TestCase("conflicting_type", false)]
    public void ReceiverAliasRequiresCompleteCopyAndDominance(string shape, bool expected)
    {
        var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "Receiver" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("First", t.SystemInt32Type, FieldAttributes.Public);
        owner.InjectFieldContext("Second", t.SystemInt32Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var method = new InjectedMethodAnalysisContext(type, "WriteRead", t.SystemInt32Type, MethodAttributes.Public, [t.SystemInt32Type]);
        var self = new LocalVariable("this", new Register(null, "X0"), type) { IsThis = true };
        var value = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "W1"), t.SystemInt32Type) { ParameterIndex = 0 };
        var alias = new LocalVariable("alias", new Register(null, "X19"));
        if (shape == "pretyped") alias.Type = type;
        if (shape == "conflicting_type") alias.Type = t.SystemInt32Type;
        var initialAliasType = alias.Type;
        var result = new LocalVariable("result", new Register(null, "W0"), t.SystemInt32Type);
        var copy = new Instruction(0, OpCode.Move, alias, self) { Address = 0x1000, IntegerMoveWidth = 64 };
        if (shape == "truncated") copy.IntegerMoveWidth = 32;
        if (shape == "unknown_width") copy.IntegerMoveWidth = 0;
        if (shape == "load") copy.MemoryAccessSize = 8;
        if (shape == "value_snapshot") copy.AggregateStoreSize = 8;
        var store = new Instruction(1, OpCode.Move, new MemoryOperand(alias, addend: 4), value)
            { Address = 0x1004, MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) };
        var load = new Instruction(2, OpCode.Move, result, new MemoryOperand(self, addend: 4))
            { Address = 0x1008, MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) };
        var start = new Block { Instructions = [copy] };
        var use = new Block { Instructions = [store, load, new(3, OpCode.Return, result)] };
        var cfg = new ISILControlFlowGraph([]);
        cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, start, use, cfg.ExitBlock];
        for (var i = 0; i < cfg.Blocks.Count; i++) cfg.Blocks[i].ID = i;
        void Link(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        Link(cfg.EntryBlock, start); Link(start, use); Link(use, cfg.ExitBlock);
        start.Instructions.Add(new(-1, OpCode.Jump, use));
        if (shape == "bypass") Link(cfg.EntryBlock, use);
        if (shape == "multiple_writes") start.Instructions.Insert(1, new(-1, OpCode.Move, alias, new Immediate(0)));
        if (shape == "receiver_redefined") start.Instructions.Insert(1, new(-1, OpCode.Move, self, alias));
        if (shape == "address_taken") use.Instructions.Insert(0, new(-1, OpCode.Move, result, new AddressOf(alias)));
        method.ControlFlowGraph = cfg; method.ParameterLocals = [self, value]; method.Locals = [self, value, alias, result]; method.AnalysisWarnings = [];
        Assert.That(ValueTypeReceiverAliasRecovery.Run(method), Is.EqualTo(expected));
        Assert.That(copy.Address, Is.EqualTo(0x1000));
        if (!expected) { Assert.That(alias.Type, Is.SameAs(initialAliasType)); Assert.That(copy.Operands[1], Is.SameAs(self)); return; }
        Assert.That(alias.Type, Is.TypeOf<ByRefTypeAnalysisContext>());
        Assert.That(ValueTypeReceiverAliasRecovery.Run(method), Is.False);
        LocalVariables.ResolveTypesAndFields(method);
        Assert.That(store.Operands[0], Is.TypeOf<FieldReference>());
        Assert.That(load.Operands[1], Is.TypeOf<FieldReference>());
        var runtimeType = new AggregateExecutionHarness(app).Emit(method);
        var run = runtimeType.GetMethod("WriteRead")!;
        var instance = Activator.CreateInstance(runtimeType)!;
        runtimeType.GetField("First")!.SetValue(instance, 98765);
        foreach (var number in new[] { int.MinValue, -1, 0, 123456, int.MaxValue })
        {
            Assert.That(run.Invoke(instance, [number]), Is.EqualTo(number));
            Assert.That(runtimeType.GetField("Second")!.GetValue(instance), Is.EqualTo(number));
            Assert.That(runtimeType.GetField("First")!.GetValue(instance), Is.EqualTo(98765));
        }
    }
}
