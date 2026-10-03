using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.InstructionSets;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameIntegerPairCaptureTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static Register R(string name) => new(null, name);

    [TestCase(0xA9010BE1U, 8, true)] // STP X1,X2,[SP,#16]
    [TestCase(0x29020BE1U, 4, false)] // STP W1,W2,[SP,#16]
    public void DecodedStackPairRetainsItsTransferWidthThroughStackAnalysis(uint encoding, int width, bool expected)
    {
        var types = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Other", "NativePair", types.SystemObjectType, TypeAttributes.Public);
        var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Other", "NativeValue", types.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        definition.InjectFieldContext("First", types.SystemUInt64Type, FieldAttributes.Public);
        definition.InjectFieldContext("Second", types.SystemInt32Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(definition, []);
        var caller = owner.InjectMethodContext("Run", types.SystemVoidType, MethodAttributes.Static);
        var callee = owner.InjectMethodContext("Use", types.SystemVoidType, MethodAttributes.Static, new ByRefTypeAnalysisContext(type));
        var native = Disassembler.Disassemble(BitConverter.GetBytes(encoding), 0x8000).ToList();
        var instructions = new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, instructions, [], caller);
        Assert.That(instructions.Select(i => i.MemoryAccessSize), Is.EqualTo(new[] { width, width }));
        var first = instructions[0];
        instructions.AddRange([new(2, OpCode.Move, R("X0"), new AddressOf(new StackOffset(16))), new(3, OpCode.CallVoid, callee, R("X0")), new(4, OpCode.Return)]);
        caller.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        StackAnalyzer.Analyze(caller);
        FramePointerDereference.Run(caller);
        Assert.That(FrameIntegerPairCapture.Run(caller, new Arm64CallingConventionResolver()), Is.EqualTo(expected));
        Assert.That(first.OpCode, Is.EqualTo(expected ? OpCode.PackIntegerPair : OpCode.Move));
    }

    [TestCase("instance", true)]
    [TestCase("byref", true)]
    [TestCase("overwrite_lane", true)]
    [TestCase("pre_resolved", true)]
    [TestCase("unknown_target", false)]
    [TestCase("different_address", false)]
    [TestCase("missing_address", false)]
    [TestCase("narrow_store", false)]
    [TestCase("wrong_offset", false)]
    [TestCase("float_register", false)]
    [TestCase("float_layout", false)]
    [TestCase("intervening_call", false)]
    [TestCase("memory_write", false)]
    [TestCase("slot_read", false)]
    [TestCase("overlapping_store", false)]
    [TestCase("overlapping_read", false)]
    [TestCase("unknown_read_width", false)]
    [TestCase("escaped_address", false)]
    [TestCase("clobbered_address", false)]
    [TestCase("conflicting_types", false)]
    public void NativePairAndCompleteCallSignatureMustAgreeWithoutInterveningMemoryEffects(string shape, bool expected)
    {
        var types = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Other", "Owner", types.SystemObjectType, TypeAttributes.Public);
        GenericInstanceTypeAnalysisContext Payload(string name)
        {
            var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Other", name, types.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            definition.InjectFieldContext("A", types.SystemUInt64Type, FieldAttributes.Public);
            definition.InjectFieldContext("B", shape == "float_layout" ? types.SystemDoubleType : types.SystemInt32Type, FieldAttributes.Public);
            return new GenericInstanceTypeAnalysisContext(definition, []);
        }
        var type = Payload("Value");
        var caller = owner.InjectMethodContext("Run", types.SystemVoidType, MethodAttributes.Static);
        var callee = shape is "byref" or "conflicting_types"
            ? owner.InjectMethodContext("Consume", types.SystemVoidType, MethodAttributes.Static,
                shape == "byref" ? [new ByRefTypeAnalysisContext(type)] : [new ByRefTypeAnalysisContext(type), new ByRefTypeAnalysisContext(Payload("OtherValue"))])
            : new InjectedMethodAnalysisContext(type, "Consume", types.SystemVoidType, MethodAttributes.Public, []);
        var left = R("X1"); var right = R(shape == "float_register" ? "V2" : "X2");
        var low = new Instruction(2, OpCode.Move, R("stack_-50"), left) { Address = shape == "missing_address" ? 0UL : 0x4000, MemoryAccessSize = shape == "narrow_store" ? 4 : 8 };
        var high = new Instruction(3, OpCode.Move, R(shape == "wrong_offset" ? "stack_-40" : "stack_-48"), right) { Address = shape == "different_address" ? 0x4004UL : low.Address, MemoryAccessSize = 8 };
        var input = new Instruction(1, OpCode.Move, right, new Immediate(777));
        var instructions = new List<Instruction> { new(0, OpCode.Move, left, new Immediate(123)), input, low, high };
        if (shape == "overwrite_lane") instructions.Add(new(4, OpCode.Move, right, new Immediate(999)));
        if (shape == "intervening_call") instructions.Add(new(4, OpCode.CallVoid, new Immediate(0x123456)));
        if (shape == "memory_write") instructions.Add(new(4, OpCode.Move, new MemoryOperand(R("X9")), new Immediate(0)));
        if (shape == "slot_read") instructions.Add(new(4, OpCode.Move, R("X9"), R("stack_-50")));
        if (shape == "overlapping_store") instructions.Add(new(4, OpCode.Move, R("stack_-58"), R("X9")) { MemoryAccessSize = 16 });
        if (shape == "overlapping_read") instructions.Add(new(4, OpCode.Move, R("X9"), R("stack_-54")) { MemoryAccessSize = 8 });
        if (shape == "unknown_read_width") instructions.Add(new(4, OpCode.Move, R("X9"), R("stack_-100")));
        instructions.Add(new(5, OpCode.Move, R("X4"), new AddressOf(R("stack_-50"))));
        instructions.Add(new(6, OpCode.Move, R("X0"), R("X4")));
        if (shape == "escaped_address") instructions.Add(new(7, OpCode.Move, R("stack_-100"), R("X0")));
        if (shape == "clobbered_address") instructions.Add(new(7, OpCode.Move, R("X0"), new Immediate(0)));
        var call = new Instruction(8, OpCode.CallVoid, shape == "conflicting_types" ? [callee, R("X0"), R("X4")] : [callee, R("X0")]);
        if (shape is "pre_resolved" or "unknown_target")
        {
            call.SetOperand(0, new Immediate(0x8888));
            if (shape == "pre_resolved") call.PreResolvedMethod = callee;
        }
        instructions.Add(call);
        instructions.Add(new(9, OpCode.Return));
        caller.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        Assert.That(FrameIntegerPairCapture.Run(caller, new Arm64CallingConventionResolver()), Is.EqualTo(expected));
        Assert.That(low.OpCode, Is.EqualTo(expected ? OpCode.PackIntegerPair : OpCode.Move));
        Assert.That(high.OpCode, Is.EqualTo(OpCode.Move), "retain the independently addressable upper raw slot");
        if (!expected) return;
        Assert.That(low.Operands[1], Is.SameAs(type));
        Assert.That(FrameIntegerPairCapture.Run(caller, new Arm64CallingConventionResolver()), Is.False);
        SsaForm.Build(caller.ControlFlowGraph, new DominatorInfo(caller.ControlFlowGraph));
        Assert.That(low.Operands[3], Is.EqualTo(input.Destination), "capture the upper lane at STP, even when it is overwritten before the call");
    }
}
