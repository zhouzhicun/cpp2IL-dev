using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FramePointerAddressEvidenceTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static Register R(string name) => new(null, name);
    private static Register Slot(long offset) => R(offset < 0 ? $"stack_-{-offset:X}" : $"stack_{offset:X}");
    private static Instruction Take(string destination, long offset) => new(-1, OpCode.Move, R(destination), new AddressOf(Slot(offset)));
    private static Instruction Move(IOperand destination, IOperand source, int width = 8, int registerWidth = 64) =>
        new(-1, OpCode.Move, destination, source)
        { MemoryAccessSize = width, NativeMemoryAccess = new(width, registerWidth, false, false, false) };
    private static Instruction Add(string destination, string source, long offset = 8) =>
        new(-1, OpCode.Add, R(destination), R(source), new Immediate(offset)) { IntegerArithmeticWidth = 64 };
    private static Instruction RawCall() => new(-1, OpCode.IndirectCall, R("target"), R("X0"))
        { CallArgumentLayout = CallArgumentLayout.NativeRegisters, NativeStackPointerOffset = 1234 };

    private MethodAnalysisContext Method(List<Instruction> instructions, bool trackSp = false)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "PointerEvidence" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Flow", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        for (var i = 0; i < instructions.Count; i++) instructions[i].Index = i;
        method.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        method.PutExtraData<object>(Arm64SymbolicStackFlow.ActiveKey, trackSp);
        return method;
    }

    private static void AssertAddress(Instruction instruction, long offset)
    {
        Assert.That(instruction.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(instruction.Operands[1], Is.TypeOf<AddressOf>());
        Assert.That(((AddressOf)instruction.Operands[1]).Target, Is.EqualTo(Slot(offset)));
    }

    [TestCase(8, 32, false)] [TestCase(8, 64, true)] [TestCase(8, 0, true)]
    [TestCase(4, 32, true)] [TestCase(4, 64, false)] [TestCase(4, 0, true)]
    public void AddressArithmeticMustPreserveTheTargetPointerWidth(int pointerSize, int width, bool accepted)
    {
        var add = Add("X20", "X19", 32); add.IntegerArithmeticWidth = width;
        var subtract = new Instruction(-1, OpCode.Subtract, R("X21"), R("X19"), new Immediate(16)) { IntegerArithmeticWidth = width };
        var load = Move(R("X0"), new MemoryOperand(R("X20")), pointerSize, pointerSize * 8);
        var method = Method([Take("X19", -256), add, subtract, load, new(-1, OpCode.Return)]);
        FramePointerDereference.Run(method, pointerSize);
        if (accepted)
        {
            AssertAddress(add, -224); AssertAddress(subtract, -272);
            Assert.That(load.Operands[1], Is.EqualTo(Slot(-224)));
        }
        else
        {
            Assert.That(add.OpCode, Is.EqualTo(OpCode.Add));
            Assert.That(subtract.OpCode, Is.EqualTo(OpCode.Subtract));
            Assert.That(load.Operands[1], Is.TypeOf<MemoryOperand>());
        }
    }

    [TestCase(8, 32, false)] [TestCase(8, 64, true)]
    [TestCase(4, 32, true)] [TestCase(4, 64, false)]
    public void RegisterCopiesAndDirectTakesNeedACompletePointer(int pointerSize, int width, bool accepted)
    {
        var direct = Take("X20", -128); direct.IntegerMoveWidth = width;
        var copy = new Instruction(-1, OpCode.Move, R("X21"), R("X19")) { IntegerMoveWidth = width };
        var directRead = Move(R("X0"), new MemoryOperand(R("X20")), pointerSize, pointerSize * 8);
        var copyRead = Move(R("X1"), new MemoryOperand(R("X21")), pointerSize, pointerSize * 8);
        var method = Method([Take("X19", -256), direct, copy, directRead, copyRead, new(-1, OpCode.Return)]);
        FramePointerDereference.Run(method, pointerSize);
        Assert.That(directRead.Operands[1] is Register, Is.EqualTo(accepted));
        Assert.That(copyRead.Operands[1] is Register, Is.EqualTo(accepted));
        var harmless = method.GetExtraData<HashSet<Instruction>>(FramePointerDereference.NonClobberingTakesKey)!;
        Assert.That(harmless.Contains(direct), Is.EqualTo(accepted));
    }

    [TestCase(8, 4, 32, false)] [TestCase(8, 4, 64, false)] [TestCase(8, 8, 64, true)]
    [TestCase(4, 4, 32, true)] [TestCase(4, 8, 64, false)]
    public void APartialLoadCannotRestoreAFramePointer(int pointerSize, int bytes, int registerWidth, bool accepted)
    {
        var restored = Move(R("X20"), Slot(-64), bytes, registerWidth);
        var read = Move(R("X0"), new MemoryOperand(R("X20")), pointerSize, pointerSize * 8);
        var method = Method([Move(Slot(-64), new AddressOf(Slot(-256)), pointerSize, pointerSize * 8),
            restored, read, new(-1, OpCode.Return)]);
        FramePointerDereference.Run(method, pointerSize);
        Assert.That(read.Operands[1] is Register, Is.EqualTo(accepted));
        if (accepted) Assert.That(read.Operands[1], Is.EqualTo(Slot(-256)));
    }

    [TestCase("signed")] [TestCase("floating")] [TestCase("ordered")]
    [TestCase("lane")] [TestCase("simd")] [TestCase("float_move")]
    public void OtherTransferDomainsCannotBecomeIntegerPointerCopies(string kind)
    {
        var restored = Move(R("X20"), Slot(-64));
        switch (kind)
        {
            case "signed": restored.NativeMemoryAccess = new(8, 64, true, false, false); break;
            case "floating": restored.NativeMemoryAccess = new(8, 64, false, true, false); break;
            case "ordered": restored.NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "lane": restored.NativeMemoryLane = new(16, 0, 8, false); break;
            case "simd": restored.SimdMoveWidth = 128; break;
            case "float_move": restored.FloatingMoveWidth = 64; break;
        }
        var use = Add("X21", "X20");
        var method = Method([Move(Slot(-64), new AddressOf(Slot(-256))), restored, use, new(-1, OpCode.Return)]);
        FramePointerDereference.Run(method, 8);
        Assert.That(use.OpCode, Is.EqualTo(OpCode.Add));
    }

    [TestCase(-68, 8, false)] [TestCase(-60, 4, false)] [TestCase(-57, 1, false)]
    [TestCase(-56, 4, true)] [TestCase(-80, 8, true)]
    public void OverlappingStoresInvalidateTheWholeSavedPointer(long writeOffset, int width, bool preserved)
    {
        var restored = Move(R("X20"), new MemoryOperand(R("X19")));
        var use = Add("X21", "X20");
        var method = Method([Take("X19", -64), Move(new MemoryOperand(R("X19")), new AddressOf(Slot(-256))),
            Move(new MemoryOperand(R("X19"), addend: writeOffset + 64), new Immediate(7), width, width <= 4 ? 32 : 64),
            restored, new(-1, OpCode.Jump, use), use, new(-1, OpCode.Return)]);
        FramePointerDereference.Run(method, 8);
        if (preserved) AssertAddress(use, -248);
        else Assert.That(use.OpCode, Is.EqualTo(OpCode.Add));
    }

    [TestCase("unknown_store")] [TestCase("indexed_store")] [TestCase("unknown_width")]
    [TestCase("write_memory")] [TestCase("write_local")] [TestCase("ordered_read")] [TestCase("call")]
    public void UnboundedEffectsKillMemoryFactsButKeepSavedRegisterAddresses(string kind)
    {
        var effect = kind switch
        {
            "unknown_store" => Move(new MemoryOperand(R("unknown")), new Immediate(1)),
            "indexed_store" => Move(new MemoryOperand(R("X19"), R("index"), scale: 8), new Immediate(1)),
            "unknown_width" => new Instruction(-1, OpCode.Move, Slot(-96), new Immediate(1)),
            "write_memory" => new Instruction(-1, OpCode.WriteMemory, _app.SystemTypes.SystemInt64Type, R("unknown"), new Immediate(1)),
            "write_local" => new Instruction(-1, OpCode.WriteLocal, Slot(-64), new Immediate(1)),
            "ordered_read" => Move(R("value"), new MemoryOperand(R("unknown"))),
            _ => RawCall(),
        };
        if (kind == "ordered_read") effect.NativeMemoryAccess = new(8, 64, false, false, true);
        var fromMemory = Add("X21", "X20"); var fromSavedRegister = Add("X22", "X19");
        var method = Method([Take("X19", -256), Move(Slot(-64), R("X19")), effect,
            Move(R("X20"), Slot(-64)), fromMemory, fromSavedRegister, new(-1, OpCode.Return)]);
        FramePointerDereference.Run(method, 8);
        Assert.That(fromMemory.OpCode, Is.EqualTo(OpCode.Add));
        AssertAddress(fromSavedRegister, -248);
    }

    [TestCase(false)] [TestCase(true)]
    public void AStoreOnOneMergePathOrBackEdgeCannotLeaveAStalePointer(bool loop)
    {
        var load = Move(R("X20"), Slot(-64)); var use = Add("X21", "X20");
        var overwrite = Move(Slot(-60), new Immediate(9), 4, 32);
        List<Instruction> instructions = [Move(Slot(-64), new AddressOf(Slot(-256)))];
        if (loop)
        {
            instructions.AddRange([load, use, overwrite, new(-1, OpCode.ConditionalJump, load, R("again")), new(-1, OpCode.Return)]);
        }
        else
        {
            instructions.AddRange([new(-1, OpCode.ConditionalJump, overwrite, R("choose")),
                new(-1, OpCode.Jump, load), overwrite, load, use, new(-1, OpCode.Return)]);
        }
        FramePointerDereference.Run(Method(instructions), 8);
        Assert.That(use.OpCode, Is.EqualTo(OpCode.Add));
    }

    [TestCase(false)] [TestCase(true)]
    public void OnlyAgreedSavedPointerContentsSurviveAMerge(bool different)
    {
        var alternate = Move(Slot(-64), new AddressOf(Slot(different ? -512 : -256)));
        var load = Move(R("X20"), Slot(-64)); var use = Add("X21", "X20");
        var method = Method([new(-1, OpCode.ConditionalJump, alternate, R("choose")),
            Move(Slot(-64), new AddressOf(Slot(-256))), new(-1, OpCode.Jump, load), alternate, load, use, new(-1, OpCode.Return)]);
        FramePointerDereference.Run(method, 8);
        if (different) Assert.That(use.OpCode, Is.EqualTo(OpCode.Add));
        else AssertAddress(use, -248);
    }

    [Test]
    public void NativeCallSpComesFromCurrentMustAliasStateBeforeCallClobbers()
    {
        var first = RawCall(); var unknown = RawCall(); var restored = RawCall();
        var method = Method([Take(Arm64SymbolicStackFlow.RegisterName, 0), Add(Arm64SymbolicStackFlow.RegisterName, Arm64SymbolicStackFlow.RegisterName, -64),
            new(-1, OpCode.Move, R("X19"), R(Arm64SymbolicStackFlow.RegisterName)), first,
            new(-1, OpCode.Move, R(Arm64SymbolicStackFlow.RegisterName), R("X0")), unknown,
            new(-1, OpCode.Move, R(Arm64SymbolicStackFlow.RegisterName), R("X19")), restored, new(-1, OpCode.Return)], trackSp: true);
        FramePointerDereference.Run(method, 8);
        Assert.That(first.NativeStackPointerOffset, Is.EqualTo(-64));
        Assert.That(unknown.NativeStackPointerOffset, Is.Null);
        Assert.That(restored.NativeStackPointerOffset, Is.EqualTo(-64));
    }

    [TestCase(false)] [TestCase(true)]
    public void ACallOrPartialWriteCannotRestoreSpFromOldStackContents(bool callWrites)
    {
        var effect = callWrites ? RawCall() : Move(Slot(-60), new Immediate(0), 4, 32);
        var after = RawCall();
        var method = Method([Take(Arm64SymbolicStackFlow.RegisterName, -256), Move(Slot(-64), R(Arm64SymbolicStackFlow.RegisterName)), effect,
            Move(R(Arm64SymbolicStackFlow.RegisterName), Slot(-64)), after, new(-1, OpCode.Return)], trackSp: true);
        FramePointerDereference.Run(method, 8);
        if (callWrites) Assert.That(effect.NativeStackPointerOffset, Is.EqualTo(-256));
        Assert.That(after.NativeStackPointerOffset, Is.Null);
    }

    [Test]
    public void StaticStackPathRetainsItsOwnCallOffsets()
    {
        var call = RawCall();
        FramePointerDereference.Run(Method([Take("X19", -256), call, new(-1, OpCode.Return)]), 8);
        Assert.That(call.NativeStackPointerOffset, Is.EqualTo(1234));
    }

    [TestCase(false)] [TestCase(true)]
    public void OnlyTheCurrentSymbolicEntryAnchorNeverWritesStackZero(bool anchorInGraph)
    {
        var anchor = Take(Arm64SymbolicStackFlow.RegisterName, 0);
        var actual = anchorInGraph ? anchor : Take(Arm64SymbolicStackFlow.RegisterName, 0);
        var dynamicAdjustment = new Instruction(-1, OpCode.Subtract, R(Arm64SymbolicStackFlow.RegisterName),
            R(Arm64SymbolicStackFlow.RegisterName), R("size")) { IntegerArithmeticWidth = 64 };
        var method = Method([actual, dynamicAdjustment, RawCall(), new(-1, OpCode.Return)], trackSp: true);
        method.PutExtraData(Arm64SymbolicStackFlow.EntryAnchorKey, anchor);
        FramePointerDereference.Run(method, 8);
        var harmless = method.GetExtraData<HashSet<Instruction>>(FramePointerDereference.NonClobberingTakesKey)!;
        Assert.That(harmless.Contains(anchor), Is.EqualTo(anchorInGraph));
        Assert.That(harmless.Contains(actual), Is.EqualTo(anchorInGraph));
        FramePointerDereference.Run(method, 8);
        Assert.That(method.GetExtraData<HashSet<Instruction>>(FramePointerDereference.NonClobberingTakesKey)!.Contains(anchor), Is.EqualTo(anchorInGraph));
    }

    [Test]
    public void TruncatedSpCannotSupplyANativeCallOffset()
    {
        var truncated = new Instruction(-1, OpCode.Move, R(Arm64SymbolicStackFlow.RegisterName), R("X19")) { IntegerMoveWidth = 32 };
        var call = RawCall();
        var method = Method([Take("X19", -64), truncated, call, new(-1, OpCode.Return)], trackSp: true);
        FramePointerDereference.Run(method, 8);
        Assert.That(call.NativeStackPointerOffset, Is.Null);
    }

    [TestCase(OpCode.NotImplemented)] [TestCase(OpCode.Invalid)] [TestCase(OpCode.Interrupt)]
    public void UnknownNativeEffectsInvalidateRegistersSpAndSavedPointerContents(OpCode unknownEffect)
    {
        var take = Take("X19", -256);
        var savedPointerUse = Add("X21", "X20");
        var registerUse = Add("X22", "X19");
        var indirectRead = Move(R("X23"), new MemoryOperand(R("X19")));
        var call = RawCall();
        var method = Method([take, new(-1, OpCode.Move, R(Arm64SymbolicStackFlow.RegisterName), R("X19")),
            Move(Slot(-64), R("X19")), new(-1, unknownEffect), Move(R("X20"), Slot(-64)),
            savedPointerUse, registerUse, indirectRead, call, new(-1, OpCode.Return)], trackSp: true);
        FramePointerDereference.Run(method, 8);
        Assert.That(savedPointerUse.OpCode, Is.EqualTo(OpCode.Add));
        Assert.That(registerUse.OpCode, Is.EqualTo(OpCode.Add));
        Assert.That(indirectRead.Operands[1], Is.TypeOf<MemoryOperand>());
        Assert.That(call.NativeStackPointerOffset, Is.Null);
        Assert.That(method.GetExtraData<HashSet<Instruction>>(FramePointerDereference.NonClobberingTakesKey)!, Does.Not.Contain(take));
        Assert.That(method.GetExtraData<HashSet<long>>(FramePointerDereference.OpaqueFrameAddressesKey)!, Does.Contain(-256L));
    }

    [Test]
    public void OverflowingMemoryAddressStaysUnresolvedAndInvalidatesStoredPointers()
    {
        var overflowing = Move(new MemoryOperand(R("X19"), addend: long.MaxValue), new Immediate(1));
        var use = Add("X21", "X20");
        var method = Method([Take("X19", 16), Move(Slot(-64), new AddressOf(Slot(-256))), overflowing,
            Move(R("X20"), Slot(-64)), use, new(-1, OpCode.Return)]);
        FramePointerDereference.Run(method, 8);
        Assert.That(overflowing.Operands[0], Is.TypeOf<MemoryOperand>());
        Assert.That(use.OpCode, Is.EqualTo(OpCode.Add));
    }
}
