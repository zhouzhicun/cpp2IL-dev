using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

/// <summary>
/// Decode actual A64 encodings, retain their control flow, then execute the stack/SSA result.
/// The oracle is ordinary address arithmetic, independently of the stack recognizer's register names.
/// The tiny executor models the integer and memory operations in these fixtures, not native callees.
/// </summary>
[NonParallelizable]
public class Arm64SymbolicStackFlowTests
{
    private ApplicationAnalysisContext _app = null!;
    // InjectedMethodAnalysisContext.UnderlyingPointer is zero: raw-word probes must index RawBytes.
    private const ulong CodeBase = 0;
    private const long FrameBase = 0x100000;
    private const uint Ret = 0xD65F03C0;
    private const uint Nop = 0xD503201F;
    private const uint CallX16 = 0xD63F0200;

    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    // Register 31 means SP in ADD-immediate and ADD/SUB-extended, but ZR in MOV-register.
    private static uint AddImmediate(int destination, int source, int amount)
        => (amount < 0 ? 0xD1000000U : 0x91000000U) | (uint)Math.Abs(amount) << 10 | (uint)source << 5 | (uint)destination;
    private static uint SubExtended(int destination, int source, int amountRegister)
        => 0xCB206000U | (uint)amountRegister << 16 | (uint)source << 5 | (uint)destination;
    private static uint Copy(int destination, int source)
        => 0xAA0003E0U | (uint)source << 16 | (uint)destination;
    private static uint LoadStore(bool load, int value, int basis, int offset = 0)
        => (load ? 0xF9400000U : 0xF9000000U) | (uint)(offset / 8) << 10 | (uint)basis << 5 | (uint)value;
    private static uint Indexed(bool load, int value, int index)
        => (load ? 0xF8607800U : 0xF8207800U) | (uint)index << 16 | 31U << 5 | (uint)value;
    private static uint Writeback(bool load, int value, int offset, bool pre)
        => (load ? 0xF8400000U : 0xF8000000U) | ((uint)offset & 0x1FF) << 12
            | (pre ? 0xC00U : 0x400U) | 31U << 5 | (uint)value;
    private static uint PairWriteback(bool load, int first, int second, int offset)
        => (load ? 0xA8C00000U : 0xA9800000U) | ((uint)(offset / 8) & 0x7F) << 15
            | (uint)second << 10 | 31U << 5 | (uint)first;
    private static uint Branch(int from, int to) => 0x14000000U | ((uint)(to - from) & 0x3FFFFFF);
    private static uint ZeroBranch(int from, int to, int register, bool nonzero = false)
        => (nonzero ? 0xB5000000U : 0xB4000000U) | ((uint)(to - from) & 0x7FFFF) << 5 | (uint)register;

    private MethodAnalysisContext Prepare(params uint[] words)
    {
        var type = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "SymbolicStack" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = type.InjectMethodContext("Run", _app.SystemTypes.SystemUInt64Type, MethodAttributes.Static | MethodAttributes.Public);
        Assert.That(method.UnderlyingPointer, Is.EqualTo(CodeBase));
        var bytes = words.SelectMany(BitConverter.GetBytes).ToArray();
        method.RawBytes = new BinarySlice(bytes);
        method.AnalysisWarnings = [];
        var native = Disassembler.Disassemble(bytes, CodeBase, new(true, true, false)).ToList();
        Assert.That(native.Count, Is.EqualTo(words.Length));
        List<Instruction> lifted = [];
        List<ulong> addresses = [];
        var lifter = new NewArmV8InstructionSet();
        for (var index = 0; index < native.Count; index++)
            lifter.ConvertInstructionStatement(native[index], native, index, lifted, addresses, method);
        Assert.That(lifted.Any(i => i.OpCode is OpCode.Invalid or OpCode.NotImplemented), Is.False,
            "Every fixture instruction must be lifted before stack recovery is exercised.");
        foreach (var instruction in lifted.Where(i => i.OpCode is OpCode.Jump or OpCode.ConditionalJump))
        {
            var address = ((Immediate)instruction.Operands[0]).UnsignedValue;
            var index = addresses.IndexOf(address);
            Assert.That(index, Is.GreaterThanOrEqualTo(0), $"Missing native branch target {address:X}");
            instruction.SetOperand(0, lifted[index]);
        }
        method.ControlFlowGraph = new(lifted);
        StackAnalyzer.Analyze(method);
        FramePointerDereference.Run(method);
        method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method);
        Assert.That(method.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.ShiftStack), Is.False);
        Assert.That(method.ControlFlowGraph.Instructions.SelectMany(i => i.Operands).Any(ContainsStackOffset), Is.False,
            "Uncorrected SP-relative StackOffset operands must not survive stack analysis.");
        return method;
    }

    private static bool ContainsStackOffset(IOperand operand) => operand switch
    {
        StackOffset => true,
        AddressOf address => ContainsStackOffset(address.Target),
        MemoryOperand memory => memory.Base != null && ContainsStackOffset(memory.Base)
            || memory.Index != null && ContainsStackOffset(memory.Index),
        _ => false
    };

    [TestCase(16, 16, 16, 16)]
    [TestCase(16, 32, 48, 64)]
    [TestCase(0, 16, 0, 32)]
    public void FourDynamicAllocationsUseThePreviousSp(int a, int b, int c, int d)
    {
        var method = Prepare(AddImmediate(29, 31, 0),
            SubExtended(19, 31, 9), AddImmediate(31, 19, 0),
            SubExtended(20, 31, 10), AddImmediate(31, 20, 0),
            SubExtended(21, 31, 11), AddImmediate(31, 21, 0),
            SubExtended(22, 31, 12), AddImmediate(31, 22, 0),
            Copy(0, 22), AddImmediate(31, 29, 0), Ret);
        var run = new Execution(method, new() { ["X9"] = a, ["X10"] = b, ["X11"] = c, ["X12"] = d });
        Assert.That(run.Run(), Is.EqualTo(FrameBase - a - b - c - d));
        Assert.That(run.Last("X19"), Is.EqualTo(FrameBase - a));
        Assert.That(run.Last("X20"), Is.EqualTo(FrameBase - a - b));
        Assert.That(run.Last("X21"), Is.EqualTo(FrameBase - a - b - c));
        Assert.That(run.Last("X22"), Is.EqualTo(FrameBase - a - b - c - d));
    }

    [Test]
    public void ExtendedSubtractCanWriteSpDirectly()
    {
        var method = Prepare(AddImmediate(29, 31, 0), SubExtended(31, 31, 9), SubExtended(31, 31, 10),
            AddImmediate(0, 31, 0), AddImmediate(31, 29, 0), Ret);
        Assert.That(new Execution(method, new() { ["X9"] = 16, ["X10"] = 32 }).Run(), Is.EqualTo(FrameBase - 48));
    }

    [TestCase(false)]
    [TestCase(true)]
    public void DynamicSpSurvivesAnotherBlockAndAnUnknownCall(bool call)
    {
        var method = Prepare(AddImmediate(29, 31, 0), SubExtended(19, 31, 24), AddImmediate(31, 19, 0),
            call ? CallX16 : Branch(3, 5), Nop, SubExtended(20, 31, 25), AddImmediate(31, 20, 0),
            Copy(0, 20), AddImmediate(31, 29, 0), Ret);
        Assert.That(new Execution(method, new() { ["X24"] = 16, ["X25"] = 32 }).Run(), Is.EqualTo(FrameBase - 48));
        if (call)
            Assert.That(method.ControlFlowGraph!.Instructions.Single(i => i.OpCode == OpCode.IndirectCall).NativeStackPointerOffset, Is.Null,
                "A native call at an unknown SP must not inherit the old fixed-frame offset.");
    }

    [TestCase(0)]
    [TestCase(8)]
    [TestCase(24)]
    public void DirectSpMemoryUsesDynamicAddress(int addend)
    {
        var method = Prepare(AddImmediate(29, 31, 0), SubExtended(19, 31, 9), AddImmediate(31, 19, 0),
            LoadStore(false, 1, 31, addend), LoadStore(true, 0, 31, addend), AddImmediate(31, 29, 0), Ret);
        var run = new Execution(method, new() { ["X9"] = 32, ["X1"] = 0x12345678 });
        Assert.That(run.Run(), Is.EqualTo(0x12345678));
        Assert.That(run.Writes.Single(), Is.EqualTo((FrameBase - 32 + addend, 0x12345678L)));
        Assert.That(ReadAt(method, 4).Operands[1], Is.TypeOf<MemoryOperand>());
    }

    [TestCase(0, false)]
    [TestCase(3, false)]
    [TestCase(7, true)]
    public void IndexedSpMemoryKeepsTheDynamicBaseAndScaledOrZeroIndex(int index, bool zero)
    {
        var method = Prepare(AddImmediate(29, 31, 0), SubExtended(19, 31, 9), AddImmediate(31, 19, 0),
            Indexed(false, 1, zero ? 31 : 2), Indexed(true, 0, zero ? 31 : 2), AddImmediate(31, 29, 0), Ret);
        var run = new Execution(method, new() { ["X9"] = 64, ["X1"] = 71, ["X2"] = index });
        Assert.That(run.Run(), Is.EqualTo(71));
        Assert.That(run.Writes.Single(), Is.EqualTo((FrameBase - 64 + (zero ? 0 : index * 8), 71L)));
    }

    [Test]
    public void SingleRegisterPreAndPostWritebackUseDifferentSpVersions()
    {
        var method = Prepare(AddImmediate(29, 31, 0), SubExtended(19, 31, 9), AddImmediate(31, 19, 0),
            Writeback(false, 1, -16, true), Writeback(true, 0, 16, false),
            AddImmediate(20, 31, 0), AddImmediate(31, 29, 0), Ret);
        var run = new Execution(method, new() { ["X9"] = 32, ["X1"] = 123 });
        Assert.That(run.Run(), Is.EqualTo(123));
        Assert.That(run.Writes.Single(), Is.EqualTo((FrameBase - 48, 123L)));
        Assert.That(run.Last("X20"), Is.EqualTo(FrameBase - 32));
    }

    [Test]
    public void PairPreAndPostWritebackApplyTheDeltaOncePerPair()
    {
        var method = Prepare(AddImmediate(29, 31, 0), SubExtended(19, 31, 9), AddImmediate(31, 19, 0),
            PairWriteback(false, 1, 2, -16), PairWriteback(true, 0, 3, 16),
            AddImmediate(20, 31, 0), AddImmediate(31, 29, 0), Ret);
        var run = new Execution(method, new() { ["X9"] = 32, ["X1"] = 123, ["X2"] = 456 });
        Assert.That(run.Run(), Is.EqualTo(123));
        Assert.That(run.Last("X3"), Is.EqualTo(456));
        Assert.That(run.Writes, Is.EqualTo(new[] { (FrameBase - 48, 123L), (FrameBase - 40, 456L) }));
        Assert.That(run.Last("X20"), Is.EqualTo(FrameBase - 32));
    }

    [Test]
    public void FixedFpAccessAndRestoredSpRecoverTheExactCallOffset()
    {
        var method = Prepare(AddImmediate(31, 31, -64), AddImmediate(29, 31, 0), LoadStore(false, 1, 29, 16),
            SubExtended(19, 31, 24), AddImmediate(31, 19, 0), LoadStore(true, 20, 29, 16), CallX16,
            AddImmediate(31, 29, 0), CallX16, Copy(0, 20), AddImmediate(31, 31, 64), Ret);
        var calls = method.ControlFlowGraph!.Instructions.Where(i => i.OpCode == OpCode.IndirectCall).OrderBy(i => i.Address).ToArray();
        Assert.That(calls, Has.Length.EqualTo(2));
        Assert.That(calls[0].NativeStackPointerOffset, Is.Null);
        Assert.That(calls[1].NativeStackPointerOffset, Is.EqualTo(-64));
        Assert.That(ReadAt(method, 5).Operands[1], Is.TypeOf<Register>());
        Assert.That(SlotOffset((Register)ReadAt(method, 5).Operands[1]), Is.EqualTo(-48));
        Assert.That(new Execution(method, new() { ["X24"] = 48, ["X1"] = 987 }).Run(), Is.EqualTo(987));
    }

    [TestCase(0)]
    [TestCase(1)]
    public void DifferentSpValuesAtMergeDoNotInventAFixedSlot(int condition)
    {
        var method = Prepare(AddImmediate(29, 31, 0), ZeroBranch(1, 5, 2), SubExtended(19, 31, 9),
            AddImmediate(31, 19, 0), Branch(4, 6), AddImmediate(31, 29, 0),
            LoadStore(true, 0, 31), AddImmediate(31, 29, 0), Ret);
        Assert.That(ReadAt(method, 6).Operands[1], Is.TypeOf<MemoryOperand>());
        Assert.That(method.ControlFlowGraph!.Instructions.Any(i => i.OpCode == OpCode.Phi
            && i.Destination is Register { Name: "ARM64_SP" }), Is.True);
        var run = new Execution(method, new() { ["X9"] = 16, ["X2"] = condition },
            new() { [FrameBase] = 7, [FrameBase - 16] = 9 });
        Assert.That(run.Run(), Is.EqualTo(condition == 0 ? 7 : 9));
    }

    [Test]
    public void BothBranchesRestoringFpReestablishAFixedSpAtTheMerge()
    {
        var method = Prepare(AddImmediate(31, 31, -64), AddImmediate(29, 31, 0), ZeroBranch(2, 7, 2),
            SubExtended(19, 31, 24), AddImmediate(31, 19, 0), AddImmediate(31, 29, 0), Branch(6, 10),
            SubExtended(20, 31, 25), AddImmediate(31, 20, 0), AddImmediate(31, 29, 0),
            CallX16, AddImmediate(0, 31, 8), AddImmediate(31, 31, 64), Ret);
        Assert.That(method.ControlFlowGraph!.Instructions.Single(i => i.OpCode == OpCode.IndirectCall).NativeStackPointerOffset, Is.EqualTo(-64));
        foreach (var condition in new[] { 0, 1 })
            Assert.That(new Execution(method, new() { ["X24"] = 16, ["X25"] = 48, ["X2"] = condition }).Run(), Is.EqualTo(FrameBase - 56));
    }

    [Test]
    public void LoopCarriedDynamicSpConvergesAndExecutesAllAllocations()
    {
        var previousLimit = StackAnalyzer.MaxBlockVisitCount;
        try
        {
            StackAnalyzer.MaxBlockVisitCount = 64;
            var method = Prepare(AddImmediate(29, 31, 0), Copy(20, 2),
                SubExtended(19, 31, 9), AddImmediate(31, 19, 0), AddImmediate(20, 20, -1),
                ZeroBranch(5, 2, 20, true), AddImmediate(0, 31, 0), AddImmediate(31, 29, 0), Ret);
            Assert.That(new Execution(method, new() { ["X9"] = 16, ["X2"] = 4 }).Run(), Is.EqualTo(FrameBase - 64));
            Assert.That(method.ControlFlowGraph!.Instructions.Any(i => i.OpCode == OpCode.Phi
                && i.Destination is Register { Name: "ARM64_SP" }), Is.True);
        }
        finally { StackAnalyzer.MaxBlockVisitCount = previousLimit; }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void ZeroRegisterReadsAndDiscardedWritesNeverAliasSp(bool word)
    {
        var moveZero = (word ? 0x2A1F03E0U : 0xAA1F03E0U);
        // MOV XZR,X1 must discard the write; MOV X0/W0,XZR/WZR must still produce zero.
        var method = Prepare(AddImmediate(29, 31, 0), SubExtended(19, 31, 9), AddImmediate(31, 19, 0),
            Copy(31, 1), moveZero, AddImmediate(20, 31, 0), AddImmediate(31, 29, 0), Ret);
        var run = new Execution(method, new() { ["X9"] = 32, ["X1"] = 0x76543210 });
        Assert.That(run.Run(), Is.Zero);
        Assert.That(run.Last("X20"), Is.EqualTo(FrameBase - 32));
    }

    [Test]
    public void ImmediateAdjustmentsAfterDynamicAllocationRemainRelativeToThatAllocation()
    {
        var method = Prepare(AddImmediate(29, 31, 0), SubExtended(19, 31, 9), AddImmediate(31, 19, 0),
            AddImmediate(31, 31, -32), AddImmediate(31, 31, 16), AddImmediate(0, 31, 8),
            AddImmediate(31, 29, 0), Ret);
        Assert.That(new Execution(method, new() { ["X9"] = 48 }).Run(), Is.EqualTo(FrameBase - 56));
    }

    private static Instruction ReadAt(MethodAnalysisContext method, int nativeIndex)
        => method.ControlFlowGraph!.Instructions.Single(i => i.Address == CodeBase + (ulong)nativeIndex * 4
            && i.OpCode == OpCode.Move && i.MemoryAccessSize != 0 && i.Destination is Register);

    private static long? SlotOffset(Register register)
    {
        if (!register.Name.StartsWith("stack_", StringComparison.Ordinal)) return null;
        var text = register.Name[6..];
        return text.StartsWith('-') ? -long.Parse(text[1..], NumberStyles.HexNumber, CultureInfo.InvariantCulture)
            : long.Parse(text, NumberStyles.HexNumber, CultureInfo.InvariantCulture);
    }

    private sealed class Execution
    {
        private readonly ISILControlFlowGraph _cfg;
        private readonly Dictionary<Register, long?> _registers = [];
        private readonly Dictionary<string, long> _inputs;
        private readonly Dictionary<string, long> _last = [];
        private readonly Dictionary<long, long> _memory;
        public readonly List<(long Address, long Value)> Writes = [];

        public Execution(MethodAnalysisContext method, Dictionary<string, long> inputs, Dictionary<long, long>? memory = null)
        {
            _cfg = method.ControlFlowGraph!;
            _inputs = inputs;
            _memory = memory ?? [];
        }

        public long Last(string register) => _last[register];

        private long Address(IOperand operand) => operand switch
        {
            Register slot when SlotOffset(slot) is { } offset => FrameBase + offset,
            MemoryOperand memory => (memory.Base == null ? 0 : Value(memory.Base)) + memory.Addend
                + (memory.Index == null ? 0 : Value(memory.Index) * Math.Max(1, memory.Scale)),
            _ => throw new InvalidOperationException($"Not an addressable operand: {operand}")
        };

        private long Value(IOperand operand) => operand switch
        {
            Immediate immediate => immediate.Value,
            AddressOf address => Address(address.Target),
            MemoryOperand memory => _memory[Address(memory)],
            Register register when SlotOffset(register) is { } offset => _memory[FrameBase + offset],
            Register register when _registers.TryGetValue(register, out var value) && value.HasValue => value.Value,
            Register register when register.Version <= 0 && _inputs.TryGetValue(register.Name, out var value) => value,
            _ => throw new InvalidOperationException($"Read before definition in stack fixture: {operand}")
        };

        // SSA currently inserts unpruned phis, including registers first written in the loop body
        // and unused before that write. Preserve their undefined value; fail only on a real use.
        private long? PhiValue(IOperand operand) => operand switch
        {
            Register register when SlotOffset(register) is { } offset => _memory.TryGetValue(FrameBase + offset, out var value) ? value : null,
            Register register when _registers.TryGetValue(register, out var value) => value,
            Register register when register.Version <= 0 => _inputs.TryGetValue(register.Name, out var value) ? value : null,
            _ => Value(operand)
        };

        private void Assign(IOperand operand, long value)
        {
            if (operand is MemoryOperand || operand is Register slot && SlotOffset(slot) != null)
            {
                var address = Address(operand);
                _memory[address] = value;
                Writes.Add((address, value));
                return;
            }
            if (operand is not Register register) throw new InvalidOperationException($"Unsupported destination {operand}");
            _registers[register] = value;
            _last[register.Name] = value;
        }

        public long Run()
        {
            Block? predecessor = null;
            var block = _cfg.EntryBlock;
            for (var steps = 0; steps < 256; steps++)
            {
                // Phi operands are positional; evaluate all incoming values before writing any result.
                var edge = predecessor == null ? -1 : block.Predecessors.IndexOf(predecessor);
                var phis = block.Instructions.Where(i => i.OpCode == OpCode.Phi).ToArray();
                var incoming = phis.Select(i => (i.Operands[0], PhiValue(i.Operands[edge + 1]))).ToArray();
                foreach (var (destination, value) in incoming)
                {
                    if (value is { } known) Assign(destination, known);
                    else if (destination is Register slot && SlotOffset(slot) is { } offset) _memory.Remove(FrameBase + offset);
                    else _registers[(Register)destination] = null;
                }
                Block? next = null;
                foreach (var instruction in block.Instructions)
                {
                    var op = instruction.Operands;
                    long result;
                    switch (instruction.OpCode)
                    {
                        case OpCode.Nop: case OpCode.Phi: continue;
                        case OpCode.Call: case OpCode.IndirectCall:
                            Assign(op[1], 0); continue; // opaque callee preserves SP and callee-saved registers
                        case OpCode.CallVoid: continue;
                        case OpCode.ReadCallResult: Assign(op[0], 0); continue;
                        case OpCode.Return: return op.Count == 0 ? 0 : Value(op[0]);
                        case OpCode.Jump:
                            next = (Block)op[0]; continue;
                        case OpCode.ConditionalJump:
                            var target = (Block)op[0];
                            next = Value(op[1]) != 0 ? target : block.Successors.Single(b => b != target); continue;
                        case OpCode.Move: result = Value(op[1]); break;
                        case OpCode.Add: result = unchecked(Value(op[1]) + Value(op[2])); break;
                        case OpCode.Subtract: result = unchecked(Value(op[1]) - Value(op[2])); break;
                        case OpCode.Multiply: result = unchecked(Value(op[1]) * Value(op[2])); break;
                        case OpCode.And: result = Value(op[1]) & Value(op[2]); break;
                        case OpCode.Or: result = Value(op[1]) | Value(op[2]); break;
                        case OpCode.ShiftLeft: result = Value(op[1]) << (int)Value(op[2]); break;
                        case OpCode.ShiftRight: result = Value(op[1]) >> (int)Value(op[2]); break;
                        case OpCode.ShiftRightUnsigned: result = (long)((ulong)Value(op[1]) >> (int)Value(op[2])); break;
                        case OpCode.CheckEqual: result = Value(op[1]) == Value(op[2]) ? 1 : 0; break;
                        case OpCode.CheckNotEqual: result = Value(op[1]) != Value(op[2]) ? 1 : 0; break;
                        case OpCode.Not: result = Value(op[1]) == 0 ? 1 : 0; break;
                        case OpCode.Convert:
                            result = ((TypeAnalysisContext)op[1]).FullName switch
                            {
                                "System.UInt32" => (uint)Value(op[2]),
                                "System.Int32" => (int)Value(op[2]),
                                "System.UInt64" or "System.Int64" => Value(op[2]),
                                var type => throw new InvalidOperationException($"Unsupported fixture conversion {type}")
                            };
                            break;
                        default: throw new InvalidOperationException($"Unsupported stack fixture instruction {instruction}");
                    }
                    if (instruction.IntegerArithmeticWidth == 32 || instruction.IntegerMoveWidth == 32)
                        result = unchecked((uint)result);
                    Assign(op[0], result);
                }
                if (next == null)
                {
                    if (block.Successors.Count != 1) throw new InvalidOperationException("Missing fixture control-flow decision");
                    next = block.Successors[0];
                }
                predecessor = block;
                block = next;
            }
            throw new InvalidOperationException("Symbolic stack fixture exceeded its bounded execution steps");
        }
    }
}
