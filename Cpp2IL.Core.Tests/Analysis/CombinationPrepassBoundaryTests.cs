using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class CombinationPrepassBoundaryTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Load() => app = TestGameLoader.LoadSimple2019Game();
    private sealed class NativeMethod : InjectedMethodAnalysisContext
    {
        private readonly ulong start;
        public override ulong UnderlyingPointer => start;
        internal NativeMethod(TypeAnalysisContext owner, TypeAnalysisContext result, ulong address, params TypeAnalysisContext[] args)
            : base(owner, "Run", result, MethodAttributes.Public | MethodAttributes.Static, args) => start = address;
    }
    private (NativeMethod Method, List<Instruction> Body) Lift(uint[] words, ulong address, TypeAnalysisContext result,
        params TypeAnalysisContext[] parameters)
    {
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Combination" + Guid.NewGuid().ToString("N"),
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = new NativeMethod(owner, result, address, parameters);
        var bytes = words.SelectMany(BitConverter.GetBytes).ToArray(); method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, address, new Disassembler.Options(true, true, false)).ToList();
        var lifter = new NewArmV8InstructionSet(); var body = new List<Instruction>();
        for (var n = 0; n < native.Count; n++) lifter.ConvertInstructionStatement(native[n], native, n, body, [], method);
        Assert.That(body.Any(i => i.OpCode is OpCode.NotImplemented or OpCode.Invalid), Is.False, string.Join("\n", native));
        return (method, body);
    }
    private MethodInfo Emit(NativeMethod method, List<Instruction> body, string returned, params string[] inputs)
    {
        foreach (var branch in body.Where(i => i.OpCode is OpCode.Jump or OpCode.ConditionalJump).ToArray())
            if (branch.Operands[0] is Immediate target)
                branch.SetOperand(0, body.First(i => i.Address == target.UnsignedValue));
        body.Add(new(body.Count, OpCode.Return, new Register(null, returned)));
        for (var n = 0; n < body.Count; n++) body[n].Index = n;
        method.ParameterOperands = inputs.Select(name => (IOperand)new Register(null, name)).ToList();
        method.AnalysisWarnings = []; method.ControlFlowGraph = new(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method); LocalVariables.ResolveTypesAndFields(method);
        for (var pass = 0; pass < 4; pass++)
        { FlagConditionRecovery.Run(method); ConstantFolder.Run(method); SsaSimplifier.Run(method); LocalVariables.PropagateTypes(method); }
        DeadCodeEliminator.Run(method); SsaForm.Remove(method); CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
        return new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
    }

    [Test]
    public void UnknownRegisterEffectsInvalidateAnAdrpPage()
    {
        // CAS X0,X1,[X2] is opaque to this decoder: X0 may be replaced by
        // the observed value. Neither a native cache nor a fallback may reuse it.
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "UnknownEffect" + Guid.NewGuid().ToString("N"),
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = new NativeMethod(owner, app.SystemTypes.SystemVoidType, 0x100001000UL);
        uint[] words = [0x90000000, 0xC8A07C41, 0xB9400003];
        var bytes = words.SelectMany(BitConverter.GetBytes).ToArray(); method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, method.UnderlyingPointer, new Disassembler.Options(true, true, false)).ToList();
        var body = new List<Instruction>(); var lifter = new NewArmV8InstructionSet();
        for (var n = 0; n < native.Count; n++) lifter.ConvertInstructionStatement(native[n], native, n, body, [], method);
        Assert.That(body.Any(i => i.OpCode == OpCode.NotImplemented), Is.True);
        Assert.That(body.Last().Operands[1], Is.TypeOf<MemoryOperand>());
        Assert.That(((MemoryOperand)body.Last().Operands[1]).Base, Is.TypeOf<Register>());
        Assert.That(((Register)((MemoryOperand)body.Last().Operands[1]).Base!).Name, Is.EqualTo("X0"));
    }

    [Test]
    public void AdrpPlusAddWTruncatesBeforeBeingObservedThroughX()
    {
        // adrp x8,current page; add w0,w8,#16. ADRP is 64-bit, but ADD W
        // must discard the page's high half and define X0 with zero extension.
        var (method, body) = Lift([0x90000008, 0x11004100], 0x100001000UL, app.SystemTypes.SystemUInt64Type);
        var run = Emit(method, body, "X0");
        Assert.That(run.Invoke(null, []), Is.EqualTo(0x1010UL));
    }

    [Test]
    public void FmovLoopHeaderMustUseTheDefinitionFromEachIncomingEdge()
    {
        // mov w8,#float(1); loop:fmov s0,w8; mov w8,#float(2);
        // sub w1,w1,#1; cbnz w1,loop.
        var (method, body) = Lift([0x52A7F008, 0x1E270100, 0x52A80008, 0x51000421, 0x35FFFFA1],
            0, app.SystemTypes.SystemSingleType, app.SystemTypes.SystemInt32Type);
        Assert.That(body.Where(i => i.Address == 4).SelectMany(i => i.Operands).OfType<FloatLiteral>(), Is.Empty,
            "A linear constant from before the header is not valid on the loop back edge.");
        var run = Emit(method, body, "V0", "X1");
        Assert.That(run.Invoke(null, [1]), Is.EqualTo(1f));
        Assert.That(run.Invoke(null, [2]), Is.EqualTo(2f));
        Assert.That(run.Invoke(null, [5]), Is.EqualTo(2f));
    }

    [Test]
    public void AdrpLoopHeaderMustNotRefoldTheInitialPageAcrossABackEdge()
    {
        // adrp x8,0x20000; loop:add x0,x8,#16; mov x8,#0x30000;
        // sub w1,w1,#1; cbnz w1,loop.
        var (method, body) = Lift([0x90000108, 0x91004100, 0xD2A00068, 0x51000421, 0x35FFFFA1],
            0, app.SystemTypes.SystemUInt64Type, app.SystemTypes.SystemInt32Type);
        Assert.That(body.Any(i => i.Address == 4 && i.OpCode == OpCode.Move
            && i.Operands is [Register { Name: "X0" }, Immediate]), Is.False,
            "The ADD must keep the live X8 definition at this CFG join.");
        var run = Emit(method, body, "X0", "X1");
        Assert.That(run.Invoke(null, [1]), Is.EqualTo(0x20010UL));
        Assert.That(run.Invoke(null, [2]), Is.EqualTo(0x30010UL));
        Assert.That(run.Invoke(null, [5]), Is.EqualTo(0x30010UL));
    }

    [TestCase(false)] [TestCase(true)]
    public void CallsInvalidateTheAdrpDefinitionOfTheLinkRegister(bool indirect)
    {
        // Reuse the known allocator target from Arm64CallPreanalysisTests rather
        // than making the function prober inspect an invented direct-call body.
        var target = app.GetOrCreateKeyFunctionAddresses().il2cpp_array_new_specific;
        Assert.That(target, Is.GreaterThan(0x104UL));
        var start = target - 0x104;
        // ADRP X30,current page; BL target / BLR X9; LDR W0,[X30]. Both
        // call forms write LR, even though X30 is outside X0..X18 scratch GPRs.
        var (_, body) = Lift([0x9000001E, indirect ? 0xD63F0120U : 0x94000040U, 0xB94003C0],
            start, app.SystemTypes.SystemVoidType);
        Assert.That(body.Any(i => i.OpCode is OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall), Is.True);
        var read = body.Single(i => i.Address == start + 8 && i.OpCode == OpCode.Move && i.Operands[0] is Register { Name: "X0" });
        Assert.That(read.Operands[1], Is.TypeOf<MemoryOperand>());
        Assert.That(((MemoryOperand)read.Operands[1]).Base, Is.TypeOf<Register>());
        Assert.That(((Register)((MemoryOperand)read.Operands[1]).Base!).Name, Is.EqualTo("X30"));
    }

    [TestCase(0xB8404D00U, true, false, 4)] // ldr w0,[x8,#4]!
    [TestCase(0xB8004D01U, false, false, 4)] // str w1,[x8,#4]!
    [TestCase(0xB8404500U, true, false, 4)] // ldr w0,[x8],#4
    [TestCase(0x29C10500U, true, true, 8)] // ldp w0,w1,[x8,#8]!
    public void AdrpCacheMustObserveWritebackOnTheCorrectSideOfTheAccess(uint access, bool load, bool pair, int increment)
    {
        const long page = 0x100001000;
        var (_, body) = Lift([0x90000008, access], (ulong)page, app.SystemTypes.SystemVoidType);
        var post = access == 0xB8404500U;
        var registers = new Dictionary<string, long> { ["X1"] = 0xABCD };
        var memory = new Dictionary<long, long> { [page] = 111, [page + 4] = 222, [page + 8] = 333, [page + 12] = 444 };
        long Address(MemoryOperand memoryOperand) => (memoryOperand.Base is Register basis ? registers[basis.Name] : 0) + memoryOperand.Addend;
        long Read(IOperand operand) => operand switch
        {
            Immediate immediate => immediate.Value,
            Register register => registers[register.Name],
            MemoryOperand memoryOperand => memory[Address(memoryOperand)],
            _ => throw new InvalidOperationException(operand.ToString())
        };
        foreach (var instruction in body)
        {
            long value;
            if (instruction.OpCode == OpCode.Move) value = Read(instruction.Operands[1]);
            else if (instruction.OpCode == OpCode.Add) value = Read(instruction.Operands[1]) + Read(instruction.Operands[2]);
            else throw new InvalidOperationException(instruction.ToString());
            if (instruction.Operands[0] is Register destination) registers[destination.Name] = value;
            else if (instruction.Operands[0] is MemoryOperand location) memory[Address(location)] = value;
            else throw new InvalidOperationException(instruction.ToString());
        }
        Assert.That(registers["X8"], Is.EqualTo(page + increment));
        if (load)
        {
            Assert.That(registers["X0"], Is.EqualTo(post ? 111 : pair ? 333 : 222));
            if (pair) Assert.That(registers["X1"], Is.EqualTo(444));
        }
        else
        {
            Assert.That(memory[page], Is.EqualTo(111), "The old page must not be overwritten by a pre-indexed store.");
            Assert.That(memory[page + increment], Is.EqualTo(0xABCD));
        }
    }
}
