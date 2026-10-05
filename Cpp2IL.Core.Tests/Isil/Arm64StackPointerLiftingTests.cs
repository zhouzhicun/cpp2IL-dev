using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Isil;

public class Arm64StackPointerLiftingTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private (InjectedMethodAnalysisContext Method, List<Arm64Instruction> Native) Decode(params uint[] words)
    {
        var bytes = words.SelectMany(BitConverter.GetBytes).ToArray();
        var native = Disassembler.Disassemble(bytes, 0).ToList();
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent",
            "StackPointerLifting" + Guid.NewGuid().ToString("N"), _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        method.RawBytes = new BinarySlice(bytes); method.AnalysisWarnings = [];
        return (method, native);
    }

    private List<Instruction> Lift(params uint[] words)
    {
        var (method, native) = Decode(words);
        return Lift(method, native);
    }

    private static List<Instruction> Lift(InjectedMethodAnalysisContext method, List<Arm64Instruction> native)
    {
        List<Instruction> lifted = [];
        var lifter = new NewArmV8InstructionSet();
        for (var index = 0; index < native.Count; index++)
            lifter.ConvertInstructionStatement(native[index], native, index, lifted, [], method);
        return lifted;
    }

    private static bool WritesSp(Instruction instruction)
        => instruction.Destination is Register { Name: "ARM64_SP" };

    private static bool ReadsStackAddress(Instruction instruction)
        => instruction.Operands.Any(o => o is AddressOf { Target: StackOffset });

    [TestCase(0x9100027FU)] // ADD SP,X19,#0 (MOV SP,X19 alias)
    [TestCase(0xD100427FU)] // SUB SP,X19,#16
    [TestCase(0x8B29627FU)] // ADD SP,X19,X9,UXTX
    [TestCase(0xCB29627FU)] // SUB SP,X19,X9,UXTX
    public void ImmediateAndExtendedDestinationsWriteTheRealStackPointer(uint encoding)
    {
        var lifted = Lift(encoding);
        var write = lifted.Single(WritesSp);
        Assert.That(write.OpCode, Is.AnyOf(OpCode.Move, OpCode.Add, OpCode.Subtract));
        Assert.That(write.OpCode == OpCode.Move ? write.IntegerMoveWidth : write.IntegerArithmeticWidth, Is.EqualTo(64));
        Assert.That(write.Operands[1], Is.TypeOf<Register>());
        Assert.That(((Register)write.Operands[1]).Name, Is.EqualTo("X19"));
    }

    [TestCase(0x9100027FU)] // ADD SP,X19,#0
    [TestCase(0xD100027FU)] // SUB SP,X19,#0
    public void FullWidthZeroDisplacementSpAssignmentIsAnExactCopy(uint encoding)
    {
        var copy = Lift(encoding).Single();
        Assert.That(copy.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(copy.IntegerMoveWidth, Is.EqualTo(64));
        Assert.That(copy.IntegerArithmeticWidth, Is.Zero);
        Assert.That(WritesSp(copy), Is.True);
        Assert.That(copy.Operands, Has.Count.EqualTo(2));
        Assert.That(((Register)copy.Operands[1]).Name, Is.EqualTo("X19"));
    }

    [TestCase(0x910003EAU, false)] // ADD X10,SP,#0
    [TestCase(0x8B2963E0U, false)] // ADD X0,SP,X9,UXTX
    [TestCase(0x8B2963FFU, true)]  // ADD SP,SP,X9,UXTX
    public void ImmediateAndExtendedSourcesObserveCurrentSp(uint encoding, bool writesSp)
    {
        var lifted = Lift(encoding);
        Assert.That(lifted.Any(ReadsStackAddress), Is.True);
        Assert.That(lifted.Any(WritesSp), Is.EqualTo(writesSp));
    }

    [TestCase(0x910003E8U, 0)]   // ADD X8,SP,#0 (possibly decoded as MOV)
    [TestCase(0xD10003E8U, 0)]   // SUB X8,SP,#0
    [TestCase(0x910083E8U, 32)]  // ADD X8,SP,#32
    [TestCase(0xD10083E8U, -32)] // SUB X8,SP,#32
    public void ImmediateSpAddressesCarryFullWidthCopyEvidence(uint encoding, int displacement)
    {
        var copy = Lift(encoding).Single();
        Assert.That(copy.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(copy.IntegerMoveWidth, Is.EqualTo(64));
        Assert.That(copy.IntegerArithmeticWidth, Is.Zero);
        Assert.That(copy.MemoryAccessSize, Is.Zero);
        Assert.That(copy.NativeMemoryAccess, Is.Null);
        Assert.That(copy.Destination, Is.TypeOf<Register>());
        Assert.That(((Register)copy.Destination!).Name, Is.EqualTo("X8"));
        Assert.That(copy.Operands[1], Is.TypeOf<AddressOf>());
        Assert.That(((AddressOf)copy.Operands[1]).Target, Is.TypeOf<StackOffset>());
        Assert.That(((StackOffset)((AddressOf)copy.Operands[1]).Target).Offset, Is.EqualTo(displacement));
    }

    [TestCase(0x910003E8U, 0)]
    [TestCase(0xD10003E8U, 0)]
    [TestCase(0x910083E8U, 32)]
    [TestCase(0xD10083E8U, -32)]
    public void DynamicStackAnalysisPreservesTheOriginalSpReadAndItsWidth(uint encoding, int displacement)
    {
        // SUB X19,SP,X9,UXTX; ADD SP,X19,#0; read SP; SUB X0,X8,X10; RET.
        // X9 is unknown, so a fixed frame offset cannot replace the current SP.
        var (method, native) = Decode(0xCB2963F3U, 0x9100027FU, encoding, 0xCB0A0100U, 0xD65F03C0U);
        var lifted = Lift(method, native);
        var copy = lifted.Single(i => i.Address == 8 && i.Destination is Register { Name: "X8" });
        method.ControlFlowGraph = new ISILControlFlowGraph(lifted);
        StackAnalyzer.Analyze(method);

        var instructions = method.ControlFlowGraph.Instructions;
        Assert.That(method.GetExtraData<object>(Arm64SymbolicStackFlow.ActiveKey), Is.EqualTo(true));
        Assert.That(instructions.Contains(copy), Is.True, "Keep the native instruction identity and address.");
        Assert.That(copy.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(copy.IntegerMoveWidth, Is.EqualTo(64));
        Assert.That(copy.Address, Is.EqualTo(8UL));
        Assert.That(copy.Operands[1], Is.TypeOf<Register>());
        var source = (Register)copy.Operands[1];
        if (displacement == 0)
            Assert.That(source.Name, Is.EqualTo(Arm64SymbolicStackFlow.RegisterName));
        else
        {
            var address = instructions.Single(i => i.Destination is Register r && r.Name == source.Name);
            Assert.That(address.OpCode, Is.EqualTo(OpCode.Add));
            Assert.That(address.IntegerArithmeticWidth, Is.EqualTo(64));
            Assert.That(((Register)address.Operands[1]).Name, Is.EqualTo(Arm64SymbolicStackFlow.RegisterName));
            Assert.That(((Immediate)address.Operands[2]).Value, Is.EqualTo(displacement));
            Assert.That(instructions.IndexOf(address), Is.LessThan(instructions.IndexOf(copy)));
        }
        var subtract = instructions.Single(i => i.Address == 12 && i.Destination is Register { Name: "X0" });
        Assert.That(subtract.OpCode, Is.EqualTo(OpCode.Subtract));
        Assert.That(subtract.IntegerArithmeticWidth, Is.EqualTo(64));
        Assert.That(((Register)subtract.Operands[1]).Name, Is.EqualTo("X8"));
    }

    [TestCase(0x110003E8U, true, false)]  // ADD W8,WSP,#0
    [TestCase(0x510003E8U, true, false)]  // SUB W8,WSP,#0
    [TestCase(0x110083E8U, true, false)]  // ADD W8,WSP,#32
    [TestCase(0x510083E8U, true, false)]  // SUB W8,WSP,#32
    [TestCase(0xB10003E8U, false, true)]  // ADDS X8,SP,#0
    [TestCase(0xF10003E8U, false, true)]  // SUBS X8,SP,#0
    [TestCase(0xB10083E8U, false, true)]  // ADDS X8,SP,#32
    [TestCase(0xF10083E8U, false, true)]  // SUBS X8,SP,#32
    public void WordAndFlagSettingSpReadsDoNotAcquireFullWidthCopyEvidence(uint encoding, bool word, bool setsFlags)
    {
        var lifted = Lift(encoding);
        var result = lifted.Single(i => i.Destination is Register { Name: "X8" });
        Assert.That(result.IntegerMoveWidth, Is.Zero);
        Assert.That(result.OpCode, Is.AnyOf(OpCode.Add, OpCode.Subtract, OpCode.Convert));
        if (result.OpCode == OpCode.Convert)
            Assert.That(((TypeAnalysisContext)result.Operands[1]).FullName, Is.EqualTo("System.UInt32"));
        else
            Assert.That(result.IntegerArithmeticWidth, Is.EqualTo(word ? 32 : 64));
        Assert.That(lifted.Any(WritesSp), Is.False);
        foreach (var flag in new[] { "N", "Z", "C", "V" })
            Assert.That(lifted.Any(i => i.Destination is Register r && r.Name == flag), Is.EqualTo(setsFlags));
    }

    [TestCase(0x8B0903E0U)] // ADD X0,XZR,X9 (shifted register)
    [TestCase(0x8B09027FU)] // ADD XZR,X19,X9 (shifted register)
    [TestCase(0xAA1F03E0U)] // MOV X0,XZR (ORR alias)
    [TestCase(0xAA1303FFU)] // MOV XZR,X19 (ORR alias)
    public void ShiftedRegisterAndOrrAliasesKeepRegister31AsZero(uint encoding)
    {
        var lifted = Lift(encoding);
        Assert.That(lifted.Any(WritesSp), Is.False);
        Assert.That(lifted.Any(ReadsStackAddress), Is.False);
        if (encoding is 0x8B0903E0U or 0xAA1F03E0U)
        {
            var result = lifted.Single(i => i.Destination is Register { Name: "X0" });
            Assert.That(result.Operands[1], Is.TypeOf<Immediate>());
            Assert.That(((Immediate)result.Operands[1]).Value, Is.Zero);
        }
    }

    [TestCase(0xB10007E0U)] // ADDS X0,SP,#1
    [TestCase(0xB10007FFU)] // CMN SP,#1
    [TestCase(0xF10007FFU)] // CMP SP,#1
    [TestCase(0xAB2963FFU)] // CMN SP,X9,UXTX
    [TestCase(0xEB2963FFU)] // CMP SP,X9,UXTX
    public void FlagSettingOperationsReadSpButNeverWriteIt(uint encoding)
    {
        var lifted = Lift(encoding);
        Assert.That(lifted.Any(ReadsStackAddress), Is.True);
        Assert.That(lifted.Any(WritesSp), Is.False);
        foreach (var flag in new[] { "N", "Z", "C", "V" })
            Assert.That(lifted.Any(i => i.Destination is Register r && r.Name == flag), Is.True);
    }

    [TestCase(0x1100027FU)] // ADD WSP,W19,#0
    [TestCase(0x510043FFU)] // SUB WSP,WSP,#16
    [TestCase(0x0B29427FU)] // ADD WSP,W19,W9,UXTW
    public void WspWritesCarryAnExplicitUnsignedWordProjection(uint encoding)
    {
        var lifted = Lift(encoding);
        var write = lifted.Single(WritesSp);
        Assert.That(write.OpCode, Is.EqualTo(OpCode.Convert));
        Assert.That(((TypeAnalysisContext)write.Operands[1]).FullName, Is.EqualTo("System.UInt32"));
        Assert.That(lifted.Any(i => i.OpCode == OpCode.ShiftStack), Is.False);
        Assert.That(lifted.Where(i => i.OpCode is OpCode.Add or OpCode.Subtract)
            .All(i => i.IntegerArithmeticWidth == 32), Is.True);
    }

    [TestCase(0xD100C3FFU, -48L)] // SUB SP,SP,#48
    [TestCase(0x9100C3FFU, 48L)]  // ADD SP,SP,#48
    [TestCase(0x910003FFU, 0L)]   // ADD SP,SP,#0, including a decoder MOV alias
    public void PointerWidthStaticAdjustmentsKeepTheirExistingShiftStackRepresentation(uint encoding, long delta)
    {
        var shift = Lift(encoding).Single();
        Assert.That(shift.OpCode, Is.EqualTo(OpCode.ShiftStack));
        Assert.That(((Immediate)shift.Operands[0]).Value, Is.EqualTo(delta));
    }

    [Test]
    public void ConsecutiveDynamicAllocationsRetainEverySpWriteAndSubsequentRead()
    {
        // The two allocation prefixes from the shared-generic PromiseHelpers body.
        var lifted = Lift(0xCB090153U, 0x9100027FU, 0x910003EAU, 0xCB090154U, 0x9100029FU);
        Assert.That(lifted.Count(WritesSp), Is.EqualTo(2));
        var stackRead = lifted.Single(ReadsStackAddress);
        Assert.That(stackRead.Address, Is.EqualTo(8UL));
        Assert.That(lifted.Where(WritesSp).Select(i => ((Register)i.Operands[1]).Name), Is.EqualTo(new[] { "X19", "X20" }));
    }

    [TestCase(0x9100027FU, true)]  // ADD SP,X19,#0: dynamic allocation commit
    [TestCase(0x910003BFU, true)]  // ADD SP,X29,#0: restoring a callee frame pointer also writes caller SP if inlined
    [TestCase(0x8B2963FFU, true)]  // ADD SP,SP,X9,UXTX
    [TestCase(0xCB29627FU, true)]  // SUB SP,X19,X9,UXTX
    [TestCase(0x1100027FU, true)]  // ADD WSP,W19,#0
    [TestCase(0x510043FFU, true)]  // SUB WSP,WSP,#16 truncates even its original pointer
    [TestCase(0xD100C3FFU, false)] // SUB SP,SP,#48: existing static prologue handling
    [TestCase(0x9100C3FFU, false)] // ADD SP,SP,#48: existing static epilogue handling
    [TestCase(0x910003EAU, false)] // ADD X10,SP,#0 only reads the callee SP
    [TestCase(0x8B09027FU, false)] // ADD XZR,X19,X9: shifted-register destination is ZR
    [TestCase(0xAB2963FFU, false)] // CMN SP,X9,UXTX: flags discard the destination
    [TestCase(0xAA1303FFU, false)] // MOV XZR,X19: ORR alias must not be mistaken for SP
    public void OutlinedFrameStrippingRejectsRealRegisterSpWritesButNotZeroRegisterAliases(uint encoding, bool expected)
    {
        var (method, native) = Decode(encoding);
        Assert.That(NewArmV8InstructionSet.HasUnmodeledInlineStackPointerWrite(native.Single(), method), Is.EqualTo(expected));
    }
}
