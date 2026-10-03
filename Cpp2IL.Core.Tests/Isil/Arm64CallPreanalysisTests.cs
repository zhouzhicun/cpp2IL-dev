using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;
using System.Reflection;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Isil;

public class Arm64CallPreanalysisTests
{
    [Test]
    public void NativeAllocatorRelationSurvivesLiftingBeforeItsArgumentHasAType()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var address = app.GetOrCreateKeyFunctionAddresses().il2cpp_array_new_specific;
        Assert.That(address, Is.GreaterThan(0UL));
        var body = Disassembler.Disassemble(BitConverter.GetBytes(0x94000040U), address - 0x100).ToList();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "Allocation", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var evidence = Arm64CallPreanalysis.For(app, body, method).Calls[body[0].Address];
        Assert.That(evidence.ResultIsArrayClassArgument, Is.True);
        List<Instruction> lifted = [];
        new NewArmV8InstructionSet().ConvertInstructionStatement(body[0], body, 0, lifted, [], method);
        var call = lifted.Single(i => i.IsCall);
        Assert.That(call.ResultIsArrayClassArgument, Is.True);
        var array = new SzArrayTypeAnalysisContext(app.SystemTypes.SystemStringType);
        var result = new LocalVariable("result", new Register(null, "X0_v1"));
        var klass = new LocalVariable("klass", new Register(null, "X0"), new RuntimeClassTypeAnalysisContext(array, app.Assemblies.First()));
        call.SetOperands(new Immediate(unchecked((long)address)), result, klass, new Immediate(2));
        Assert.That(NativeArrayAllocation.ResultType(call), Is.SameAs(array));
        call.OpCode = OpCode.Move;
        Assert.That(call.ResultIsArrayClassArgument, Is.False);
    }
    private static List<Arm64Instruction> Decode(params uint[] words) => Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(), 0x1000).ToList();
    private static Dictionary<ulong, Arm64CallPreanalysis.Target> Targets(params uint[] words) =>
        Arm64CallPreanalysis.FindTargets(Decode(words), a => a == 0x1080 ? "memset" : null, a => a == 0x1080 ? "memcpy" : null);

    [Test] public void ResolvesScheduledPageAddAndIndirectCall()
    {
        var result = Targets(0x90000010, 0xD503201F, 0x91020210, 0xD63F0200);
        Assert.That(result[0x100C].Address, Is.EqualTo(0x1080));
        Assert.That(result[0x100C].ImportName, Is.EqualTo("memset"));
    }
    [Test] public void ResolvesGotLoadWithoutInventingRuntimeFunctionAddress()
    {
        var result = Targets(0x90000010, 0xF9404211, 0xD63F0220);
        Assert.That(result[0x1008].ImportName, Is.EqualTo("memcpy"));
        Assert.That(result[0x1008].Address, Is.Null);
    }
    [TestCase(0x2A0003F0U)] // MOV W16,W0 kills X16
    [TestCase(0xA94043E0U)] // LDP X0,X16,[SP] kills its second destination
    [TestCase(0x94000001U)] // BL clobbers address facts
    public void RejectsClobberedAddress(uint overwrite) => Assert.That(Targets(0x90000010, 0x91020210, overwrite, 0xD63F0200).ContainsKey(0x100C), Is.False);

    [Test] public void DoesNotCarryAddressIntoJoin() => Assert.That(Targets(0xB4000060, 0x90000010, 0x91020210, 0xD63F0200).ContainsKey(0x100C), Is.False);

    [Test] public void PltRequiresBranchToTheLoadedRegister()
    {
        Assert.That(Arm64ImportResolver.GotSlot(Decode(0x90000010, 0xF9404211, 0x91020210, 0xD61F0220)), Is.EqualTo(0x1080));
        Assert.That(Arm64ImportResolver.GotSlot(Decode(0x90000010, 0xF9404211, 0x91020210, 0xD61F0200)), Is.Null);
        Assert.That(Arm64ImportResolver.GotSlot(Decode(0x90000010, 0xF9404211, 0xD61F0220)), Is.EqualTo(0x1080));
    }
    [Test] public void PairArgumentRequiresBothLanesAndUnchangedStorage()
    {
        var pair = Arm64AggregateArgument.FindLoad(Decode(0xA9408660, 0xF9400362, 0x94000001), 2, Arm64Register.X0);
        Assert.That(pair.HasValue, Is.True);
        Assert.That(pair!.Value.MemOffset, Is.EqualTo(8));
    }
    [TestCase(0xAA0303E1U)] // MOV X1,X3: high lane overwritten
    [TestCase(0xAA0303F3U)] // MOV X19,X3: base overwritten
    [TestCase(0xF9000263U)] // STR X3,[X19]: memory overwritten
    [TestCase(0x94000001U)] // intervening call
    public void PairArgumentRejectsInterference(uint middle) => Assert.That(Arm64AggregateArgument.FindLoad(Decode(0xA9408660, middle, 0x94000001), 2, Arm64Register.X0), Is.Null);

    [Test] public void PairArgumentRejectsAlternateEntryBetweenLoadAndCall() => Assert.That(Arm64AggregateArgument.FindLoad(Decode(0xB4000060, 0xA9408660, 0xD503201F, 0x94000001), 3, Arm64Register.X0), Is.Null);
    [TestCase(0xF9400020U, 8)] // LDR X0,[X1]
    [TestCase(0xB9400020U, 4)] // LDR W0,[X1]
    [TestCase(0x39400020U, 1)] // LDRB
    [TestCase(0x79400020U, 2)] // LDRH
    [TestCase(0xB9800020U, 4)] // LDRSW extends four bytes into X0
    [TestCase(0xA9400820U, 8)] // LDP: width of each lane
    [TestCase(0x3DC00020U, 8)] // Q load is split into two eight-byte ISIL moves
    public void NativeAccessWidthIsIndependentOfManagedType(uint word, int width) => Assert.That(Arm64MemoryAccessWidth.Of(Decode(word)[0]), Is.EqualTo(width));

}
