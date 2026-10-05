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

[NonParallelizable]
public class Arm64SymbolicStackParameterTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase(8, false, 0)]
    [TestCase(8, true, 3)]
    [TestCase(9, false, 3)]
    [TestCase(9, true, 0)]
    public void EntrySpAnchorDoesNotDefineAnIncomingStackParameter(int ordinal, bool reference, int repeatedPasses)
    {
        var types = _app.SystemTypes;
        var parameterType = reference ? types.SystemStringType : types.SystemInt64Type;
        var parameters = Enumerable.Repeat<TypeAnalysisContext>(types.SystemUInt64Type, ordinal + 1).ToArray();
        parameters[ordinal] = parameterType;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent",
            "SymbolicStackParameter" + Guid.NewGuid().ToString("N"), types.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", parameterType, MethodAttributes.Public | MethodAttributes.Static, parameters);
        var lifter = new NewArmV8InstructionSet();
        method.ParameterOperands = lifter.GetParameterOperandsFromMethod(method);
        Assert.That(method.ParameterOperands[ordinal], Is.TypeOf<StackOffset>());
        Assert.That(((StackOffset)method.ParameterOperands[ordinal]).Offset, Is.EqualTo((ordinal - 8) * 8));

        // Capture the incoming ninth/tenth parameter before any native address-taking.
        // The later runtime subtraction makes entry-SP's address opaque to FPD, but
        // the synthetic entry anchor still cannot overwrite the earlier parameter load.
        uint[] words =
        [
            0xF94003E0U | (uint)(ordinal - 8) << 10, // LDR X0,[SP,#0 or #8]
            0x910003EAU,                           // ADD X10,SP,#0
            0xCB01014BU,                           // SUB X11,X10,X1
            0x9100017FU,                           // ADD SP,X11,#0
            0x9100015FU,                           // ADD SP,X10,#0
            0xD65F03C0U                            // RET
        ];
        var bytes = words.SelectMany(BitConverter.GetBytes).ToArray();
        method.RawBytes = new BinarySlice(bytes); method.AnalysisWarnings = [];
        var native = Disassembler.Disassemble(bytes, 0).ToList();
        List<Instruction> lifted = [];
        for (var index = 0; index < native.Count; index++)
            lifter.ConvertInstructionStatement(native[index], native, index, lifted, [], method);
        var parameterRead = lifted.Single(i => i.Address == 0 && i.MemoryAccessSize == 8);
        method.ControlFlowGraph = new(lifted);
        StackAnalyzer.Analyze(method);
        var anchor = method.GetExtraData<Instruction>(Arm64SymbolicStackFlow.EntryAnchorKey);
        Assert.That(anchor, Is.Not.Null);

        for (var pass = 0; pass <= repeatedPasses; pass++)
        {
            FramePointerDereference.Run(method);
            Assert.That(method.GetExtraData<HashSet<Instruction>>(FramePointerDereference.NonClobberingTakesKey),
                Does.Contain(anchor), "Recomputing FPD facts must retain the synthetic anchor's non-writing identity.");
            Assert.That(method.GetExtraData<HashSet<long>>(FramePointerDereference.OpaqueFrameAddressesKey),
                Does.Contain(0L), "The fixture must include an actual opaque use of entry SP.");
            if (pass < repeatedPasses) StackAnalyzer.Analyze(method);
        }
        Assert.That(method.GetExtraData<Instruction>(Arm64SymbolicStackFlow.EntryAnchorKey), Is.SameAs(anchor));
        Assert.That(method.ControlFlowGraph.Instructions.Count(i => ReferenceEquals(i, anchor)), Is.EqualTo(1));
        Assert.That(((Register)method.ParameterOperands[ordinal]).Name, Is.EqualTo(ordinal == 8 ? "stack_0" : "stack_8"));

        method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method);
        Assert.That(((Register)parameterRead.Operands[1]).Version, Is.EqualTo(-1),
            "The first stack read must observe the method-entry parameter, not a synthetic anchor definition.");
        LocalVariables.CreateAll(method);
        var parameter = method.ParameterLocals.Single(p => p.ParameterIndex == ordinal);
        Assert.That(parameterRead.Operands[1], Is.SameAs(parameter));
        Assert.That(parameter.Register.Version, Is.EqualTo(-1));
        LocalVariables.ResolveTypesAndFields(method);
        Assert.That(parameter.Type, Is.SameAs(parameterType));
        Assert.That(parameterRead.Operands[1], Is.SameAs(parameter));
    }
}
