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
namespace Cpp2IL.Core.Tests.Analysis;

public class CallResultRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    [TestCase(0xD63F0120U)] [TestCase(0xD61F0120U)]
    public void UnknownIndirectCallAndTailCallDefineFreshFpValuesBeforeSsa(uint encoding)
    {
        var method = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Caller", _app.SystemTypes.SystemSingleType, MethodAttributes.Static, []);
        var native = Disassembler.Disassemble(BitConverter.GetBytes(encoding), 0x8000).Single();
        List<Instruction> lifted = [];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native, [native], 0, lifted, [], method);
        var call = lifted.Single(i => i.OpCode == OpCode.IndirectCall);
        var reads = lifted.Where(i => i.OpCode == OpCode.ReadCallResult && i.NativeMemoryLane == null).ToArray();
        Assert.That(reads.Length, Is.EqualTo(4));
        Assert.That(reads.Select(i => ((Register)i.Operands[0]).Name), Is.EqualTo(new[] { "V0", "V1", "V2", "V3" }));
        Assert.That(reads.All(i => ReferenceEquals(i.Operands[1], call) && i.SourcesAndConstants.Count == 0), Is.True);
        Assert.That(lifted.Count(i => i.OpCode == OpCode.ReadCallResult && i.NativeMemoryLane is { Offset: 0 }), Is.EqualTo(4));
        Assert.That(lifted.Count(i => i.OpCode == OpCode.ReadCallResult && i.NativeMemoryLane is { Offset: 8 }), Is.EqualTo(4));
        var old = new Instruction(-1, OpCode.Move, new Register(null, "V0"), new FloatLiteral(123));
        var use = new Instruction(100, OpCode.Move, new Register(null, "V8"), new Register(null, "V0"));
        var cfg = new ISILControlFlowGraph([old, .. lifted.Where(i => i.OpCode != OpCode.Return), use, new(101, OpCode.Return, new Register(null, "V8"))]);
        SsaForm.Build(cfg, new DominatorInfo(cfg));
        Assert.That(((Register)use.Operands[1]).Version, Is.EqualTo(((Register)reads[0].Operands[0]).Version));
        Assert.That(((Register)use.Operands[1]).Version, Is.Not.EqualTo(((Register)old.Operands[0]).Version));
    }
    [TestCase("System.Single", 0, true)] [TestCase("System.Double", 0, true)]
    [TestCase("System.Single", 1, false)] [TestCase("System.Int32", 0, false)] [TestCase("System.Void", 0, false)]
    public void ScalarPrototypeResolvesOnlyItsActualReturnLane(string typeName, int index, bool expected)
    {
        var type = _app.AllTypes.First(t => t.FullName == typeName);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Calls", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Caller", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var target = owner.InjectMethodContext("Callee", type, MethodAttributes.Static);
        var result = new LocalVariable("result", new Register(null, "X0")); var lane = new LocalVariable("lane", new Register(null, "V" + index));
        var call = new Instruction(0, OpCode.Call, target, result);
        var read = new Instruction(1, OpCode.ReadCallResult, lane, call, new Immediate(index));
        method.ControlFlowGraph = new ISILControlFlowGraph([call, read, new(2, OpCode.Return)]);
        Assert.That(CallResultRecovery.Run(method), Is.EqualTo(expected));
        if (expected) { Assert.That(read.OpCode, Is.EqualTo(OpCode.Move)); Assert.That(lane.Type, Is.SameAs(type)); }
        else Assert.That(read.OpCode, Is.EqualTo(OpCode.ReadCallResult), "an unresolved result must not inherit the previous register value");
    }
}
