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

public class NativeLoopPartitionTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [Test, Combinatorial]
    public void NativeInternalBackEdgesRetainEntryValues([Values] bool wide, [Values] bool signedReturn, [Values] bool explicitPreheader)
    {
        var types = _app.SystemTypes;
        var input = wide ? types.SystemUInt64Type : types.SystemUInt32Type;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "NativeLoop" + Guid.NewGuid().ToString("N"),
            types.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", signedReturn ? types.SystemInt32Type : types.SystemUInt64Type,
            MethodAttributes.Public | MethodAttributes.Static, input, types.SystemInt32Type, input);
        // mov w/x8,w/x0; mov w9,wzr; [b loop]; loop: add w/x10,w/x8,w/x2;
        // eor w/x8,w/x10,w/x2; add w9,w9,#1; cmp w9,w1; b.lo loop; mov x0,x8; ret.
        // A zero-based increasing counter stays bounded even on the baseline with
        // duplicate entry edges and undefined (zero-initialized) phi inputs.
        uint width = wide ? 0x80000000U : 0;
        List<uint> codes = [0x2a0003e8U | width, 0x2a1f03e9U];
        if (explicitPreheader) codes.Add(0x14000001U);
        codes.AddRange([0x0b02010aU | width, 0x4a020148U | width, 0x11000529U, 0x6b01013fU, 0x54ffff83U, 0xaa0803e0U, 0xd65f03c0U]);
        // Injected methods start at address zero; supply the matching extent so an
        // internal B is classified as a branch, rather than an external tail call.
        var bytesOfCode = codes.SelectMany(BitConverter.GetBytes).ToArray();
        method.RawBytes = new BinarySlice(bytesOfCode);
        var native = Disassembler.Disassemble(bytesOfCode, method.UnderlyingPointer).ToList();
        Assert.That(native.Select(i => i.Mnemonic.ToString()), Is.EqualTo(explicitPreheader
            ? new[] { "MOV", "MOV", "B", "ADD", "EOR", "ADD", "CMP", "B", "MOV", "RET" }
            : new[] { "MOV", "MOV", "ADD", "EOR", "ADD", "CMP", "B", "MOV", "RET" }));
        var body = new List<Instruction>();
        var addresses = new List<ulong>();
        var converter = new NewArmV8InstructionSet();
        for (var i = 0; i < native.Count; i++)
            converter.ConvertInstructionStatement(native[i], native, i, body, addresses, method);
        foreach (var instruction in body.Where(i => i.OpCode is OpCode.Jump or OpCode.ConditionalJump))
        {
            var target = addresses.IndexOf(((Immediate)instruction.Operands[0]).UnsignedValue);
            Assert.That(target, Is.GreaterThanOrEqualTo(0));
            instruction.SetOperand(0, body[target]);
        }
        Assert.That(body.Any(i => i.OpCode is OpCode.Invalid or OpCode.NotImplemented or OpCode.Call or OpCode.CallVoid), Is.False);
        method.ParameterOperands = [new Register(null, "X0"), new Register(null, "X1"), new Register(null, "X2")];
        method.AnalysisWarnings = [];
        method.ControlFlowGraph = new(body);
        method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method);
        LocalVariables.CreateAll(method);
        var settled = false;
        for (var round = 0; round < 32; round++)
            if (!Cpp2IL.Core.Analysis.Inference.TypeInference.RunOnce(method)) { settled = true; break; }
        Assert.That(settled, Is.True);
        LocalVariables.ResolveTypesAndFields(method);
        for (var round = 0; round < 3; round++) { SsaSimplifier.Run(method); ConstantFolder.Run(method); DeadCodeEliminator.Run(method); }
        SsaForm.Remove(method);
        CopyCoalescer.Run(method);
        LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var random = new Random(397);
        var bytes = new byte[8];
        ulong[] edges = [0, 1, 0x7fffffff, 0x80000000, uint.MaxValue, 0x7fffffffffffffff, 0x8000000000000000, ulong.MaxValue];
        for (var trial = 0; trial < 2000; trial++)
        {
            random.NextBytes(bytes); var seed = trial < edges.Length ? edges[trial] : BitConverter.ToUInt64(bytes);
            random.NextBytes(bytes); var mask = trial < edges.Length ? edges[^(trial + 1)] : BitConverter.ToUInt64(bytes);
            if (!wide) { seed = (uint)seed; mask = (uint)mask; }
            var count = trial % 31 + 1;
            var expected = seed;
            for (var iteration = 0; iteration < count; iteration++)
            {
                expected = unchecked(expected + mask) ^ mask;
                if (!wide) expected = (uint)expected;
            }
            object answer = signedReturn ? (object)unchecked((int)expected) : expected;
            Assert.That(run.Invoke(null, [wide ? (object)seed : (uint)seed, count, wide ? (object)mask : (uint)mask]), Is.EqualTo(answer),
                $"wide={wide}, signedReturn={signedReturn}, explicitPreheader={explicitPreheader}, trial={trial}, seed={seed:X}, mask={mask:X}, count={count}");
        }
    }
}
