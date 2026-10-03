using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Idioms;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;
using OpCode = Cpp2IL.Core.ISIL.OpCode;

namespace Cpp2IL.Core.Tests.Analysis;

public class PackedFloatSnapshotTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private sealed record Flow(MethodAnalysisContext Method, MethodAnalysisContext Mutate, Instruction[] Reads);

    private Flow Build(int lane, bool unsupportedConsumer = false, bool scalarCopy = false, bool hoisted = false, bool highBroadcast = false, bool fieldLoads = false, bool spillReload = false, bool reverseSpill = false, bool negate = false, bool scalarInputSpill = false)
    {
        var t = _app.SystemTypes; var assembly = _app.Assemblies.First();
        var helpers = assembly.GetTypeByFullName(IlGenerator.HelpersFullName)
            ?? assembly.InjectType("Cpp2ILInjected", "Cpp2ILHelpers", t.SystemObjectType, TypeAttributes.Public);
        foreach (var (name, arity) in SimdHelperCatalog.Helpers)
            if (helpers.Methods.All(m => m.Name != name))
                helpers.Methods.Add(new InjectedMethodAnalysisContext(helpers, name, t.SystemObjectType, MethodAttributes.Static,
                    Enumerable.Repeat(t.SystemObjectType, arity).ToArray()));
        var owner = new InjectedTypeAnalysisContext(assembly, "Independent", "Triplet" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        foreach (var name in new[] { "x", "y", "z" }) owner.InjectFieldContext(name, t.SystemSingleType, FieldAttributes.Public);
        var vector = new GenericInstanceTypeAnalysisContext(owner, []);
        var array = new SzArrayTypeAnalysisContext(vector);
        var method = owner.InjectMethodContext("Run", t.SystemSingleType, MethodAttributes.Public | MethodAttributes.Static,
            array, array, t.SystemInt64Type, t.SystemSingleType);
        var mutate = owner.InjectMethodContext("Mutate", t.SystemVoidType, MethodAttributes.Static, array, t.SystemInt64Type);
        var parameters = method.Parameters.Select((p, i) => new LocalVariable(p.ParameterName, new Register(null, "P" + i), p.ParameterType) { ParameterIndex = i }).ToArray();
        var scaled = new LocalVariable("scaled", new Register(null, "SCALE"), t.SystemInt64Type);
        List<Instruction> body = [new(0, OpCode.Multiply, scaled, parameters[2], new Immediate(12)) { IntegerArithmeticWidth = 64 }];
        method.Locals = [.. parameters, scaled]; method.ParameterLocals = [.. parameters]; method.AnalysisWarnings = [];
        var values = new Dictionary<string, IOperand> { ["X11"] = parameters[0], ["X9"] = parameters[1], ["V0"] = parameters[3], ["X8"] = new Immediate(0x3C8EFA35) };
        var reads = new List<Instruction>();
        var frame = new Dictionary<long, LocalVariable>();
        // Actual instruction words at E2586C..E25904, verified against the IDA database.
        List<uint> words = [0xFD401165, 0xFD401126, 0x0E040401, 0x0EA5D4C6, 0x2E26DC21, 0x0E21D4AE,
            0x0F8091C1, 0x0E040D00, 0x2E20DC20, 0x5E0C0401];
        if (scalarCopy) words.Insert(words.Count - 1, 0x1E204000); // FMOV S0,S0 clears the high word.
        if (spillReload) words.InsertRange(words.Count - 1, [0x3D8003E0U, 0x3DC003E0U]); // STR Q0,[SP]; LDR Q0,[SP].
        if (reverseSpill) words.Insert(words.Count - 3, 0x0EA00800U); // REV64 V0.2S,V0.2S before STR Q0.
        if (highBroadcast) words[6] = 0x0FA591C1; // FMUL V1.2S,V14.2S,V5.S[1].
        if (negate) words.Insert(words.Count - 1, 0x2EA0F800); // FNEG V0.2S,V0.2S.
        if (scalarInputSpill) words.InsertRange(0, [0x1E204000U, 0x3D8003E0U, 0x3DC003E0U]);
        var raw = new byte[0x1000 + words.Count * 4];
        words.SelectMany(BitConverter.GetBytes).ToArray().CopyTo(raw, 0x1000); method.RawBytes = new BinarySlice(raw);
        for (var n = 0; n < words.Count; n++)
        {
            var native = Disassembler.Disassemble(BitConverter.GetBytes(words[n]), 0x1000UL + (ulong)n * 4, new Disassembler.Options(true, true, false)).ToList();
            var lifted = new List<Instruction>();
            new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, lifted, [], method);
            foreach (var instruction in lifted)
            {
                var destination = instruction.Destination is Register register ? (Register?)register : null;
                for (var i = 0; i < instruction.Operands.Count; i++)
                {
                    var op = instruction.Operands[i];
                    if (destination != null && i == (instruction.IsCall ? 1 : 0)) continue;
                    if (op is Register r)
                    {
                        if (!values.TryGetValue(r.Name, out var value))
                            values[r.Name] = value = new LocalVariable("undefined" + r.Name, r, t.SystemSingleType);
                        instruction.SetOperand(i, value);
                    }
                    else if (op is StackOffset stack)
                    {
                        if (!frame.TryGetValue(stack.Offset, out var slot))
                        {
                            slot = new LocalVariable("frame" + stack.Offset, new Register(null, "FRAME_" + stack.Offset));
                            frame.Add(stack.Offset, slot); method.Locals.Add(slot);
                        }
                        instruction.SetOperand(i, slot);
                    }
                    else if (op is MemoryOperand { Base: Register b } memory)
                    {
                        if (b.Name == "rsp")
                        {
                            if (!frame.TryGetValue(memory.Addend, out var slot))
                            {
                                slot = new LocalVariable("frame" + memory.Addend, new Register(null, "FRAME_" + memory.Addend));
                                frame.Add(memory.Addend, slot); method.Locals.Add(slot);
                            }
                            instruction.SetOperand(i, slot);
                        }
                        else if (fieldLoads)
                        {
                            var ownerLocal = new LocalVariable("element" + method.Locals.Count, new Register(null, "ELEMENT" + method.Locals.Count), new ByRefTypeAnalysisContext(vector));
                            method.Locals.Add(ownerLocal);
                            body.Add(new(body.Count, OpCode.Move, ownerLocal, new AddressOf(new ArrayAccess((LocalVariable)values[b.Name], parameters[2]))));
                            var first = Arm64HfaLayout.Get(vector)![0].Path[0];
                            instruction.SetOperand(i, new FieldReference(first.Field, ownerLocal, (int)first.Offset));
                        }
                        else if (hoisted)
                        {
                            var pointer = new LocalVariable("pointer" + method.Locals.Count, new Register(null, "PTR" + method.Locals.Count));
                            method.Locals.Add(pointer);
                            body.Add(new(body.Count, OpCode.Add, pointer, values[b.Name], scaled) { IntegerArithmeticWidth = 64 });
                            instruction.SetOperand(i, new MemoryOperand(pointer, addend: memory.Addend));
                        }
                        else instruction.SetOperand(i, new MemoryOperand(values[b.Name], scaled, memory.Addend, 1));
                    }
                }
                if (destination != null)
                {
                    var result = new LocalVariable("v" + method.Locals.Count, destination.Value);
                    instruction.SetOperand(instruction.IsCall ? 1 : 0, result);
                    values[destination.Value.Name] = result; method.Locals.Add(result);
                }
                instruction.Index = body.Count; body.Add(instruction);
                if (instruction.MemoryAccessSize == 8) reads.Add(instruction);
            }
            if (n == (scalarInputSpill ? 4 : 1)) body.Add(new(body.Count, OpCode.CallVoid, mutate, parameters[0], parameters[2]));
        }
        if (unsupportedConsumer)
        {
            var consume = owner.InjectMethodContext("Opaque", t.SystemVoidType, MethodAttributes.Static, t.SystemObjectType);
            body.Add(new(body.Count, OpCode.CallVoid, consume, reads[0].Destination!));
        }
        var returned = values[lane == 0 ? "V0" : "V1"];
        Assert.That(body.Any(i => i.IsCall && i.Operands[0] is MethodAnalysisContext { Name: "SimdEXTRACTS2" }), Is.True,
            string.Join("\n", body.Select(i => i.ToString())));
        // Overwrite the physical parent after DUP. The return must keep the extracted old lane.
        body.Add(new(body.Count, OpCode.Move, new LocalVariable("overwritten", new Register(null, "V0"), t.SystemSingleType), new FloatLiteral(99)));
        body.Add(new(body.Count, OpCode.Return, returned));
        method.ControlFlowGraph = new(body);
        return new(method, mutate, reads.ToArray());
    }

    [TestCase(0, 0.017453292f)] [TestCase(1, 0.034906585f)]
    public void NativeTwoLaneArithmeticSurvivesQuadSpillAndReload(int lane, float expected)
    {
        var f = Build(lane, spillReload: true);
        SsaSimplifier.Run(f.Method); DeadCodeEliminator.Run(f.Method);
        Assert.That(PackedFloatSnapshotRecovery.Run(f.Method), Is.True,
            string.Join("\n", f.Method.ControlFlowGraph!.Instructions.Select(i => $"{i} mem={i.MemoryAccessSize} lane={i.NativeMemoryLane}")));
        Execute(f, expected);
    }

    [TestCase("width")] [TestCase("ordered")] [TestCase("scalar-move")]
    public void PartialOrOrderedPackedCopiesRemainNative(string boundary)
    {
        var f = Build(1, spillReload: true);
        var copy = f.Method.ControlFlowGraph!.Instructions.First(i => i.NativeMemoryLane is { Offset: 0 }
            && i.Operands is [LocalVariable, LocalVariable]);
        var operands = copy.Operands.ToArray();
        if (boundary == "width")
        { copy.MemoryAccessSize = 4; copy.NativeMemoryAccess = new(4, 32, false, false, false); }
        if (boundary == "ordered") copy.NativeMemoryAccess = new(8, 64, false, false, true);
        if (boundary == "scalar-move") copy.FloatingMoveWidth = 32;
        PackedFloatSnapshotRecovery.Run(f.Method);
        Assert.That(copy.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(copy.Operands, Is.EqualTo(operands), "a partial or ordered transfer cannot be rewritten as a complete two-float copy");
        Assert.That(copy.NativeMemoryLane, Is.Not.Null);
    }

    [TestCase(0, 0.034906585f)] [TestCase(1, 0.017453292f)]
    public void NativeReversedPairSurvivesQuadSpillAndReload(int lane, float expected)
    {
        var f = Build(lane, spillReload: true, reverseSpill: true);
        SsaSimplifier.Run(f.Method); DeadCodeEliminator.Run(f.Method);
        Assert.That(PackedFloatSnapshotRecovery.Run(f.Method), Is.True);
        Execute(f, expected);
    }

    [Test]
    public void ExplicitExtractionAlsoWorksForExistingAggregateLaneAnalysis()
    {
        var f = Build(1);
        var array = (SzArrayTypeAnalysisContext)f.Method.Parameters[0].ParameterType;
        var parent = new LocalVariable("snapshot", new Register(null, "V0"), array.ElementType);
        var extract = f.Method.ControlFlowGraph!.Instructions.Single(i => i.IsCall && i.Operands[0] is MethodAnalysisContext { Name: "SimdEXTRACTS2" });
        extract.SetOperand(2, parent);
        f.Method.ParameterLocals.Add(parent);
        var lane = LaneAlgebra.Lane(extract.Destination!, 0, new MatchContext(f.Method), f.Method.ControlFlowGraph.Instructions.Last());
        Assert.That(lane, Is.TypeOf<MemberLane>());
        Assert.That(((MemberLane)lane!).Owner, Is.SameAs(parent));
        Assert.That(((MemberLane)lane).ByteOffset, Is.EqualTo(4));
    }

    [Test]
    public void NativeEightByteValueReadIsNeverReinterpretedAsElementAddress()
    {
        var f = Build(1, true); ArrayRecovery.Run(f.Method);
        Assert.That(f.Reads.Any(i => i.Operands.Count > 1 && i.Operands[1] is AddressOf), Is.False);
    }

    [Test]
    public void TruncatedHoistedPointerDoesNotBecomeTheOriginalArray()
    {
        var f = Build(1, hoisted: true);
        var read = f.Reads[0]; var block = f.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(read));
        var raw = (MemoryOperand)read.Operands[1];
        var truncated = new LocalVariable("truncated", new Register(null, "X12"), _app.SystemTypes.SystemInt32Type);
        f.Method.Locals.Add(truncated);
        block.Instructions.Insert(block.Instructions.IndexOf(read), new(-1, OpCode.Move, truncated, raw.Base!) { IntegerMoveWidth = 32 });
        read.SetOperand(1, new MemoryOperand(truncated, addend: raw.Addend));
        SsaSimplifier.Run(f.Method);
        PackedFloatSnapshotRecovery.Run(f.Method);
        Assert.That(read.MemoryAccessSize, Is.EqualTo(8));
        Assert.That(read.Operands[1], Is.TypeOf<MemoryOperand>());
    }

    [Test]
    public void ScalarUseAtJoinCannotReadAProducerFromOnlyOneArm()
    {
        var f = Build(0);
        var instructions = f.Method.ControlFlowGraph!.Instructions.ToList();
        var returned = instructions.Last();
        instructions.Insert(0, new(-1, OpCode.ConditionalJump, returned, new Immediate(1)));
        f.Method.ControlFlowGraph = new(instructions);
        var producer = instructions.Single(i => ReferenceEquals(i.Destination, returned.Operands[0]));
        PackedFloatSnapshotRecovery.Run(f.Method);
        Assert.That(producer.OpCode, Is.EqualTo(OpCode.Call));
    }

    [Test]
    public void BroadcastParentIsNotAWholeVectorOperandForLegacyIdioms()
    {
        var f = Build(1);
        var context = new MatchContext(f.Method);
        var vector = context.FindType("UnityEngine.Vector2")!;
        Assert.That(vector, Is.Not.Null);
        var helpers = _app.Assemblies.First().GetTypeByFullName(IlGenerator.HelpersFullName)!;
        var a = new LocalVariable("a", new Register(null, "V1"), vector);
        var b = new LocalVariable("b", new Register(null, "V2"), vector);
        var product = new LocalVariable("product", new Register(null, "V0"), vector);
        var result = new LocalVariable("sum", new Register(null, "V3"), _app.SystemTypes.SystemSingleType);
        var mul = new Instruction(0, OpCode.Call, helpers.Methods.Single(m => m.Name == "SimdFMUL2"), product, a, b)
            { NativeSimdOperation = new(2, 32, null, 1) };
        var dot = new Instruction(1, OpCode.Call, helpers.Methods.Single(m => m.Name == "SimdFADDP1"), result, product);
        var owner = f.Method.DeclaringType!;
        var field = new InjectedFieldAnalysisContext("pair", vector, FieldAttributes.Public | FieldAttributes.Static, owner, 0);
        var displayOwner = new LocalVariable("staticOwner", new Register(null, "OWNER"), owner);
        f.Method.ParameterLocals.Add(displayOwner);
        f.Method.ControlFlowGraph = new([new(-1, OpCode.Move, a, new FieldReference(field, displayOwner, 0)),
            new(-1, OpCode.Move, b, new FieldReference(field, displayOwner, 0)), mul, dot, new(2, OpCode.Return, result)]);
        var originalGraph = f.Method.ControlFlowGraph;
        var pairStore = new Instruction(-1, OpCode.Move, new FieldReference(field, displayOwner, 0), product);
        f.Method.ControlFlowGraph = new([.. originalGraph.Instructions.Take(3), pairStore, new(-1, OpCode.Return)]);
        context = new MatchContext(f.Method) { Current = pairStore };
        var pairExpansion = VectorIdioms.All.Single(i => i.Name == "lane-expansion");
        Assert.That(pairExpansion.Pattern.Match(pairStore, context), Is.True);
        var beforePair = f.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(pairExpansion.Rewrite(pairStore, context), Is.False, "Legacy pair expansion must not silently ignore a lane broadcast");
        Assert.That(f.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(beforePair));
        f.Method.ControlFlowGraph = originalGraph;
        context = new MatchContext(f.Method) { Current = dot };
        var idiom = VectorIdioms.All.Single(i => i.Name == "vector-dot");
        Assert.That(idiom.Pattern.Match(dot, context), Is.True);
        Assert.That(idiom.Rewrite(dot, context), Is.False, "sum(a * b.y) is not Dot(a,b)");
        mul.SetOperands(helpers.Methods.Single(m => m.Name == "SimdDUP1"), product, b);
        mul.NativeSimdOperation = new(2, 32, 1, null);
        context = new MatchContext(f.Method);
        Assert.That(VectorIdioms.SplatScalar(product, context), Is.Null, "The parent Vector2 is not the extracted scalar");
    }

    [TestCase("width"), TestCase("ordered"), TestCase("integer"), TestCase("stride"), TestCase("missing_shape"), TestCase("opaque")]
    public void UnprovedPackedRegionDoesNotDiscardItsNativeRead(string boundary)
    {
        var f = Build(1, boundary == "opaque");
        switch (boundary)
        {
            case "width": f.Reads[0].MemoryAccessSize = 4; break;
            case "ordered": f.Reads[0].NativeMemoryAccess = new(8, 64, false, true, true); break;
            case "integer": f.Reads[0].NativeMemoryAccess = new(8, 64, false, false, false); break;
            case "stride": f.Method.ControlFlowGraph!.Instructions.First(i => i.OpCode == OpCode.Multiply).SetOperand(2, new Immediate(16)); break;
            case "missing_shape":
                foreach (var i in f.Method.ControlFlowGraph!.Instructions) i.NativeSimdOperation = null;
                break;
        }
        ArrayRecovery.Run(f.Method);
        Assert.That(f.Reads[0].MemoryAccessSize, Is.EqualTo(boundary == "width" ? 4 : 8));
        Assert.That(f.Reads[0].Operands[1], Is.TypeOf<MemoryOperand>());
    }

    [TestCase(0, -0.017453292f)] [TestCase(1, -0.034906585f)]
    public void VectorNegationPreservesBothCapturedFloatLanes(int lane, float expected)
    {
        var flow = Build(lane, negate: true);
        SsaSimplifier.Run(flow.Method);
        Assert.That(PackedFloatSnapshotRecovery.Run(flow.Method), Is.True);
        ArrayRecovery.Run(flow.Method);
        Execute(flow, expected);
    }

    [TestCase(0, 0.017453292f)] [TestCase(1, 0.034906585f)]
    public void ScalarWriteFollowedByQuadSpillKeepsTheCurrentInput(int lane, float expected)
    {
        var flow = Build(lane, scalarInputSpill: true);
        SsaSimplifier.Run(flow.Method); DeadCodeEliminator.Run(flow.Method);
        Assert.That(PackedFloatSnapshotRecovery.Run(flow.Method), Is.True);
        ArrayRecovery.Run(flow.Method);
        Execute(flow, expected);
    }

    [TestCase(0, 0.017453292f, false)] [TestCase(1, 0.034906585f, false)]
    [TestCase(0, 0.017453292f, true)] [TestCase(1, 0.034906585f, true)]
    [TestCase(1, 0f, false, true)]
    [TestCase(1, 0.034906585f, true, false, true)]
    [TestCase(1, 0.6981317f, false, false, false, true)]
    [TestCase(0, 0.017453292f, true, false, false, false, true)]
    [TestCase(1, 0.034906585f, true, false, false, false, true)]
    public void DecodedInterpolationCapturesBothFloatsBeforeMutationAndRegisterReuse(int lane, float expected, bool crossBlock, bool scalarCopy = false, bool hoisted = false, bool highBroadcast = false, bool fieldLoads = false)
    {
        var f = Build(lane, scalarCopy: scalarCopy, hoisted: hoisted, highBroadcast: highBroadcast, fieldLoads: fieldLoads);
        if (crossBlock)
        {
            var instructions = f.Method.ControlFlowGraph!.Instructions.ToList();
            var mutateAt = instructions.FindIndex(i => i.OpCode == OpCode.CallVoid);
            instructions.Insert(mutateAt, new(-1, OpCode.Jump, instructions[mutateAt]));
            f.Method.ControlFlowGraph = new(instructions);
        }
        SsaSimplifier.Run(f.Method);
        Assert.That(PackedFloatSnapshotRecovery.Run(f.Method), Is.True);
        ArrayRecovery.Run(f.Method);
        var once = f.Method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray();
        ArrayRecovery.Run(f.Method);
        Assert.That(f.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(once));
        Execute(f, expected);
    }

    [TestCase(.25f, .034906585f)]
    [TestCase(.75f, .22252949f)]
    public void PackedValuesFromDifferentPredecessorsKeepTheRequestedLane(float factor, float expected)
    {
        var f = Build(1);
        var body = f.Method.ControlFlowGraph!.Instructions.ToList();
        var read = f.Reads[0]; var original = (LocalVariable)read.Destination!;
        var alternate = new LocalVariable("alternate", new Register(null, "ALTERNATE"));
        var merged = new LocalVariable("merged", new Register(null, "MERGED"));
        var condition = new LocalVariable("condition", new Register(null, "CONDITION"), _app.SystemTypes.SystemBooleanType);
        f.Method.Locals.AddRange([alternate, merged, condition]);
        var memory = (MemoryOperand)read.Operands[1]; memory.Base = f.Method.ParameterLocals[1];
        var otherRead = new Instruction(-1, OpCode.Move, alternate, memory)
            { MemoryAccessSize = 8, NativeMemoryAccess = read.NativeMemoryAccess };
        foreach (var instruction in body.Where(i => i != read))
            for (var i = 0; i < instruction.Operands.Count; i++)
                if (ReferenceEquals(instruction.Operands[i], original)) instruction.SetOperand(i, merged);
        var phi = new Instruction(-1, OpCode.Phi, merged, original, alternate);
        var position = body.IndexOf(read);
        body.RemoveAt(position);
        body.InsertRange(position, [
            new(-1, OpCode.CheckGreater, condition, f.Method.ParameterLocals[3], new FloatLiteral(.5f)),
            new(-1, OpCode.ConditionalJump, otherRead, condition), read, new(-1, OpCode.Jump, phi),
            otherRead, new(-1, OpCode.Jump, phi), phi]);
        f.Method.ControlFlowGraph = new(body);
        var mergeBlock = f.Method.ControlFlowGraph.Blocks.Single(b => b.Instructions.Contains(phi));
        phi.SetOperands(new IOperand[] { merged }.Concat(mergeBlock.Predecessors.Select(b => b.Instructions.Contains(read) ? (IOperand)original : alternate)).ToList());
        Assert.That(PackedFloatSnapshotRecovery.Run(f.Method), Is.True);
        // Only the returned lane needs a phi; the unused lane can now be omitted.
        Assert.That(f.Method.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.Phi), Is.True);
        SsaSimplifier.Run(f.Method);
        SsaForm.Remove(f.Method);
        Execute(f, expected, factor, false);
    }

    [TestCase(0, false, 0.017453292f)]
    [TestCase(1, false, 0.034906585f)]
    [TestCase(0, true, 0.017453292f)]
    [TestCase(1, true, 0.034906585f)]
    [TestCase(0, true, 0.013089969f, true)]
    [TestCase(1, true, 0.026179938f, true)]
    public void IntegerWordConsumerKeepsCapturedFloatBitsAcrossMutation(int lane, bool crossBlock, float expected, bool packedConstant = false)
    {
        var f = Build(1, fieldLoads: true);
        var t = _app.SystemTypes;
        var body = f.Method.ControlFlowGraph!.Instructions.ToList();
        var extract = body.Single(i => i.IsCall && i.Operands[0] is MethodAnalysisContext { Name: "SimdEXTRACTS2" });
        var bits = new LocalVariable("bits", new Register(null, "BITS"), t.SystemUInt32Type);
        var signed = new LocalVariable("signedBits", new Register(null, "SIGNED_BITS"), t.SystemInt32Type);
        f.Method.Locals.AddRange([bits, signed]);
        var at = body.IndexOf(extract);
        if (packedConstant)
        {
            var constant = new LocalVariable("constantPair", new Register(null, "CONSTANT_PAIR"), t.SystemInt64Type);
            var product = new LocalVariable("productPair", new Register(null, "PRODUCT_PAIR"));
            f.Method.Locals.AddRange([constant, product]);
            var multiply = body.First(i => VectorIdioms.SimdName(i) == "SimdFMUL2").Operands[0];
            body.InsertRange(at, [new(-1, OpCode.Move, constant, new Immediate(0x3F4000003F400000L)),
                new(-1, OpCode.Call, multiply, product, extract.Operands[2], constant) { NativeSimdOperation = new(2, 32, null, null) }]);
            at += 2;
            extract.SetOperand(2, product);
        }
        body.Insert(at, new(-1, OpCode.ExtractIntegerWord, bits, t.SystemUInt32Type,
            extract.Operands[2], new Immediate(lane * 4)));
        var destination = extract.Destination!;
        body.Insert(body.IndexOf(extract), new(-1, OpCode.Convert, signed, t.SystemInt32Type, bits));
        extract.OpCode = OpCode.BitCast;
        extract.SetOperands(destination, t.SystemSingleType, signed, t.SystemInt32Type);
        if (crossBlock)
            body.Insert(at, new(-1, OpCode.Jump, body[at]));
        f.Method.ControlFlowGraph = new(body);
        Assert.That(PackedFloatSnapshotRecovery.Run(f.Method), Is.True);
        Assert.That(f.Method.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.ExtractIntegerWord), Is.False,
            string.Join(Environment.NewLine, f.Method.ControlFlowGraph.Instructions.Where(i => i.OpCode == OpCode.ExtractIntegerWord)));
        Execute(f, expected);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void LowFloatCopyCanLeaveThePackedRegionOnlyWhenAllUsesAreScalar(bool opaque)
    {
        var f = Build(1);
        var body = f.Method.ControlFlowGraph!.Instructions.ToList();
        var extract = body.Single(i => VectorIdioms.SimdName(i) == "SimdEXTRACTS2");
        var low = new LocalVariable("lowCopy", new Register(null, "LOW_COPY"), _app.SystemTypes.SystemSingleType);
        f.Method.Locals.Add(low);
        var copy = new Instruction(-1, OpCode.Move, low, extract.Operands[2]);
        body.Insert(body.IndexOf(extract) + 1, copy);
        if (opaque)
        {
            var sink = ((InjectedTypeAnalysisContext)f.Method.DeclaringType!).InjectMethodContext("OpaqueBits", _app.SystemTypes.SystemVoidType,
                MethodAttributes.Static, _app.SystemTypes.SystemObjectType);
            body.Insert(body.Count - 1, new(-1, OpCode.CallVoid, sink, low));
        }
        else body[^1].SetOperand(0, low);
        f.Method.ControlFlowGraph = new(body);
        PackedFloatSnapshotRecovery.Run(f.Method);
        if (opaque)
            Assert.That(body.Where(i => i == extract).Single().OpCode, Is.EqualTo(OpCode.Call),
                "A float-inferred local is not proof that an opaque consumer reads only the low word.");
        else Execute(f, 0.017453292f);
    }

    [TestCase(.25f, .017453292f)]
    [TestCase(.75f, 42f)]
    public void ScalarJoinAcceptsPackedLowLaneOnlyOnItsOwnPredecessor(float factor, float expected)
    {
        var f = Build(1); var t = _app.SystemTypes;
        var body = f.Method.ControlFlowGraph!.Instructions.ToList();
        var extract = body.Single(i => VectorIdioms.SimdName(i) == "SimdEXTRACTS2");
        var low = new LocalVariable("low", new Register(null, "JOIN_LOW"), t.SystemSingleType);
        var other = new LocalVariable("other", new Register(null, "JOIN_OTHER"), t.SystemSingleType);
        var merged = new LocalVariable("merged", new Register(null, "JOIN_RESULT"), t.SystemSingleType);
        var condition = new LocalVariable("condition", new Register(null, "JOIN_CONDITION"), t.SystemBooleanType);
        f.Method.Locals.AddRange([low, other, merged, condition]);
        var copy = new Instruction(-1, OpCode.Move, low, extract.Operands[2]);
        var alternate = new Instruction(-1, OpCode.Move, other, new FloatLiteral(42));
        var phi = new Instruction(-1, OpCode.Phi, merged, low, other);
        body.RemoveAt(body.Count - 1);
        body.AddRange([new(-1, OpCode.CheckGreater, condition, f.Method.ParameterLocals[3], new FloatLiteral(.5f)),
            new(-1, OpCode.ConditionalJump, alternate, condition), copy, new(-1, OpCode.Jump, phi),
            alternate, new(-1, OpCode.Jump, phi), phi, new(-1, OpCode.Return, merged)]);
        f.Method.ControlFlowGraph = new(body);
        var join = f.Method.ControlFlowGraph.Blocks.Single(b => b.Instructions.Contains(phi));
        phi.SetOperands(new IOperand[] { merged }.Concat(join.Predecessors.Select(b => b.Instructions.Contains(copy) ? (IOperand)low : other)).ToList());
        Assert.That(PackedFloatSnapshotRecovery.Run(f.Method), Is.True);
        SsaForm.Remove(f.Method);
        Execute(f, expected, factor, false);
    }

    [TestCase("convert", 0f)]
    [TestCase("compare", 1f)]
    [TestCase("bits", 0.017453292f)]
    public void ScalarConsumerContractSelectsLowLaneAfterCopy(string kind, float expected)
    {
        var f = Build(1); var t = _app.SystemTypes;
        var body = f.Method.ControlFlowGraph!.Instructions.ToList();
        var extract = body.Single(i => VectorIdioms.SimdName(i) == "SimdEXTRACTS2");
        var low = new LocalVariable("scalarCopy", new Register(null, "SCALAR_COPY"), t.SystemSingleType);
        var intermediate = new LocalVariable("intermediate", new Register(null, "INTERMEDIATE"), kind == "compare" ? t.SystemBooleanType : t.SystemInt32Type);
        var result = new LocalVariable("result", new Register(null, "SCALAR_RESULT"), t.SystemSingleType);
        f.Method.Locals.AddRange([low, intermediate, result]);
        body.RemoveAt(body.Count - 1);
        body.Add(new(-1, OpCode.Move, low, extract.Operands[2]));
        body.Add(kind switch {
            "convert" => new(-1, OpCode.FloatToInteger, intermediate, t.SystemInt32Type, low, t.SystemSingleType, new Immediate(0), new Immediate(0)),
            "compare" => new(-1, OpCode.CheckGreater, intermediate, low, new FloatLiteral(0)),
            _ => new(-1, OpCode.BitCast, intermediate, t.SystemInt32Type, low, t.SystemSingleType)
        });
        body.Add(kind == "bits" ? new(-1, OpCode.BitCast, result, t.SystemSingleType, intermediate, t.SystemInt32Type)
            : new(-1, OpCode.Convert, result, t.SystemSingleType, intermediate));
        body.Add(new(-1, OpCode.Return, result));
        f.Method.ControlFlowGraph = new(body);
        Assert.That(PackedFloatSnapshotRecovery.Run(f.Method), Is.True);
        Execute(f, expected);
    }

    private void Execute(Flow f, float expected, float factor = .25f, bool ssa = true)
    {
        if (ssa) SsaSimplifier.Run(f.Method);
        Simplifier.Simplify(f.Method); DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Any(i => i.IsCall && i.Operands[0] is MethodAnalysisContext { DeclaringType.FullName: IlGenerator.HelpersFullName }), Is.False,
            "The complete proved two-lane region should become scalar operations");
        var harness = new AggregateExecutionHarness(_app);
        var mutate = harness.Method(f.Mutate); var element = harness.Signature(((SzArrayTypeAnalysisContext)f.Mutate.Parameters[0].ParameterType).ElementType);
        mutate.CilMethodBody = new(); var il = mutate.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg_1); il.Add(CilOpCodes.Conv_I); il.Add(CilOpCodes.Ldelema, element.ToTypeDefOrRef());
        il.Add(CilOpCodes.Initobj, element.ToTypeDefOrRef()); il.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Method).GetMethod("Run")!;
        var type = run.GetParameters()[0].ParameterType.GetElementType()!;
        Array Make(float x, float y)
        {
            var result = Array.CreateInstance(type, 1); var value = Activator.CreateInstance(type)!;
            type.GetField("x")!.SetValue(value, x); type.GetField("y")!.SetValue(value, y); type.GetField("z")!.SetValue(value, 123f);
            result.SetValue(value, 0); return result;
        }
        var a = Make(2, 5); var b = Make(10, 17);
        Assert.That(run.Invoke(null, [a, b, 0L, factor]), Is.EqualTo(expected).Within(3e-8f));
        Assert.That(type.GetField("y")!.GetValue(a.GetValue(0)), Is.EqualTo(0f));
    }

    [TestCase(0x80000000u, 0x3F800000u)]
    [TestCase(0xFFFFFFFFu, 0x7FC12345u)]
    [TestCase(0x00000001u, 0xFF800000u)]
    public void RawSnapshotPreservesBothFloatBitPatterns(uint lowBits, uint highBits)
    {
        var fixture = Build(1); var t = _app.SystemTypes;
        var vector = ((SzArrayTypeAnalysisContext)fixture.Method.Parameters[0].ParameterType).ElementType;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "RawHolder" + Guid.NewGuid().ToString("N"),
            t.SystemObjectType, TypeAttributes.Public);
        var field = owner.InjectFieldContext("value", vector, FieldAttributes.Public); field.Offset = 16;
        var method = owner.InjectMethodContext("Run", t.SystemUInt64Type, MethodAttributes.Static | MethodAttributes.Public, owner);
        var parameter = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "X0"), owner) { ParameterIndex = 0 };
        var packed = new LocalVariable("packed", new Register(null, "V0"));
        var raw = new LocalVariable("raw", new Register(null, "V0_L"), t.SystemUInt64Type);
        method.ParameterLocals = [parameter]; method.Locals = [parameter, packed, raw]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([
            new(0, OpCode.Move, packed, new FieldReference(field, parameter, 16))
                { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, false) },
            new(1, OpCode.Move, raw, packed),
            new(2, OpCode.Return, raw)]);
        Assert.That(PackedFloatSnapshotRecovery.Run(method), Is.True);
        // The field reads are captured at the load; the raw consumer receives two
        // bitcasts and an unsigned join, including signed zero and NaN payloads.
        Assert.That(method.ControlFlowGraph.Instructions.Count(i => i.OpCode == OpCode.BitCast), Is.EqualTo(2));
        SsaSimplifier.Run(method); Simplifier.Simplify(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var harness = new AggregateExecutionHarness(_app);
        var run = harness.Emit(method).GetMethod("Run")!;
        var index = 0;
        var argument = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType,
            [BitConverter.UInt32BitsToSingle(lowBits), BitConverter.UInt32BitsToSingle(highBits), 123f], ref index);
        Assert.That(run.Invoke(null, [argument]), Is.EqualTo(((ulong)highBits << 32) | lowBits));
    }

    [Test]
    public void DecodedRev64SwapsTheTwoSnapshots()
    {
        var f = Build(1, fieldLoads: true);
        var bytes = BitConverter.GetBytes(0x0EA00800u); // REV64 V0.2S,V0.2S, same shape as IDA 0x1E35DAC.
        f.Method.RawBytes = new BinarySlice(bytes);
        var decoded = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
        var lifted = new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(decoded[0], decoded, 0, lifted, [], f.Method);
        var swap = lifted.Single(i => i.IsCall);
        var body = f.Method.ControlFlowGraph!.Instructions.ToList();
        var extract = body.Single(i => i.IsCall && i.Operands[0] is MethodAnalysisContext { Name: "SimdEXTRACTS2" });
        var swapped = new LocalVariable("swapped", new Register(null, "SWAPPED")); f.Method.Locals.Add(swapped);
        swap.SetOperand(1, swapped); swap.SetOperand(2, extract.Operands[2]);
        extract.SetOperand(2, swapped);
        body.Insert(body.IndexOf(extract), swap);
        f.Method.ControlFlowGraph = new(body);
        Assert.That(PackedFloatSnapshotRecovery.Run(f.Method), Is.True);
        Execute(f, .017453292f);
    }

    [TestCase(false), TestCase(true)]
    public void WholeAggregateFieldLoadRetainsTheOldHighLaneAcrossMutation(bool nested)
    {
        var fixture = Build(1); var t = _app.SystemTypes;
        var vector = ((SzArrayTypeAnalysisContext)fixture.Method.Parameters[0].ParameterType).ElementType;
        TypeAnalysisContext aggregate = vector;
        if (nested)
        {
            var inner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Nested" + Guid.NewGuid().ToString("N"),
                t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            inner.InjectFieldContext("inner", vector, FieldAttributes.Public);
            aggregate = new GenericInstanceTypeAnalysisContext(inner, []);
        }
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Holder" + Guid.NewGuid().ToString("N"),
            t.SystemObjectType, TypeAttributes.Public);
        var field = owner.InjectFieldContext("value", aggregate, FieldAttributes.Public); field.Offset = 16;
        var method = owner.InjectMethodContext("Run", t.SystemSingleType, MethodAttributes.Static | MethodAttributes.Public, owner);
        var mutate = owner.InjectMethodContext("Mutate", t.SystemVoidType, MethodAttributes.Static, owner);
        var parameter = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "X0"), owner) { ParameterIndex = 0 };
        var packed = new LocalVariable("packed", new Register(null, "V0"));
        var high = new LocalVariable("high", new Register(null, "V1"));
        var extract = fixture.Method.ControlFlowGraph!.Instructions.Single(i => i.IsCall && i.Operands[0] is MethodAnalysisContext { Name: "SimdEXTRACTS2" }).Operands[0];
        method.ParameterLocals = [parameter]; method.Locals = [parameter, packed, high]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([
            new(0, OpCode.Move, packed, new FieldReference(field, parameter, 16))
                { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, false) },
            new(1, OpCode.CallVoid, mutate, parameter),
            new(2, OpCode.Call, extract, high, packed, new Immediate(1)), new(3, OpCode.Return, high)]);
        SsaSimplifier.Run(method);
        Assert.That(PackedFloatSnapshotRecovery.Run(method), Is.True);
        SsaSimplifier.Run(method); Simplifier.Simplify(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var harness = new AggregateExecutionHarness(_app);
        var mutation = harness.Method(mutate);
        var emittedField = ((AsmResolver.DotNet.TypeDefinition)harness.Signature(owner).ToTypeDefOrRef()).Fields.Single(f => f.Name == "value");
        mutation.CilMethodBody = new(); var il = mutation.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldflda, emittedField);
        il.Add(CilOpCodes.Initobj, harness.Signature(aggregate).ToTypeDefOrRef()); il.Add(CilOpCodes.Ret);
        var run = harness.Emit(method).GetMethod("Run")!;
        var index = 0; var argument = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType, [2f, 5f, 123f], ref index);
        Assert.That(run.Invoke(null, [argument]), Is.EqualTo(5f));
        Assert.That(AggregateExecutionHarness.Flatten(argument), Is.EqualTo(new object[] { 0f, 0f, 0f }));
    }
}
