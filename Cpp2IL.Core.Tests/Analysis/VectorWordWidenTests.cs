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

public class VectorWordWidenTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase(false, false)] [TestCase(false, true)] [TestCase(true, false)] [TestCase(true, true)]
    public void ScalarTransferInsertMaskAndWidenKeepAllFourBytes(bool aggregate, bool upper)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "ByteExpansion" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var storage = new TypeAnalysisContext(t.SystemUInt32Type.Definition!, t.SystemUInt32Type.DeclaringAssembly)
        {
            OverrideName = "Storage" + Guid.NewGuid().ToString("N"), OverrideNamespace = "Independent",
            OverrideBaseType = t.SystemValueTypeType, OverrideAttributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout,
        };
        storage.Fields.Clear(); storage.Methods.Clear();
        storage.Fields.Add(new MetadataLayoutTestField("Packed", t.SystemUInt32Type, FieldAttributes.Private, storage, 0));
        for (var i = 0; i < 4; i++) storage.Fields.Add(new MetadataLayoutTestField("Byte" + i, t.SystemByteType, FieldAttributes.Public, storage, i));
        var parameterType = aggregate ? storage : t.SystemUInt32Type;
        var method = owner.InjectMethodContext("Run", t.SystemUInt64Type, MethodAttributes.Public | MethodAttributes.Static, parameterType);
        // A complete GP->S, insert-halfwords, mask, unsigned-widen chain. FMOV S
        // clears the high word, while each INS must preserve the previously inserted lanes.
        uint[] words = [0xD348FD6C, 0x1E270161, 0xD350FD6D, 0x4E061D81,
            0xD358FD6E, 0x4E0A1DA1, 0x4E0E1DC1, 0x2F07B7E1, 0x2F10A421];
        var bytes = words.SelectMany(BitConverter.GetBytes).ToArray(); method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
        var body = new List<Instruction>();
        for (var n = 0; n < native.Count; n++) new NewArmV8InstructionSet().ConvertInstructionStatement(native[n], native, n, body, [], method);
        body.Add(new(body.Count, OpCode.Return, new Register(null, upper ? "V1_H" : "V1_L")));
        method.ParameterOperands = [new Register(null, "X11")]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method);
        for (var n = 0; n < 5; n++)
        {
            LocalVariables.ResolveTypesAndFields(method); IntegerWordExtractionRecovery.Run(method);
            SsaSimplifier.Run(method); DeadCodeEliminator.Run(method);
        }
        Assert.That(method.ControlFlowGraph.Instructions.Where(i => i.OpCode is OpCode.NotImplemented or OpCode.ExtractIntegerWord || i.IsCall), Is.Empty);
        SsaForm.Remove(method); CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
        var harness = new AggregateExecutionHarness(_app);
        if (aggregate)
        {
            var dummy = new InjectedMethodAnalysisContext(storage, "Unused", t.SystemInt32Type, MethodAttributes.Public, []);
            var definition = harness.Method(dummy);
            definition.DeclaringType!.Fields.Single(f => f.Name == "Packed").Attributes = AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Private;
            definition.CilMethodBody = new AsmResolver.DotNet.Code.Cil.CilMethodBody();
            definition.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ldc_I4_0);
            definition.CilMethodBody.Instructions.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Ret);
        }
        var run = harness.Emit(method).GetMethod("Run")!;
        var random = new Random(3917);
        for (var n = 0; n < 512; n++)
        {
            var bits = n < 4 ? new[] { 0U, uint.MaxValue, 0x80010203U, 0xFFEEDDCCU }[n] : (uint)random.NextInt64(0, (long)uint.MaxValue + 1);
            object input = bits;
            if (aggregate)
            {
                input = Activator.CreateInstance(run.GetParameters()[0].ParameterType)!;
                input.GetType().GetField("Packed", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(input, bits);
            }
            var shift = upper ? 16 : 0;
            var expected = (ulong)(byte)(bits >> shift) | ((ulong)(byte)(bits >> (shift + 8)) << 32);
            Assert.That(run.Invoke(null, [input]), Is.EqualTo(expected), $"bits={bits:X8}; upper={upper}");
        }
    }

    [Test, Combinatorial]
    public void NativeWidenPreservesBothSignedOrUnsignedWords([Values] bool unsigned, [Values] bool overlap,
        [Values(0, 1, 2)] int output, [Values] bool floatingBits)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Widen" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", unsigned ? t.SystemUInt64Type : t.SystemInt64Type,
            MethodAttributes.Public | MethodAttributes.Static, floatingBits ? t.SystemDoubleType : t.SystemUInt64Type);
        var rd = overlap ? 1 : 0;
        // SSHLL/USHLL Vd.2D,V1.2S,#0. output=2 observes the scalar Dd alias after widening.
        var bytes = BitConverter.GetBytes((unsigned ? 0x2F20A400U : 0x0F20A400U) | 1U << 5 | (uint)rd);
        method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
        var body = new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        Assert.That(body.Any(i => i.OpCode == OpCode.NotImplemented), Is.False, "the decoded widening must retain its source and both lane results");
        body.Add(new(body.Count, OpCode.Return, new Register(null, output == 2 ? $"V{rd}" : $"V{rd}_{(output == 0 ? "L" : "H")}")));
        method.ParameterOperands = [new Register(null, "V1")]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method); LocalVariables.ResolveTypesAndFields(method);
        for (var i = 0; i < 3; i++) { SsaSimplifier.Run(method); DeadCodeEliminator.Run(method); }
        SsaForm.Remove(method); CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        // Literal independent edge cases: high/low words deliberately differ, including NaN bit patterns.
        ulong[] inputs = [0, 0x7FFFFFFF80000000, 0x80000000FFFFFFFF, 0xFFFFFFFF00000001, 0x7FF8000180000002];
        foreach (var bits in inputs)
        {
            var word = output == 1 ? (uint)(bits >> 32) : (uint)bits;
            object expected = unsigned ? (object)(ulong)word : (long)unchecked((int)word);
            object input = floatingBits ? (object)BitConverter.Int64BitsToDouble(unchecked((long)bits)) : bits;
            Assert.That(run.Invoke(null, [input]), Is.EqualTo(expected), $"bits={bits:X16}");
        }
    }

    [Test, Combinatorial]
    public void StructSnapshotSurvivesSourceMutationAcrossBlock([Values] bool high, [Values] bool unsigned, [Values] bool nested)
    {
        var t = _app.SystemTypes;
        GenericInstanceTypeAnalysisContext Record(params TypeAnalysisContext[] fields)
        {
            var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Pair" + Guid.NewGuid().ToString("N"),
                t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            for (var i = 0; i < fields.Length; i++) definition.InjectFieldContext("F" + i, fields[i], FieldAttributes.Public);
            return new(definition, []);
        }
        var wordType = unsigned ? t.SystemUInt32Type : t.SystemInt32Type;
        var pair = nested ? Record(Record(wordType), Record(wordType)) : Record(wordType, wordType);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Snapshot" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var field = owner.InjectFieldContext("Value", pair, FieldAttributes.Public);
        var method = owner.InjectMethodContext("Run", unsigned ? t.SystemUInt64Type : t.SystemInt64Type,
            MethodAttributes.Public | MethodAttributes.Static, owner, pair);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "X0"), owner);
        var replacement = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "X1"), pair);
        var snapshot = new LocalVariable("snapshot", new Register(null, "V0"), pair);
        var selected = new LocalVariable("selected", new Register(null, "WORD"), wordType);
        var result = new LocalVariable("result", new Register(null, "RESULT"), method.ReturnType);
        var extract = new Instruction(3, OpCode.ExtractIntegerWord, selected, wordType, snapshot, new Immediate(high ? 4 : 0));
        List<Instruction> body = [new(0, OpCode.Move, snapshot, new FieldReference(field, input, 16))
            { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, false) },
            new(1, OpCode.Move, new FieldReference(field, input, 16), replacement), new(2, OpCode.Jump, extract), extract,
            new(4, OpCode.Convert, result, method.ReturnType, selected, wordType), new(5, OpCode.Return, result)];
        method.ParameterOperands = [input.Register, replacement.Register]; method.ParameterLocals = [input, replacement];
        method.Locals = [input, replacement, snapshot, selected, result]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new(body); method.DominatorInfo = new(method.ControlFlowGraph);
        Assert.That(IntegerWordExtractionRecovery.Run(method), Is.True);
        Assert.That(IntegerWordExtractionRecovery.Run(method), Is.False);
        SsaSimplifier.Run(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var ownerType = run.GetParameters()[0].ParameterType; var pairType = run.GetParameters()[1].ParameterType;
        var obj = Activator.CreateInstance(ownerType)!; var index = 0;
        object[] words = unsigned ? [(object)0x80000001U, 0xFFFFFFFFU] : [(object)unchecked((int)0x80000001), -1];
        ownerType.GetField("Value")!.SetValue(obj, AggregateExecutionHarness.Make(pairType, words, ref index));
        index = 0; object[] zeros = unsigned ? [(object)0U, 0U] : [(object)0, 0];
        var zero = AggregateExecutionHarness.Make(pairType, zeros, ref index);
        object expected = unsigned ? (object)(high ? 4294967295UL : 2147483649UL) : high ? -1L : -2147483647L;
        Assert.That(run.Invoke(null, [obj, zero]), Is.EqualTo(expected));
        Assert.That(AggregateExecutionHarness.Flatten(ownerType.GetField("Value")!.GetValue(obj)!), Is.EqualTo(zeros));
    }

    [TestCase("unknown")] [TestCase("object")] [TestCase("explicit")]
    public void UnprovenLayoutRemainsPendingAndCanBeRetried(string kind)
    {
        var t = _app.SystemTypes;
        var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Pending" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | (kind == "explicit" ? TypeAttributes.ExplicitLayout : TypeAttributes.SequentialLayout));
        definition.InjectFieldContext("X", t.SystemInt32Type, FieldAttributes.Public);
        definition.InjectFieldContext("Y", t.SystemInt32Type, FieldAttributes.Public);
        if (kind == "wide") definition.InjectFieldContext("Z", t.SystemInt64Type, FieldAttributes.Public);
        var pair = new GenericInstanceTypeAnalysisContext(definition, []);
        var method = definition.InjectMethodContext("Run", t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static);
        var source = new LocalVariable("source", new Register(null, "SOURCE"), kind == "unknown" ? null : kind == "object" ? t.SystemObjectType : pair);
        var result = new LocalVariable("result", new Register(null, "RESULT"), t.SystemInt32Type);
        var extract = new Instruction(0, OpCode.ExtractIntegerWord, result, t.SystemInt32Type, source, new Immediate(4));
        method.Locals = [source, result]; method.ControlFlowGraph = new([extract, new(1, OpCode.Return, result)]);
        Assert.That(IntegerWordExtractionRecovery.Run(method), Is.False);
        Assert.That(extract.OpCode, Is.EqualTo(OpCode.ExtractIntegerWord));
        if (kind != "unknown") return;
        source.Type = pair;
        Assert.That(IntegerWordExtractionRecovery.Run(method), Is.True, "later layout evidence must enable the earlier pending instruction");
    }

    [Test, Combinatorial]
    public void NativeQuadLoadReplacesAnOlderScalarAlias([Values] bool pairLoad, [Values] bool highWord, [Values(1, 2)] int sourceRegister)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "QuadLoad" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var fields = Enumerable.Range(0, 4).Select(i => owner.InjectFieldContext("F" + i, t.SystemUInt64Type, FieldAttributes.Public)).ToArray();
        var method = owner.InjectMethodContext("Run", t.SystemInt64Type, MethodAttributes.Public | MethodAttributes.Static, owner, t.SystemUInt64Type);
        // ldr q1,[x0]; or ldp q1,q2,[x0]; followed by sshll v0.2d,v1.2s,#0.
        var bytes = new[] { pairLoad ? 0xAD400801U : 0x3DC00000U | (uint)sourceRegister, 0x0F20A400U | (uint)sourceRegister << 5 }.SelectMany(BitConverter.GetBytes).ToArray();
        method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
        var body = new List<Instruction>();
        for (var i = 0; i < native.Count; i++) new NewArmV8InstructionSet().ConvertInstructionStatement(native[i], native, i, body, [], method);
        Assert.That(body.Any(i => i.OpCode == OpCode.NotImplemented), Is.False);
        body.Add(new(body.Count, OpCode.Return, new Register(null, highWord ? "V0_H" : "V0_L")));
        method.ParameterOperands = [new Register(null, "X0"), new Register(null, $"V{sourceRegister}")]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method);
        // Bind the decoded memory accesses to independent managed storage. The register definitions,
        // alias writes, SSA edges and widening instructions are all produced by the real native lifter.
        var input = method.ParameterLocals.Single(p => p.Register.Name.StartsWith("X0")); input.Type = owner;
        foreach (var load in method.ControlFlowGraph.Instructions)
            if (load is { OpCode: OpCode.Move, Operands: [_, MemoryOperand access] })
                load.SetOperand(1, new FieldReference(fields[(int)access.Addend / 8], input, (int)access.Addend));
        LocalVariables.ResolveTypesAndFields(method);
        for (var i = 0; i < 3; i++) { SsaSimplifier.Run(method); DeadCodeEliminator.Run(method); }
        SsaForm.Remove(method); CopyCoalescer.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var inputType = run.GetParameters()[0].ParameterType; var value = Activator.CreateInstance(inputType)!;
        inputType.GetField("F0")!.SetValue(value, 0x80000000FFFFFFFFUL);
        inputType.GetField("F2")!.SetValue(value, 0x8000000180000002UL);
        var expected = pairLoad && sourceRegister == 2 ? highWord ? -2147483647L : -2147483646L : highWord ? -2147483648L : -1L;
        Assert.That(run.Invoke(null, [value, 0x0000000100000002UL]), Is.EqualTo(expected));
    }

    [TestCase(0x0F00A400U)] [TestCase(0x0F40A400U)] [TestCase(0x0F7FA400U)]
    public void ReservedWideningShapesDoNotUseWordSemantics(uint encoding)
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "OtherShape" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static);
        var bytes = BitConverter.GetBytes(encoding); method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0, new Disassembler.Options(true, true, false)).ToList();
        var body = new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, body, [], method);
        Assert.That(body.Any(i => i.OpCode == OpCode.ExtractIntegerWord), Is.False);
    }
}
