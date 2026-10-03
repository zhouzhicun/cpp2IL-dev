using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class CompositeArrayAccessTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private (MethodAnalysisContext Method, Instruction Access) Build(bool write, string variant = "valid", string elementName = "Object", bool signed = false, int registerWidth = 0)
    {
        var t = _app.SystemTypes;
        var element = _app.AllTypes.First(type => type.FullName == "System." + elementName);
        var size = element.IsValueType ? (int)Cpp2IL.Core.Utils.TypeSizes.UnboxedSize(element, 8) : 8;
        var shift = size == 8 ? 3 : size == 4 ? 2 : size == 2 ? 1 : 0;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Composite" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", write ? t.SystemVoidType : element, MethodAttributes.Static | MethodAttributes.Public,
            new SzArrayTypeAnalysisContext(element), t.SystemInt64Type, t.SystemInt32Type);
        var p = method.Parameters.Select((a, i) => new LocalVariable(a.ParameterName, new(null, "P" + i), a.ParameterType) { ParameterIndex = i }).ToArray();
        var bytes = new LocalVariable("bytes", new(null, "BYTES"), t.SystemInt64Type);
        var offset = new LocalVariable("offset", new(null, "OFFSET"), t.SystemInt64Type);
        var address = new LocalVariable("address", new(null, "ADDRESS"));
        var result = new LocalVariable("result", new(null, "RESULT"), element);
        var memory = new MemoryOperand(address, p[2], variant == "unaligned" ? 1 : 0, size);
        var access = new Instruction(4, OpCode.Move, write ? memory : result, write ? new Immediate(0) : memory)
        { MemoryAccessSize = size, NativeMemoryAccess = new(size, registerWidth != 0 ? registerWidth : Math.Max(32, size * 8), signed,
            elementName is "Single" or "Double", variant == "ordered") };
        var instructions = new System.Collections.Generic.List<Instruction>
        {
            new(0, OpCode.ShiftLeft, bytes, p[1], new Immediate(shift)) { IntegerShiftWidth = variant == "narrow" ? 32 : 64 },
            new(1, OpCode.Add, offset, bytes, new Immediate(32)) { IntegerArithmeticWidth = 64 },
            new(2, OpCode.Add, address, p[0], offset) { IntegerArithmeticWidth = variant == "unknown-width" ? 0 : 64 },
        };
        if (variant == "mutated") instructions.Add(new(3, OpCode.Move, p[1], new Immediate(1)));
        instructions.Add(access); instructions.Add(write ? new(5, OpCode.Return) : new(5, OpCode.Return, result));
        method.ControlFlowGraph = new(instructions); method.ParameterLocals = [..p]; method.Locals = [..p, bytes, offset, address, result]; method.AnalysisWarnings = [];
        return (method, access);
    }

    [TestCase("Byte", false, 32)] [TestCase("SByte", false, 32)] [TestCase("SByte", true, 32)] [TestCase("Byte", true, 64)]
    [TestCase("Int16", false, 32)] [TestCase("UInt16", true, 32)] [TestCase("Int16", true, 64)]
    [TestCase("Int32", false, 32)] [TestCase("UInt32", true, 64)] [TestCase("Int64", false, 64)] [TestCase("UInt64", false, 64)]
    public void CompositeScalarReadPreservesNativeExtensionAndWideIndices(string elementName, bool signed, int registerWidth)
    {
        var (method, access) = Build(false, elementName: elementName, signed: signed, registerWidth: registerWidth);
        method.ReturnType = _app.SystemTypes.SystemUInt64Type;
        var bytes = access.MemoryAccessSize;
        Assert.That(CompositeArrayAccessRecovery.Run(method), Is.True);
        Assert.That(CompositeArrayAccessRecovery.Run(method), Is.False);
        Assert.That(access.OpCode, Is.EqualTo(OpCode.ReadMemory));
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        var array = Array.CreateInstance(element, 8);
        var mask = bytes == 8 ? ulong.MaxValue : (1UL << (bytes * 8)) - 1;
        object value = elementName switch { "Byte" => (byte)0xFE, "SByte" => (sbyte)-2, "Int16" => (short)-2,
            "UInt16" => (ushort)0xFFFE, "Int32" => -2, "UInt32" => 0xFFFFFFFEU, "Int64" => -2L, _ => ulong.MaxValue - 1 };
        var raw = value is ulong u ? u : unchecked((ulong)Convert.ToInt64(value)); raw &= mask;
        var expected = signed && (raw & (1UL << (bytes * 8 - 1))) != 0 ? raw | ~mask : raw;
        if (registerWidth == 32) expected &= uint.MaxValue;
        for (var i = 0; i < 8; i++) array.SetValue(value, i);
        for (var row = -2; row <= 2; row++) for (var column = 0; column < 8; column++)
        {
            if (row + column is < 0 or >= 8)
                Assert.That(() => run.Invoke(null, [array, (long)row, column]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<IndexOutOfRangeException>());
            else Assert.That(run.Invoke(null, [array, (long)row, column]), Is.EqualTo(expected));
        }
        Assert.That(() => run.Invoke(null, [array, 1L << 32, 0]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<IndexOutOfRangeException>());
    }

    [TestCase("Byte")] [TestCase("Int16")] [TestCase("Int32")] [TestCase("Int64")] [TestCase("Single")] [TestCase("Double")]
    public void CompositeScalarStoreOnlyChangesTheSelectedElement(string elementName)
    {
        var (method, _) = Build(true, elementName: elementName);
        Assert.That(CompositeArrayAccessRecovery.Run(method), Is.True);
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var type = run.GetParameters()[0].ParameterType.GetElementType()!;
        var array = Array.CreateInstance(type, 6);
        for (var i = 0; i < 6; i++) array.SetValue(Convert.ChangeType(7, type), i);
        run.Invoke(null, [array, -1L, 4]);
        for (var i = 0; i < 6; i++) Assert.That(array.GetValue(i), Is.EqualTo(Convert.ChangeType(i == 3 ? 0 : 7, type)));
    }

    [TestCase(false)] [TestCase(true)]
    public void CombinedIndicesSelectExactlyOneReferenceElement(bool write)
    {
        var (method, access) = Build(write);
        var before = method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray();
        var proof = new ArrayAddressDetector(method.ControlFlowGraph, 8).ProbeComposite((MemoryOperand)access.Operands[write ? 0 : 1], access);
        Assert.That(proof, Is.Not.Null); Assert.That(proof!.Value.Terms.Count, Is.EqualTo(2));
        Assert.That(method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
        Assert.That(CompositeArrayAccessRecovery.Run(method), Is.True);
        Assert.That(CompositeArrayAccessRecovery.Run(method), Is.False);
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        for (var row = -3; row <= 3; row++)
        for (var column = 0; column < 8; column++)
        {
            var values = Enumerable.Range(0, 8).Select(_ => new object()).ToArray(); var saved = values.ToArray();
            var index = row + column;
            if (index < 0 || index >= values.Length)
            {
                Assert.That(() => run.Invoke(null, [values, (long)row, column]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<IndexOutOfRangeException>());
                continue;
            }
            var actual = run.Invoke(null, [values, (long)row, column]);
            if (!write) Assert.That(actual, Is.SameAs(saved[index]));
            for (var i = 0; i < values.Length; i++) Assert.That(values[i], Is.SameAs(write && i == index ? null : saved[i]));
        }
        Assert.That(() => run.Invoke(null, [new object[8], 1L << 32, 0]), Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<IndexOutOfRangeException>(), "Do not truncate the combined index to a word.");
    }

    [TestCase("mutated")] [TestCase("narrow")] [TestCase("unaligned")] [TestCase("ordered")] [TestCase("unknown-width")]
    public void InsufficientAddressEvidenceLeavesTheAccessUnchanged(string variant)
    {
        var (method, _) = Build(false, variant);
        var before = method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(CompositeArrayAccessRecovery.Run(method), Is.False);
        Assert.That(method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }

    [Test]
    public void CapturedByteOffsetSurvivesItsInputChangingAcrossBlocks()
    {
        var (method, access) = Build(false, elementName: "Byte");
        var instructions = method.ControlFlowGraph!.Instructions.ToList();
        var shift = instructions.Single(i => i.OpCode == OpCode.ShiftLeft);
        var bytes = (LocalVariable)shift.Destination!;
        var position = instructions.IndexOf(shift);
        instructions[position] = new(-1, OpCode.Add, bytes, method.ParameterLocals[1], new Immediate(1)) { IntegerArithmeticWidth = 64 };
        var at = instructions.IndexOf(access);
        var first = new Cpp2IL.Core.Graphs.Block { Instructions = instructions.Take(at).ToList() };
        var second = new Cpp2IL.Core.Graphs.Block { Instructions = [new(-1, OpCode.Move, method.ParameterLocals[1], new Immediate(99))] };
        var last = new Cpp2IL.Core.Graphs.Block { Instructions = instructions.Skip(at).ToList() };
        var cfg = method.ControlFlowGraph = new([]);
        cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, first, second, last, cfg.ExitBlock];
        for (var i = 0; i + 1 < cfg.Blocks.Count; i++)
        { cfg.Blocks[i].Successors.Add(cfg.Blocks[i + 1]); cfg.Blocks[i + 1].Predecessors.Add(cfg.Blocks[i]); }
        for (var i = 0; i < cfg.Blocks.Count; i++) { cfg.Blocks[i].ID = i; cfg.Blocks[i].CalculateBlockType(); }
        Assert.That(CompositeArrayAccessRecovery.Run(method), Is.True);
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var values = Enumerable.Range(0, 24).Select(i => (byte)(i * 7)).ToArray();
        for (var row = -1; row < 10; row++) for (var column = 0; column < 10; column++)
            Assert.That(run.Invoke(null, [values, (long)row, column]), Is.EqualTo(values[row + column + 1]));
    }

    [TestCase(false)] [TestCase(true)]
    public void ChangingAnAddressComponentAfterCaptureRejectsCompositeProof(bool overwriteArray)
    {
        var (method, access) = Build(false, elementName: "Byte");
        var block = method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(access));
        var address = block.Instructions.Single(i => i.OpCode == OpCode.Add && i.Operands[1] == method.ParameterLocals[0]);
        var component = overwriteArray ? method.ParameterLocals[0] : (LocalVariable)address.Operands[2];
        block.Instructions.Insert(block.Instructions.IndexOf(access), new(-1, OpCode.Move, component, new Immediate(0)));
        var before = block.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(CompositeArrayAccessRecovery.Run(method), Is.False);
        Assert.That(block.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }

    [Test]
    public void APartialPrimitiveTransferCannotClaimTheWholeArrayElement()
    {
        var (method, access) = Build(false, elementName: "Int64");
        access.MemoryAccessSize = 4; access.NativeMemoryAccess = new(4, 32, false, false, false);
        var original = access.Operands[1];
        Assert.That(CompositeArrayAccessRecovery.Run(method), Is.False);
        Assert.That(access.Operands[1], Is.EqualTo(original));
    }

    [Test]
    public void AnUnboundGenericElementDoesNotProvePointerStride()
    {
        var (method, access) = Build(true);
        var parameter = new GenericParameterTypeAnalysisContext("T", 0,
            LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, method);
        method.ParameterLocals[0].Type = new SzArrayTypeAnalysisContext(parameter);
        var before = method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(new ArrayAddressDetector(method.ControlFlowGraph, 8)
            .ProbeComposite((MemoryOperand)access.Operands[0], access), Is.Null);
        Assert.That(CompositeArrayAccessRecovery.Run(method), Is.False);
        Assert.That(method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }
}
