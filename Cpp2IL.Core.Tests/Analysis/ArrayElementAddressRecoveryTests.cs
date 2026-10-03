using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using OpCode = Cpp2IL.Core.ISIL.OpCode;
using CilMethodAttributes = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using CilTypeAttributes = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;

namespace Cpp2IL.Core.Tests.Analysis;

public class ArrayElementAddressRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private static Instruction Arithmetic(OpCode op, LocalVariable target, IOperand a, IOperand b, int width = 64)
        => new(-1, op, target, a, b) { IntegerArithmeticWidth = width };
    private static void Edge(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }

    [Test]
    public void RepeatedBoundsProofsKeepTheirArrayAndTopologyIdentity()
    {
        var graph = Build(_app.SystemTypes.SystemInt32Type, 4);
        var cfg = graph.Method.ControlFlowGraph!;
        cfg.EntryBlock.Successors.Remove(graph.Guard);
        graph.Guard.Predecessors.Remove(cfg.EntryBlock);
        var previous = cfg.EntryBlock;
        // A larger method makes accidental whole-CFG reconstruction visible in the benchmark.
        for (var n = 0; n < 64; n++)
        {
            var block = new Block { ID = 100 + n };
            cfg.Blocks.Add(block); Edge(previous, block);
            previous.Instructions.Add(new(-1, OpCode.Jump, block)); previous = block;
        }
        Edge(previous, graph.Guard); previous.Instructions.Add(new(-1, OpCode.Jump, graph.Guard));
        var context = new MatchContext(graph.Method);
        var unrelated = L("otherArray", graph.Array.Type);
        Assert.That(ArrayElementAddressRecovery.CheckedElementStore(graph.Add, graph.Array, graph.Argument, context), Is.True);
        var allocated = GC.GetAllocatedBytesForCurrentThread();
        var timer = System.Diagnostics.Stopwatch.StartNew();
        var accepted = 0; var rejected = 0;
        for (var n = 0; n < 200; n++)
        {
            if (ArrayElementAddressRecovery.CheckedElementStore(graph.Add, graph.Array, graph.Argument, context)) accepted++;
            if (!ArrayElementAddressRecovery.CheckedElementStore(graph.Add, unrelated, graph.Argument, context)) rejected++;
        }
        timer.Stop(); allocated = GC.GetAllocatedBytesForCurrentThread() - allocated;
        Assert.That(accepted, Is.EqualTo(200)); Assert.That(rejected, Is.EqualTo(200));
        TestContext.Out.WriteLine($"BOUNDS_PROOF blocks={cfg.Blocks.Count} checks=400 elapsed_ms={timer.Elapsed.TotalMilliseconds:F3} allocated_bytes={allocated}");
        // A later CFG rewrite must use a new analysis context; a path bypassing the guard is unsafe.
        Edge(cfg.EntryBlock, graph.Success);
        Assert.That(ArrayElementAddressRecovery.CheckedElementStore(graph.Add, graph.Array, graph.Argument,
            new MatchContext(graph.Method)), Is.False);
    }

    [TestCase("int", true)] [TestCase("uint", true)] [TestCase("enum", true)] [TestCase("enum_uint", true)]
    [TestCase("enum_long", false)] [TestCase("double", false)] [TestCase("unknown_enum", false)]
    [TestCase("floating_contract", false)] [TestCase("wrong_array", false)]
    public void WordGuardCanProveAnExtendedIndexOnlyWithItsActualSourceContract(string kind, bool expected)
    {
        var graph = Build(_app.SystemTypes.SystemInt32Type, 4);
        var type = kind switch { "uint" or "enum_uint" => _app.SystemTypes.SystemUInt32Type,
            "enum_long" => _app.SystemTypes.SystemInt64Type, "double" => _app.SystemTypes.SystemDoubleType,
            _ => _app.SystemTypes.SystemInt32Type };
        if (kind.StartsWith("enum") || kind == "unknown_enum")
        {
            var enumType = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "IndexKind",
                _app.Assemblies.Select(a => a.GetTypeByFullName("System.Enum")).First(t => t != null)!, TypeAttributes.Public | TypeAttributes.Sealed);
            if (kind != "unknown_enum") enumType.EnumUnderlyingType = type;
            type = enumType;
        }
        var input = L("input", type); graph.Method.Locals.Add(input);
        graph.Argument.Type = _app.SystemTypes.SystemInt64Type;
        graph.Method.ParameterLocals[1] = input;
        graph.Guard.Instructions.Insert(0, new(-1, OpCode.Convert, graph.Argument, graph.Argument.Type, input,
            kind == "floating_contract" ? _app.SystemTypes.SystemDoubleType : type));
        graph.Compare.IntegerComparisonWidth = 32;
        if (kind == "wrong_array") graph.Guard.Instructions[1].SetOperand(1, new ArrayLength(L("other", graph.Array.Type)));
        Assert.That(ArrayElementAddressRecovery.Run(graph.Method), Is.EqualTo(expected));
        if (expected)
        {
            Assert.That(graph.Add.OpCode, Is.EqualTo(OpCode.Move));
            Assert.That(graph.Add.Operands[1], Is.TypeOf<AddressOf>());
            Assert.That(graph.Argument.Type, Is.SameAs(_app.SystemTypes.SystemInt64Type));
        }
    }

    [TestCase("exact")] [TestCase("partial")] [TestCase("ordered")] [TestCase("escaped")] [TestCase("overwritten")]
    public void ArrayBoundsProofCanFollowOnlyCompleteStableFrameReferenceSnapshots(string shape)
    {
        var graph = Build(_app.SystemTypes.SystemInt32Type, 4);
        var slot = L("stack_-40", graph.Array.Type); var reload = L("reloadedArray", graph.Array.Type);
        var width = shape == "partial" ? 4 : 8;
        var store = new Instruction(-1, OpCode.Move, slot, graph.Array)
            { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
        var read = new Instruction(-1, OpCode.Move, reload, slot)
            { MemoryAccessSize = width, NativeMemoryAccess = new(width, width * 8, false, false, shape == "ordered") };
        var length = graph.Guard.Instructions[0];
        length.SetOperand(1, new ArrayLength(reload));
        graph.Guard.Instructions.InsertRange(0, [store, read]);
        if (shape == "escaped") graph.Guard.Instructions.Insert(1, new(-1, OpCode.Move, L("escaped"), new AddressOf(slot)));
        if (shape == "overwritten") graph.Guard.Instructions.Insert(1, new(-1, OpCode.Move, slot, new Immediate(0)));
        graph.Method.Locals.AddRange([slot, reload]);
        Assert.That(ArrayElementAddressRecovery.Run(graph.Method), Is.EqualTo(shape == "exact"));
    }

    private sealed record Graph(InjectedMethodAnalysisContext Method, InjectedMethodAnalysisContext Consumer, LocalVariable Array,
        LocalVariable Argument, LocalVariable Pointer, LocalVariable Index, LocalVariable Condition, Instruction Add,
        Instruction Compare, Block Guard, Block Success, Block Failure);

    private Graph Build(TypeAnalysisContext element, int size, bool foldedHeader = false, bool instance = false, bool reverse = false, bool complement = false, int pointerSize = 8)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "ConsumerHost", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var array = L("array", new SzArrayTypeAnalysisContext(element));
        var argument = L("position", _app.SystemTypes.SystemUInt64Type);
        var index = foldedHeader ? L("index", _app.SystemTypes.SystemUInt64Type) : argument;
        var length = L("length", _app.SystemTypes.SystemInt32Type);
        var condition = L("condition", _app.SystemTypes.SystemBooleanType);
        var pointer = L("pointer", element); // the old prototype inference incorrectly stamped the referent onto ADD
        var bytes = L("bytes", _app.SystemTypes.SystemUInt64Type);
        var data = L("data");
        var method = owner.InjectMethodContext("Caller", _app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, array.Type!, argument.Type!);
        var consumer = new InjectedMethodAnalysisContext(instance ? element : owner, "UnrelatedConsumer", _app.SystemTypes.SystemVoidType,
            instance ? MethodAttributes.Public : MethodAttributes.Public | MethodAttributes.Static,
            instance ? [] : [new ByRefTypeAnalysisContext(element)]);
        var cfg = new ISILControlFlowGraph([]);
        var guard = new Block { ID = 2 }; var success = new Block { ID = 3 }; var failure = new Block { ID = 4 };
        guard.Instructions.Add(new(-1, OpCode.Move, length, new ArrayLength(array)));
        if (foldedHeader) guard.Instructions.Add(Arithmetic(OpCode.Subtract, index, argument, new Immediate(4 * pointerSize), pointerSize * 8));
        var compare = new Instruction(-1, complement ? reverse ? OpCode.CheckLessOrEqualUnsigned : OpCode.CheckGreaterOrEqualUnsigned
            : reverse ? OpCode.CheckGreaterUnsigned : OpCode.CheckLessUnsigned, condition, reverse ? length : index, reverse ? index : length)
            { IntegerComparisonWidth = pointerSize * 8 };
        guard.Instructions.Add(compare);
        guard.Instructions.Add(new(-1, OpCode.ConditionalJump, complement ? failure : success, condition));
        Instruction add;
        if (foldedHeader) add = Arithmetic(OpCode.Add, pointer, array, argument, pointerSize * 8);
        else
        {
            success.Instructions.Add(Arithmetic(OpCode.Multiply, bytes, argument, new Immediate(size), pointerSize * 8));
            success.Instructions.Add(Arithmetic(OpCode.Add, data, array, new Immediate(4 * pointerSize), pointerSize * 8));
            add = Arithmetic(OpCode.Add, pointer, data, bytes, pointerSize * 8);
        }
        success.Instructions.Add(add);
        success.Instructions.Add(new(-1, OpCode.CallVoid, consumer, pointer));
        success.Instructions.Add(new(-1, OpCode.Return, new Immediate(1)));
        failure.Instructions.Add(new(-1, OpCode.Return, new Immediate(-1)));
        Edge(cfg.EntryBlock, guard); Edge(guard, success); Edge(guard, failure); Edge(success, cfg.ExitBlock); Edge(failure, cfg.ExitBlock);
        cfg.Blocks.AddRange([guard, success, failure]); method.ControlFlowGraph = cfg;
        method.Locals = [array, argument, index, length, condition, pointer, bytes, data]; method.Locals = method.Locals.Distinct().ToList();
        method.ParameterLocals = [array, argument]; method.AnalysisWarnings = [];
        return new(method, consumer, array, argument, pointer, index, condition, add, compare, guard, success, failure);
    }

    [TestCase(0x8B020020U, 64, OpCode.Add)] [TestCase(0x0B020020U, 32, OpCode.Add)]
    [TestCase(0xD1008020U, 64, OpCode.Subtract)] [TestCase(0x51008020U, 32, OpCode.Subtract)]
    [TestCase(0x9B027C20U, 64, OpCode.Multiply)] [TestCase(0x1B027C20U, 32, OpCode.Multiply)]
    public void LifterRecordsTheActualIntegerArithmeticWidth(uint encoding, int width, OpCode op)
    {
        var native = Disassembler.Disassemble(BitConverter.GetBytes(encoding), 0x9000).Single();
        var method = new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType, "Width", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, []);
        List<Instruction> lifted = [];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native, [native], 0, lifted, [], method);
        var result = lifted.Single(i => i.OpCode == op);
        Assert.That(result.IntegerArithmeticWidth, Is.EqualTo(width));
        result.OpCode = OpCode.Move;
        Assert.That(result.IntegerArithmeticWidth, Is.Zero, "a rewritten operation cannot borrow old width evidence");
    }

    [TestCase(1, true, false, false, 8)] [TestCase(2, false, true, false, 8)]
    [TestCase(4, false, false, true, 8)] [TestCase(8, false, true, true, 8)]
    [TestCase(1, true, true, true, 4)]
    public void WidthLayoutAndEitherGuardEdgeRecoverTheElement(int size, bool folded, bool reverse, bool complement, int pointerSize)
    {
        var element = size switch { 1 => _app.SystemTypes.SystemByteType, 2 => _app.SystemTypes.SystemUInt16Type, 4 => _app.SystemTypes.SystemInt32Type, _ => _app.SystemTypes.SystemInt64Type };
        var graph = Build(element, size, folded, reverse: reverse, complement: complement, pointerSize: pointerSize);
        // The test fixture uses the native pointer width of the loaded image for its real pass invocation.
        if (_app.Binary.PointerSizeBytes != pointerSize)
        {
            Assert.That(ArrayElementAddressRecovery.Run(graph.Method), Is.False); return;
        }
        Assert.That(ArrayElementAddressRecovery.Run(graph.Method), Is.True);
        Assert.That(graph.Add.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(((ByRefTypeAnalysisContext)graph.Pointer.Type!).ElementType, Is.SameAs(element));
        Assert.That(((ArrayAccess)((AddressOf)graph.Add.Operands[1]).Target).Array, Is.SameAs(graph.Array));
        Assert.That(graph.Compare.IntegerComparisonWidth, Is.EqualTo(pointerSize * 8));
        Assert.That(graph.Index.Type, Is.SameAs(_app.SystemTypes.SystemUInt64Type), "only the checked use is narrowed");
        Assert.That(ArrayElementAddressRecovery.Run(graph.Method), Is.False);
    }

    [TestCase("narrow_guard")] [TestCase("signed_guard")] [TestCase("wrong_length")] [TestCase("bypass")]
    [TestCase("wrong_stride")] [TestCase("missing_width")] [TestCase("narrow_scale")] [TestCase("unknown_consumer")]
    [TestCase("scalar_consumer")] [TestCase("different_referent")] [TestCase("escape")] [TestCase("array_slot_escape")]
    [TestCase("index_slot_escape")] [TestCase("multiple_index_definitions")] [TestCase("no_length_source")]
    [TestCase("reference_elements")] [TestCase("unknown_element_size")] [TestCase("offset_mid_element")] [TestCase("unknown_guard_width")]
    public void IncompleteOrConflictingProofIsLeftUntouched(string shape)
    {
        TypeAnalysisContext element = shape == "reference_elements" ? _app.SystemTypes.SystemObjectType
            : shape == "unknown_element_size" ? new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "UnknownLayout", _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public)
            : _app.SystemTypes.SystemInt32Type;
        var graph = Build(element, 4);
        var cfg = graph.Method.ControlFlowGraph!;
        if (shape == "narrow_guard") graph.Compare.IntegerComparisonWidth = 32;
        if (shape == "unknown_guard_width") graph.Compare.IntegerComparisonWidth = 0;
        if (shape == "signed_guard") { graph.Compare.OpCode = OpCode.CheckLess; graph.Compare.IntegerComparisonWidth = 64; }
        if (shape == "wrong_length") graph.Guard.Instructions[0].SetOperand(1, new ArrayLength(L("other", graph.Array.Type)));
        if (shape == "bypass") Edge(cfg.EntryBlock, graph.Success);
        if (shape == "wrong_stride") graph.Success.Instructions[0].SetOperand(2, new Immediate(2));
        if (shape == "missing_width") graph.Add.IntegerArithmeticWidth = 0;
        if (shape == "narrow_scale") graph.Success.Instructions[0].IntegerArithmeticWidth = 32;
        if (shape == "offset_mid_element") graph.Success.Instructions[1].SetOperand(2, new Immediate(33));
        var call = graph.Success.Instructions.Single(i => i.IsCall);
        if (shape == "unknown_consumer") call.SetOperand(0, new Immediate(0xabcdef));
        if (shape == "scalar_consumer" || shape == "different_referent")
            call.SetOperand(0, new InjectedMethodAnalysisContext(graph.Method.DeclaringType!, "Other", _app.SystemTypes.SystemVoidType, MethodAttributes.Static,
                [shape == "scalar_consumer" ? _app.SystemTypes.SystemInt32Type : new ByRefTypeAnalysisContext(_app.SystemTypes.SystemByteType)]));
        if (shape == "escape") graph.Success.Instructions[^1].SetOperand(0, graph.Pointer);
        if (shape is "array_slot_escape" or "index_slot_escape") graph.Guard.Instructions.Insert(0,
            new(-1, OpCode.Move, L("address"), new AddressOf(shape == "array_slot_escape" ? graph.Array : graph.Argument)));
        if (shape == "multiple_index_definitions") graph.Guard.Instructions.Insert(0, new(-1, OpCode.Move, graph.Argument, new Immediate(1)));
        if (shape == "multiple_index_definitions") graph.Guard.Instructions.Insert(0, new(-1, OpCode.Move, graph.Argument, new Immediate(2)));
        if (shape == "no_length_source") graph.Guard.Instructions[0].SetOperand(1, new Immediate(100));
        var before = string.Join("\n", cfg.Instructions);
        Assert.That(ArrayElementAddressRecovery.Run(graph.Method), Is.False);
        Assert.That(string.Join("\n", cfg.Instructions), Is.EqualTo(before));
    }

    [TestCase(OpCode.CheckGreaterOrEqual, 1, 0, false, true)]
    [TestCase(OpCode.CheckLess, 1, 0, true, true)]
    [TestCase(OpCode.CheckGreaterUnsigned, 0, 0, false, true)]
    [TestCase(OpCode.CheckEqual, 0, 0, true, true)]
    [TestCase(OpCode.CheckNotEqual, 0, 0, false, true)]
    [TestCase(OpCode.CheckGreaterOrEqual, 4, 3, false, true)]
    [TestCase(OpCode.CheckGreaterOrEqual, 4, 4, false, false)]
    [TestCase(OpCode.CheckNotEqual, 3, 0, false, false)]
    [TestCase(OpCode.CheckLess, 10, 0, false, false)]
    public void ConstantElementUsesOnlyAProvenLengthLowerBound(OpCode op, int bound, int elementIndex, bool inverted, bool expected)
    {
        var graph = Build(_app.SystemTypes.SystemByteType, 1, foldedHeader: true);
        var length = graph.Guard.Instructions[0].Operands[0];
        graph.Compare.OpCode = op;
        graph.Compare.SetOperands(graph.Condition, length, new Immediate(bound));
        graph.Guard.Instructions[^1].SetOperand(0, inverted ? graph.Failure : graph.Success);
        graph.Add.SetOperand(2, new Immediate(32 + elementIndex));
        Assert.That(ArrayElementAddressRecovery.Run(graph.Method), Is.EqualTo(expected));
        if (expected) Assert.That(((Immediate)((ArrayAccess)((AddressOf)graph.Add.Operands[1]).Target).Index).Value, Is.EqualTo(elementIndex));
    }

    [TestCase(false)] [TestCase(true)]
    public void LengthPhiCycleNeedsAGroundSource(bool grounded)
    {
        var graph = Build(_app.SystemTypes.SystemByteType, 1, foldedHeader: true);
        var length = (LocalVariable)graph.Guard.Instructions[0].Operands[0];
        var seed = L("seed", _app.SystemTypes.SystemInt32Type);
        graph.Guard.Instructions[0].OpCode = OpCode.Phi;
        graph.Guard.Instructions[0].SetOperands(length, seed, length);
        graph.Guard.Instructions.Insert(0, new(-1, OpCode.Move, seed, grounded ? new ArrayLength(graph.Array) : length));
        Assert.That(ArrayElementAddressRecovery.Run(graph.Method), Is.EqualTo(grounded));
    }

    [TestCase(false)] [TestCase(true)] [TestCase(false, true)] [TestCase(true, true)]
    public void ActualGeneratedCallMutatesTheOriginalByteElementAndKeepsHighBitsInTheGuard(bool instance, bool wordIndex = false)
    {
        var graph = Build(_app.SystemTypes.SystemByteType, 1, foldedHeader: !wordIndex, instance: instance);
        if (wordIndex)
        {
            var raw = L(graph.Argument.Name, _app.SystemTypes.SystemUInt64Type);
            var word = L("signedWord", _app.SystemTypes.SystemInt32Type);
            graph.Argument.Type = _app.SystemTypes.SystemInt64Type;
            graph.Method.ParameterLocals[1] = raw; graph.Method.Locals.AddRange([raw, word]);
            graph.Guard.Instructions.InsertRange(0, [
                new(-1, OpCode.Convert, word, word.Type!, raw, raw.Type!),
                new(-1, OpCode.Convert, graph.Argument, graph.Argument.Type, word, word.Type!) ]);
            graph.Compare.IntegerComparisonWidth = 32;
        }
        Assert.That(ArrayElementAddressRecovery.Run(graph.Method), Is.True);
        var assembly = new AssemblyDefinition("ArrayAddress" + Guid.NewGuid().ToString("N"), new Version(1, 0));
        var module = new ModuleDefinition("arrays.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module); var factory = module.CorLibTypeFactory;
        var owner = new TypeDefinition("Independent", "Caller", CilTypeAttributes.Public | CilTypeAttributes.Class) { BaseType = factory.Object.Type };
        module.TopLevelTypes.Add(owner);
        // Test-only CLR metadata mappings keep the shared IL2CPP test application unmodified.
        var core = ModuleDefinition.FromFile(typeof(object).Assembly.Location);
        var mapped = new Dictionary<string, TypeAnalysisContext>();
        TypeAnalysisContext Map(TypeAnalysisContext type)
        {
            if (type is SzArrayTypeAnalysisContext array) return new SzArrayTypeAnalysisContext(Map(array.ElementType));
            if (type is ByRefTypeAnalysisContext reference) return new ByRefTypeAnalysisContext(Map(reference.ElementType));
            if (mapped.TryGetValue(type.FullName, out var result)) return result;
            var replacement = new InjectedTypeAnalysisContext(_app.Assemblies.First(), type.Namespace, type.Name,
                type.IsValueType ? _app.SystemTypes.SystemValueTypeType : _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
            replacement.PutExtraData("AsmResolverType", core.TopLevelTypes.Single(t => t.FullName == type.FullName));
            mapped[type.FullName] = replacement; return replacement;
        }
        var consumer = new MethodDefinition("Touch", CilMethodAttributes.Static,
            MethodSignature.CreateStatic(factory.Void, [new ByReferenceTypeSignature(factory.Byte)]));
        owner.Methods.Add(consumer); consumer.CilMethodBody = new CilMethodBody();
        var ci = consumer.CilMethodBody.Instructions;
        ci.Add(CilOpCodes.Ldarg_0); ci.Add(CilOpCodes.Ldarg_0); ci.Add(CilOpCodes.Ldind_U1); ci.Add(CilOpCodes.Ldc_I4_1);
        ci.Add(CilOpCodes.Add); ci.Add(CilOpCodes.Stind_I1); ci.Add(CilOpCodes.Ret);
        graph.Consumer.PutExtraData("AsmResolverMethod", consumer);
        var method = new MethodDefinition("Run", CilMethodAttributes.Public | CilMethodAttributes.Static,
            MethodSignature.CreateStatic(factory.Int32, [new SzArrayTypeSignature(factory.Byte), factory.UInt64]));
        owner.Methods.Add(method);
        method.ParameterDefinitions.Add(new ParameterDefinition(1, graph.Array.Name, 0));
        method.ParameterDefinitions.Add(new ParameterDefinition(2, graph.Argument.Name, 0));
        // Drop dead raw-address setup before emission, as the real pipeline does.
        DeadCodeEliminator.Run(graph.Method); LocalVariables.RemoveUnused(graph.Method);
        foreach (var local in graph.Method.Locals.Concat(graph.Method.ControlFlowGraph!.Instructions.SelectMany(MatchContext.ReadLocals)).Distinct())
            if (local.Type != null) local.Type = Map(local.Type);
        IlGenerator.GenerateIl(graph.Method, method);
        method.CilMethodBody!.ComputeMaxStackOnBuild = true;
        foreach (var local in method.CilMethodBody.LocalVariables) local.VariableType = module.DefaultImporter.ImportTypeSignature(local.VariableType);
        foreach (var instruction in method.CilMethodBody.Instructions)
            if (instruction.Operand is ITypeDefOrRef type) instruction.Operand = module.DefaultImporter.ImportType(type);
        Assert.That(method.CilMethodBody.Instructions.Count(i => i.OpCode == CilOpCodes.Ldelema), Is.EqualTo(1));
        using var stream = new MemoryStream(); module.Write(stream);
        var runtime = Assembly.Load(stream.ToArray()).GetType("Independent.Caller")!.GetMethod("Run")!;
        var rng = new Random(23142);
        ulong[] edge = [0, 1, 31, 32, 33, 48, 0x100000020, 0x100000021, 1UL << 63, ulong.MaxValue];
        for (var n = 0; n < 3000; n++)
        {
            byte[] array = new byte[16]; rng.NextBytes(array); var expected = array.ToArray();
            var raw = n < edge.Length ? edge[n] : n % 2 == 0 ? (ulong)rng.Next(24, 56) : (ulong)rng.NextInt64() + 0x100000000;
            var index = wordIndex ? unchecked((ulong)(long)(int)raw) : unchecked(raw - 32);
            var valid = index < (ulong)array.Length;
            if (valid) expected[index]++;
            Assert.That(runtime.Invoke(null, [array, raw]), Is.EqualTo(valid ? 1 : -1));
            Assert.That(array, Is.EqualTo(expected), $"offset=0x{raw:X}: field width, address identity or range changed");
        }
    }
}
