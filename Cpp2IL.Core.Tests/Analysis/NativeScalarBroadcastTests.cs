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

public class NativeScalarBroadcastTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private (MethodAnalysisContext Method, Instruction Store) Build(bool floatFields = false, bool floatArithmetic = false, int? overwriteLane = null, long? scalarConstant = null)
    {
        var assembly = _app.Assemblies.First(); var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(assembly, "Independent", "Counts" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var fieldType = floatFields ? t.SystemSingleType : t.SystemInt32Type;
        owner.Fields.AddRange([
            new InjectedFieldAnalysisContext("advanced", fieldType, FieldAttributes.Public, owner, 16),
            new InjectedFieldAnalysisContext("consumed", fieldType, FieldAttributes.Public, owner, 20)]);
        var helperType = assembly.GetTypeByFullName(IlGenerator.HelpersFullName)
            ?? assembly.InjectType("Cpp2ILInjected", "Cpp2ILHelpers", t.SystemObjectType, TypeAttributes.Public);
        foreach (var (name, arity) in SimdHelperCatalog.Helpers)
            if (helperType.Methods.All(m => m.Name != name))
                helperType.Methods.Add(new InjectedMethodAnalysisContext(helperType, name, t.SystemObjectType, MethodAttributes.Static,
                    Enumerable.Repeat(t.SystemObjectType, arity).ToArray()));
        var method = owner.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, owner, t.SystemUInt32Type);
        var obj = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "X0"), owner) { ParameterIndex = 0 };
        var delta = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "X8"), t.SystemUInt32Type) { ParameterIndex = 1 };
        method.Locals = [obj, delta]; method.ParameterLocals = [obj, delta]; method.AnalysisWarnings = [];
        var values = new Dictionary<string, IOperand> { ["X0"] = obj, ["X8"] = delta };
        if (scalarConstant is { } constant) values["X8"] = new Immediate(constant);
        List<Instruction> body = [];
        // Same shapes as IDA 0x1D95668..0x1D9567C, with X0/X8 and a 16-byte field offset.
        uint[] words = [0xFD400800, 0x0E040D01, floatArithmetic ? 0x0E21D400u : 0x0EA18400u, 0xFD000800];
        foreach (var word in words)
        {
            var decoded = Disassembler.Disassemble(BitConverter.GetBytes(word), (ulong)(0x1000 + body.Count * 4)).ToList();
            var lifted = new List<Instruction>();
            new NewArmV8InstructionSet().ConvertInstructionStatement(decoded[0], decoded, 0, lifted, [], method);
            foreach (var instruction in lifted)
            {
                var destination = instruction.Destination is Register register ? (Register?)register : null;
                for (var i = 0; i < instruction.Operands.Count; i++)
                {
                    if (destination != null && i == (instruction.IsCall ? 1 : 0)) continue;
                    if (instruction.Operands[i] is Register source) instruction.SetOperand(i, values[source.Name]);
                    else if (instruction.Operands[i] is MemoryOperand) instruction.SetOperand(i, new FieldReference(owner.Fields[0], obj, 16));
                }
                if (destination != null)
                {
                    var result = new LocalVariable("v" + body.Count, destination.Value);
                    instruction.SetOperand(instruction.IsCall ? 1 : 0, result); values[destination.Value.Name] = result;
                    method.Locals.Add(result);
                }
                instruction.Index = body.Count; body.Add(instruction);
            }
            if (word == 0xFD400800 && overwriteLane is { } lane)
                body.Add(new(body.Count, OpCode.Move, new FieldReference(owner.Fields[lane], obj, 16 + lane * 4), new Immediate(100)));
        }
        var store = body.Last(); body.Add(new(body.Count, OpCode.Return));
        method.ControlFlowGraph = new(body);
        return (method, store);
    }

    [TestCase(3, 11, 7u, 10, 18)]
    [TestCase(int.MaxValue, -1, 1u, int.MinValue, 0)]
    [TestCase(0, 1, 0x80000000u, int.MinValue, int.MinValue + 1)]
    public void DecodedIntegerBroadcastUpdatesBothCountersWithNativeWraparound(int first, int second, uint delta, int expectedFirst, int expectedSecond)
    {
        var (method, store) = Build();
        var idiom = VectorIdioms.All.Single(i => i.Name == "lane-expansion");
        var context = new MatchContext(method) { Current = store };
        Assert.That(idiom.Pattern.Match(store, context), Is.True);
        Assert.That(idiom.Rewrite(store, context), Is.True);
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        Assert.That(method.ControlFlowGraph!.Instructions.Any(i => i.IsCall && i.Operands[0] is MethodAnalysisContext { DeclaringType.FullName: IlGenerator.HelpersFullName }), Is.False);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var parameterType = run.GetParameters()[0].ParameterType; var obj = Activator.CreateInstance(parameterType)!;
        parameterType.GetField("advanced")!.SetValue(obj, first); parameterType.GetField("consumed")!.SetValue(obj, second);
        run.Invoke(null, [obj, delta]);
        Assert.That(parameterType.GetField("advanced")!.GetValue(obj), Is.EqualTo(expectedFirst));
        Assert.That(parameterType.GetField("consumed")!.GetValue(obj), Is.EqualTo(expectedSecond));
    }

    [TestCase(false), TestCase(true)]
    public void IntegerBroadcastDoesNotBecomeNumericFloatArithmetic(bool floatArithmetic)
    {
        var (method, store) = Build(floatFields: true, floatArithmetic: floatArithmetic);
        var idiom = VectorIdioms.All.Single(i => i.Name == "lane-expansion");
        var context = new MatchContext(method) { Current = store };
        Assert.That(idiom.Pattern.Match(store, context), Is.True);
        var before = method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(idiom.Rewrite(store, context), Is.False);
        Assert.That(method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }

    [TestCase(false), TestCase(true)]
    public void IntegerBroadcastRejectsMixedDestinationsAndFloatSources(bool separateSource)
    {
        var (method, store) = Build();
        var target = (FieldReference)store.Operands[0];
        if (separateSource)
        {
            var owner = target.Field.DeclaringType!;
            var first = new InjectedFieldAnalysisContext("floatFirst", _app.SystemTypes.SystemSingleType, FieldAttributes.Public, owner, 24);
            var second = new InjectedFieldAnalysisContext("floatSecond", _app.SystemTypes.SystemSingleType, FieldAttributes.Public, owner, 28);
            owner.Fields.AddRange([first, second]);
            method.ControlFlowGraph!.Instructions.First().SetOperand(1, new FieldReference(first, target.Local, 24));
        }
        else target.Field.DeclaringType!.Fields[1].FieldType = _app.SystemTypes.SystemSingleType;
        var idiom = VectorIdioms.All.Single(i => i.Name == "lane-expansion");
        var context = new MatchContext(method) { Current = store };
        Assert.That(idiom.Pattern.Match(store, context), Is.True);
        var before = method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(idiom.Rewrite(store, context), Is.False);
        Assert.That(method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }

    [TestCase(0, false), TestCase(1, false), TestCase(0, true), TestCase(1, true)]
    public void BroadcastKeepsTheValueReadBeforeAnInterveningFieldWrite(int overwrittenLane, bool acrossBlocks)
    {
        var (method, store) = Build(overwriteLane: overwrittenLane);
        if (acrossBlocks)
        {
            var body = method.ControlFlowGraph!.Instructions.ToList();
            body.Insert(1, new(-1, OpCode.Jump, body[1]));
            body.Insert(body.IndexOf(store), new(-1, OpCode.Jump, store));
            method.ControlFlowGraph = new(body);
            Assert.That(method.ControlFlowGraph.Blocks.Count, Is.GreaterThan(2));
        }
        AssertExecution(method, store, 7u, 10, 18);
    }

    [Test]
    public void BroadcastUsesOnlyTheLowWordOfAFoldedWideConstant()
    {
        var (method, store) = Build(scalarConstant: 0x100000007L);
        AssertExecution(method, store, 0u, 10, 18);
    }

    [Test]
    public void BroadcastCapturesAForwardedScalarFieldBeforeItChanges()
    {
        var (method, store) = Build();
        var target = (FieldReference)store.Operands[0];
        var body = method.ControlFlowGraph!.Instructions.ToList();
        var dup = body.Single(i => i.IsCall && i.Operands[0] is MethodAnalysisContext { Name: "SimdDUP1" });
        dup.SetOperand(2, target);
        body.Insert(body.IndexOf(dup) + 1, new(-1, OpCode.Move, target, new Immediate(100)));
        method.ControlFlowGraph = new(body);
        AssertExecution(method, store, 0u, 6, 14);
    }

    [Test]
    public void TakingAFieldAddressDoesNotInvalidateALoadTimeObjectSnapshot()
    {
        var (method, store) = Build(overwriteLane: 0);
        var body = method.ControlFlowGraph!.Instructions.ToList();
        var target = (FieldReference)store.Operands[0];
        var pointer = new LocalVariable("fieldPointer", new Register(null, "FIELD_POINTER"), new ByRefTypeAnalysisContext(_app.SystemTypes.SystemInt32Type));
        method.Locals.Add(pointer);
        body[1] = new(-1, OpCode.WriteMemory, _app.SystemTypes.SystemInt32Type, new MemoryOperand(pointer), new Immediate(100))
            { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) };
        body.Insert(1, new(-1, OpCode.Move, pointer, new AddressOf(target)));
        method.ControlFlowGraph = new(body);
        AssertExecution(method, store, 7u, 10, 18);
    }

    [Test]
    public void CopyOfAMultiplyDefinedRegisterCannotUseItsLaterDefinition()
    {
        var (method, store) = Build();
        var body = method.ControlFlowGraph!.Instructions.ToList();
        var loaded = (LocalVariable)body[0].Destination!;
        var copy = new LocalVariable("copied", new Register(null, "V2"));
        method.Locals.Add(copy);
        var add = body.Single(i => i.IsCall && i.Operands[0] is MethodAnalysisContext { Name: "SimdADD2" });
        add.SetOperand(2, copy);
        body.InsertRange(1, [new(-1, OpCode.Move, copy, loaded), new(-1, OpCode.Move, loaded, body[0].Operands[1])]);
        method.ControlFlowGraph = new(body);
        var idiom = VectorIdioms.All.Single(i => i.Name == "lane-expansion");
        var context = new MatchContext(method) { Current = store };
        Assert.That(idiom.Pattern.Match(store, context), Is.True);
        var before = method.ControlFlowGraph.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(idiom.Rewrite(store, context), Is.False);
        Assert.That(method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }

    [TestCase(0x1E270100u), TestCase(0x1E204020u)]
    public void AScalarFmovCannotDuplicateItsClearedUpperLane(uint word)
    {
        var (method, store) = Build();
        var body = method.ControlFlowGraph!.Instructions.ToList();
        var loaded = (LocalVariable)body[0].Destination!;
        loaded.Type = _app.SystemTypes.SystemInt32Type;
        var scalar = new LocalVariable("scalar", new Register(null, "SCALAR"), _app.SystemTypes.SystemInt32Type);
        method.Locals.Add(scalar);
        var decoded = Disassembler.Disassemble(BitConverter.GetBytes(word), 0x1000).ToList();
        var lifted = new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(decoded[0], decoded, 0, lifted, [], method);
        var move = lifted.Single(i => i.Destination is Register { Name: "V0" });
        Assert.That(move.IntegerToFloatBitMoveWidth == 32 || move.FloatingMoveWidth == 32, Is.True);
        move.SetOperands(loaded, scalar);
        body[0] = move;
        body.Insert(0, new(-1, OpCode.Move, scalar, new Immediate(5)));
        method.ControlFlowGraph = new(body);
        var idiom = VectorIdioms.All.Single(i => i.Name == "lane-expansion");
        var context = new MatchContext(method) { Current = store };
        Assert.That(idiom.Pattern.Match(store, context), Is.True);
        var before = method.ControlFlowGraph.Instructions.Select(i => i.ToString()).ToArray();
        Assert.That(idiom.Rewrite(store, context), Is.False);
        Assert.That(method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }

    [Test]
    public void BroadcastKeepsTheValueReadBeforeAMutatingCall()
    {
        var (method, store) = Build(overwriteLane: 0);
        var target = (FieldReference)store.Operands[0];
        var owner = target.Field.DeclaringType!;
        var mutate = ((InjectedTypeAnalysisContext)owner).InjectMethodContext("Mutate", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, owner);
        var write = method.ControlFlowGraph!.Instructions.Skip(1).First();
        write.OpCode = OpCode.CallVoid;
        write.SetOperands(mutate, target.Local);
        AssertExecution(method, store, 7u, 10, 18, harness =>
        {
            var mutation = harness.Method(mutate);
            var field = ((AsmResolver.DotNet.TypeDefinition)harness.Signature(owner).ToTypeDefOrRef()).Fields.Single(f => f.Name == "advanced");
            mutation.CilMethodBody = new();
            var il = mutation.CilMethodBody.Instructions;
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldc_I4, 100); il.Add(CilOpCodes.Stfld, field); il.Add(CilOpCodes.Ret);
        });
    }

    private void AssertExecution(MethodAnalysisContext method, Instruction store, uint delta, int expectedFirst, int expectedSecond,
        Action<AggregateExecutionHarness>? prepare = null)
    {
        var idiom = VectorIdioms.All.Single(i => i.Name == "lane-expansion");
        var context = new MatchContext(method) { Current = store };
        Assert.That(idiom.Pattern.Match(store, context), Is.True);
        Assert.That(idiom.Rewrite(store, context), Is.True);
        SsaSimplifier.Run(method);
        Simplifier.Simplify(method);
        DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var harness = new AggregateExecutionHarness(_app);
        prepare?.Invoke(harness);
        var run = harness.Emit(method).GetMethod("Run")!;
        var owner = run.GetParameters()[0].ParameterType; var obj = Activator.CreateInstance(owner)!;
        owner.GetField("advanced")!.SetValue(obj, 3); owner.GetField("consumed")!.SetValue(obj, 11);
        run.Invoke(null, [obj, delta]);
        Assert.That(owner.GetField("advanced")!.GetValue(obj), Is.EqualTo(expectedFirst));
        Assert.That(owner.GetField("consumed")!.GetValue(obj), Is.EqualTo(expectedSecond));
    }
}
