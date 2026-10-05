using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

[NonParallelizable]
public class ModfFrameOutputTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    private (InjectedMethodAnalysisContext Method, List<Instruction> Body) Lift(bool single, bool oldAggregate = false,
        bool twice = false, bool knownFrame = true, bool fraction = false, bool spillFraction = false)
    {
        const ulong target = 0x800;
        var scalar = single ? _app.SystemTypes.SystemSingleType : _app.SystemTypes.SystemDoubleType;
        var vector = _app.AllTypes.First(t => t.FullName == "UnityEngine.Vector3");
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "ModfFrame" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var parameters = new List<TypeAnalysisContext> { scalar };
        if (twice) parameters.Add(scalar);
        if (oldAggregate) parameters.Add(vector);
        var method = owner.InjectMethodContext("Run", scalar, MethodAttributes.Public | MethodAttributes.Static, parameters.ToArray());
        method.ParameterOperands = [new Register(null, "V0")];
        if (twice) method.ParameterOperands.Add(new Register(null, "V1"));
        if (oldAggregate) method.ParameterOperands.Add(new Register(null, "OLD_AGGREGATE"));
        method.AnalysisWarnings = [];
        _app.PutExtraData("Arm64ImportNames", new ConcurrentDictionary<ulong, string?>([new(target, single ? "modff" : "modf")]));
        // Some stripped fixtures retain only a subset of Math. Bind the same signature
        // search as the lifter without requiring a particular game to keep Truncate.
        if (NewArmV8InstructionSet.FindMathMethod(method, "Truncate", 1, single) == null)
        {
            var math = _app.AllTypes.First(t => t.FullName == "System.Math");
            math.Methods.Add(new InjectedMethodAnalysisContext(math, "Truncate", _app.SystemTypes.SystemDoubleType,
                MethodAttributes.Public | MethodAttributes.Static, [_app.SystemTypes.SystemDoubleType]));
        }
        var words = new List<uint> { 0xD10083FFU }; // SUB SP,SP,#32
        if (twice) words.Add(single ? 0x1E204028U : 0x1E604028U); // FMOV S8,S1 / D8,D1
        void EmitCall()
        {
            if (knownFrame) words.Add(0x910023E0U); // ADD X0,SP,#8
            words.Add(0x94000000U | (uint)((target - (ulong)words.Count * 4) / 4));
        }
        EmitCall();
        if (twice)
        {
            words.Add(single ? 0x1E204100U : 0x1E604100U); // FMOV S0,S8 / D0,D8
            EmitCall();
        }
        if (!fraction) words.Add(single ? 0xBD400BE0U : 0xFD4007E0U); // LDR S0/D0,[SP,#8]
        if (spillFraction)
        {
            words.Add(0x3D8007E0U); // STR Q0,[SP,#16]
            words.Add(single ? 0xBD4013E0U : 0xFD400BE0U); // LDR S0/D0,[SP,#16]
        }
        words.Add(0x910083FFU); // ADD SP,SP,#32
        words.Add(0xD65F03C0U);
        var bytes = words.SelectMany(BitConverter.GetBytes).ToArray();
        method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, 0).ToList();
        var body = new List<Instruction>();
        var lifter = new NewArmV8InstructionSet();
        for (var index = 0; index < native.Count; index++)
            lifter.ConvertInstructionStatement(native[index], native, index, body, [], method);
        foreach (var branch in body.Where(i => i.OpCode is OpCode.Jump or OpCode.ConditionalJump && i.Operands[0] is Immediate))
            branch.SetOperand(0, body.First(i => i.Address == ((Immediate)branch.Operands[0]).UnsignedValue));
        if (oldAggregate)
        {
            // A prior complete aggregate return occupied the same frame region. Its bytes
            // must not become the scalar out value merely because the physical slot matches.
            body.Insert(1, new(-1, OpCode.Move, new StackOffset(8), new Register(null, "OLD_AGGREGATE"))
                { AggregateStoreSize = 12 });
        }
        for (var index = 0; index < body.Count; index++) body[index].Index = index;
        return (method, body);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void OutAddressIsCapturedBeforeTheSyntheticCallWithItsCompleteStoreWidth(bool single)
    {
        var (_, body) = Lift(single);
        var call = body.Single(i => i.OpCode == OpCode.Call);
        var store = body.Single(i => i.Destination is MemoryOperand);
        var captured = (Register)((MemoryOperand)store.Destination!).Base!;
        var copy = body.Single(i => i.Destination is Register r && r.Name == captured.Name);
        Assert.That(copy.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(copy.IntegerMoveWidth, Is.EqualTo(64));
        Assert.That(((Register)copy.Operands[1]).Name, Is.EqualTo("X0"));
        Assert.That(captured.Name.StartsWith("X", StringComparison.Ordinal), Is.False);
        Assert.That(body.IndexOf(copy), Is.LessThan(body.IndexOf(call)));
        Assert.That(body.IndexOf(call), Is.LessThan(body.IndexOf(store)));
        Assert.That(copy.Address, Is.EqualTo(call.Address));
        Assert.That(store.Address, Is.EqualTo(call.Address));
        Assert.That(store.AggregateStoreSize, Is.EqualTo(single ? 4 : 8));
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void TheOutWriteDefinesTheScalarFrameVersionBeforeSsa(bool single, bool oldAggregate)
    {
        var (method, body) = Lift(single, oldAggregate);
        var store = body.Single(i => i.Destination is MemoryOperand);
        var read = body.Single(i => i.NativeMemoryAccess is { Floating: true } && i.Operands[1] is StackOffset);
        method.ControlFlowGraph = new ISILControlFlowGraph(body);
        StackAnalyzer.Analyze(method);
        FramePointerDereference.Run(method);
        Assert.That(store.Destination, Is.TypeOf<Register>());
        Assert.That(((Register)store.Destination!).Name, Is.EqualTo("stack_-18"));
        Assert.That(store.AggregateStoreSize, Is.EqualTo(single ? 4 : 8));
        method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method);
        Assert.That(read.Operands[1], Is.EqualTo(store.Destination), "The load must read the out write, not the old aggregate version.");
        Assert.That(method.ControlFlowGraph.Instructions.Contains(store), Is.True);
    }

    [TestCase(false)]
    [TestCase(true)]
    public void AnUnknownOutPointerDoesNotBecomeAnInventedFrameSlot(bool single)
    {
        var (method, body) = Lift(single, knownFrame: false);
        var store = body.Single(i => i.Destination is MemoryOperand);
        method.ControlFlowGraph = new ISILControlFlowGraph(body);
        StackAnalyzer.Analyze(method);
        FramePointerDereference.Run(method);
        Assert.That(store.Destination, Is.TypeOf<MemoryOperand>());
        Assert.That(store.AggregateStoreSize, Is.EqualTo(single ? 4 : 8));
    }

    [TestCase(false, false)]
    [TestCase(false, true)]
    [TestCase(true, false)]
    [TestCase(true, true)]
    public void ClrReadsTheLatestIntegralOutputAfterFrameReuse(bool oldAggregate, bool twice)
    {
        var (method, body) = Lift(false, oldAggregate, twice);
        var truncate = (MethodAnalysisContext)body.First(i => i.OpCode == OpCode.Call).Operands[0];
        var harness = new AggregateExecutionHarness(_app);
        var bound = harness.Method(truncate);
        bound.CilMethodBody = new CilMethodBody();
        bound.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        bound.CilMethodBody.Instructions.Add(CilOpCodes.Call,
            bound.DeclaringModule!.DefaultImporter.ImportMethod(typeof(Math).GetMethod("Truncate", [typeof(double)])!));
        bound.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        method.ControlFlowGraph = new ISILControlFlowGraph(body);
        StackAnalyzer.Analyze(method);
        FramePointerDereference.Run(method);
        method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method);
        LocalVariables.CreateAll(method);
        LocalVariables.ResolveTypesAndFields(method);
        DeadCodeEliminator.Run(method);
        SsaForm.Remove(method);
        CopyCoalescer.Run(method);
        LocalVariables.RemoveUnused(method);
        var run = harness.Emit(method).GetMethod("Run")!;
        double[] samples = [0, -0d, 0.5, -0.5, 1.5, -2.5, 123.75, -123.75, double.PositiveInfinity, double.NegativeInfinity, double.NaN];
        foreach (var sample in samples)
        {
            var arguments = new List<object> { twice ? 91.75d : sample };
            if (twice) arguments.Add(sample);
            if (oldAggregate) arguments.Add(Activator.CreateInstance(run.GetParameters()[^1].ParameterType)!);
            var result = (double)run.Invoke(null, arguments.ToArray())!;
            if (double.IsNaN(sample)) Assert.That(result, Is.NaN);
            else Assert.That(BitConverter.DoubleToInt64Bits(result), Is.EqualTo(BitConverter.DoubleToInt64Bits(Math.Truncate(sample))));
        }
    }

    [TestCase(false, false, false)]
    [TestCase(false, true, false)]
    [TestCase(true, false, false)]
    [TestCase(true, true, false)]
    [TestCase(false, true, true)]
    [TestCase(true, true, true)]
    public void ClrPreservesTheFractionAndIntegralForAllFloatingClasses(bool single, bool fraction, bool spillFraction)
    {
        var (method, body) = Lift(single, fraction: fraction, spillFraction: spillFraction);
        var truncate = (MethodAnalysisContext)body.First(i => i.OpCode == OpCode.Call).Operands[0];
        var harness = new AggregateExecutionHarness(_app);
        var bound = harness.Method(truncate);
        bound.CilMethodBody = new CilMethodBody();
        bound.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        var mathType = truncate.ReturnType.FullName == "System.Single" ? typeof(MathF) : typeof(Math);
        var argType = truncate.ReturnType.FullName == "System.Single" ? typeof(float) : typeof(double);
        bound.CilMethodBody.Instructions.Add(CilOpCodes.Call,
            bound.DeclaringModule!.DefaultImporter.ImportMethod(mathType.GetMethod("Truncate", [argType])!));
        bound.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        method.ControlFlowGraph = new ISILControlFlowGraph(body);
        StackAnalyzer.Analyze(method);
        FramePointerDereference.Run(method);
        method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method);
        LocalVariables.CreateAll(method);
        LocalVariables.ResolveTypesAndFields(method);
        DeadCodeEliminator.Run(method);
        SsaForm.Remove(method);
        CopyCoalescer.Run(method);
        LocalVariables.RemoveUnused(method);
        // Revisit liveness after the no-longer-used out-address snapshot disappears.
        // Its conservative escape range must not retain an unread high Q spill forever.
        DeadCodeEliminator.RunWithLocalStores(method);
        LocalVariables.RemoveUnused(method);
        Assert.That(method.ControlFlowGraph.Instructions.Any(i => i.OpCode == OpCode.ReadCallResult), Is.False,
            "the test reads only the defined low S/D result; the unspecified high half is dead");
        var run = harness.Emit(method).GetMethod("Run")!;
        // Use remainder as an independent finite-value oracle, including signed zero;
        // modf additionally returns signed zero for infinite inputs.
        double[] samples = [0, -0d, 0.5, -0.5, 1, -1, 1.5, -2.5, 123.75, -123.75,
            double.Epsilon, -double.Epsilon, float.Epsilon, -float.Epsilon,
            Math.BitDecrement(1d), Math.BitIncrement(1d), MathF.BitDecrement(1f), MathF.BitIncrement(1f),
            Math.ScaleB(1d, 52), -Math.ScaleB(1d, 52), double.MaxValue, -double.MaxValue,
            float.MaxValue, -float.MaxValue, double.PositiveInfinity, double.NegativeInfinity, double.NaN,
            BitConverter.Int64BitsToDouble(0x7ff8000000000123), BitConverter.Int64BitsToDouble(unchecked((long)0xfff8000000000456))];
        foreach (var raw in samples)
        {
            var value = single ? (double)(float)raw : raw;
            object argument = single ? (object)(float)value : value;
            var actual = Convert.ToDouble(run.Invoke(null, [argument]));
            var expected = fraction ? double.IsInfinity(value) ? Math.CopySign(0d, value) : value % 1d : Math.Truncate(value);
            if (double.IsNaN(expected)) Assert.That(actual, Is.NaN);
            else Assert.That(BitConverter.DoubleToInt64Bits(actual), Is.EqualTo(BitConverter.DoubleToInt64Bits(expected)),
                $"single={single}, fraction={fraction}, input={value:R}");
        }
        Assert.That(method.AnalysisWarnings, Is.Empty);
    }

    [TestCase(false)] [TestCase(true)]
    public void ModfDefinesTheLowReturnAliasAndClobbersTheUnspecifiedHighHalf(bool single)
    {
        var (_, body) = Lift(single, fraction: true, spillFraction: true);
        var low = body.First(i => i.Destination is Register { Name: "V0_L" });
        var high = body.First(i => i.Destination is Register { Name: "V0_H" });
        Assert.That(low.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(low.NativeMemoryLane, Is.EqualTo(new NativeMemoryLane(16, 0, single ? 4 : 8, false)));
        Assert.That(low.FloatingMoveWidth, Is.Zero);
        Assert.That(high.OpCode, Is.EqualTo(OpCode.ReadCallResult));
        Assert.That(high.NativeMemoryLane, Is.EqualTo(new NativeMemoryLane(16, 8, 8, false)));
        var join = body.Last(i => i.OpCode == OpCode.Nop);
        Assert.That(body.IndexOf(low), Is.GreaterThan(body.IndexOf(join)));
        Assert.That(body.IndexOf(high), Is.GreaterThan(body.IndexOf(join)));
    }

    [Test]
    public void SeparateExpansionsAtTheSameNativeAddressKeepDistinctBranchTargets()
    {
        var (method, first) = Lift(false, fraction: true);
        var native = Disassembler.Disassemble(method.RawBytes.ToArray(), 0).ToList();
        var callIndex = native.FindIndex(i => i.Mnemonic == Arm64Mnemonic.BL);
        var second = new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[callIndex], native, callIndex, second, [], method);
        foreach (var branch in second.Where(i => i.OpCode is OpCode.Jump or OpCode.ConditionalJump))
        {
            Assert.That(branch.Operands[0], Is.TypeOf<Instruction>());
            var target = (Instruction)branch.Operands[0];
            Assert.That(second.Contains(target), Is.True);
            Assert.That(first.Contains(target), Is.False);
            Assert.That(first.Any(i => i.Address == target.Address), Is.True,
                "native VA is intentionally repeated; branch identity must still select this expansion");
        }
    }
}
