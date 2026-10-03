using System;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public partial class StackHfaArgumentCaptureTests
{
    private Fixture IntegerStack()
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "IntegerStack", t.SystemValueTypeType,
            TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < 4; i++) owner.InjectFieldContext("Part" + i, t.SystemInt32Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var method = owner.InjectMethodContext("Flow", type, MethodAttributes.Public | MethodAttributes.Static, t.SystemUInt64Type, t.SystemUInt64Type);
        var callee = owner.InjectMethodContext("Observe", type, MethodAttributes.Public | MethodAttributes.Static,
            [.. Enumerable.Repeat(t.SystemUInt64Type, 8), type]);
        var inputs = new[] { new Register(null, "X0"), new Register(null, "X1") };
        method.ParameterOperands = [.. inputs];
        var stores = inputs.Select((value, i) => new Instruction(-1, OpCode.Move, new Register(null, $"stack_-{64 - i * 8:X}"), value)
            { Address = 0x2000, MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) }).ToList();
        var result = new Register(null, "RESULT");
        var call = new Instruction(-1, OpCode.Call, new System.Collections.Generic.List<IOperand> { callee, result }
            .Concat(Enumerable.Repeat<IOperand>(new Immediate(0), 8)).Append(new Register(null, "stack_-40")).ToList());
        var f = new Fixture(method, callee, call, stores,
            [.. stores, new(-1, OpCode.Move, inputs[0], new Immediate(123)), call, new(-1, OpCode.Return, result)], 8, 2);
        method.AnalysisWarnings = []; Refresh(f); return f;
    }

    [TestCase(false)] [TestCase(true)]
    public void StackedIntegerPairSurvivesSourceClobberAndDeadCodeRemoval(bool simdSlice)
    {
        var f = IntegerStack();
        if (simdSlice)
            for (var lane = 0; lane < 2; lane++)
            { f.Stores[lane].NativeMemoryAccess = null; f.Stores[lane].NativeMemoryLane = new(16, lane * 8, 8, false); }
        Assert.That(StackHfaArgumentCapture.Run(f.Method, new Arm64CallingConventionResolver()), Is.True);
        Assert.That(StackHfaArgumentCapture.Run(f.Method, new Arm64CallingConventionResolver()), Is.False);
        SsaForm.Build(f.Method); LocalVariables.CreateAll(f.Method);
        foreach (var p in f.Method.ParameterLocals) p.Type = _app.SystemTypes.SystemUInt64Type;
        foreach (var i in f.Method.ControlFlowGraph!.Instructions.Where(i => i.MemoryAccessSize == 8))
            if (i.Destination is LocalVariable local) local.Type = _app.SystemTypes.SystemUInt64Type;
        ((LocalVariable)f.Call.Destination!).Type = f.Callee.ReturnType;
        Assert.That(IntegerPairArgumentRecovery.LowerPacks(f.Method), Is.True);
        SsaSimplifier.Run(f.Method); SsaForm.Remove(f.Method); DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        var harness = new AggregateExecutionHarness(_app);
        var target = harness.Method(f.Callee); target.CilMethodBody = new CilMethodBody();
        target.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg, target.Parameters[8]); target.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Method).GetMethod("Flow")!;
        Assert.That(AggregateExecutionHarness.Flatten(run.Invoke(null, [0xFFFFFFFF80000000UL, 0x7FFFFFFF12345678UL])!),
            Is.EqualTo(new object[] { int.MinValue, -1, 0x12345678, int.MaxValue }));
    }

    [TestCase("missing")] [TestCase("overlap")] [TestCase("ordered")] [TestCase("floating")] [TestCase("escape")]
    public void IntegerStackRequiresTwoCompleteUnclobberedLanes(string kind)
    {
        var f = IntegerStack(); var at = f.Body.IndexOf(f.Call);
        switch (kind)
        {
            case "missing": f.Body.Remove(f.Stores[1]); break;
            case "overlap": f.Body.Insert(at, new(-1, OpCode.Move, new Register(null, "stack_-3C"), new Immediate(0))
                { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) }); break;
            case "ordered": f.Stores[1].NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "floating": f.Stores[1].NativeMemoryAccess = new(8, 64, false, true, false); break;
            case "escape": f.Body.Insert(at, new(-1, OpCode.Move, new Register(null, "X8"), new AddressOf(new Register(null, "stack_-40")))); break;
        }
        Refresh(f);
        Assert.That(StackHfaArgumentCapture.Run(f.Method, new Arm64CallingConventionResolver()), Is.False);
        Assert.That(f.Method.ControlFlowGraph!.Instructions.Any(i => i.OpCode == OpCode.PackIntegerPair), Is.False);
    }
}
