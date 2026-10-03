using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class FirstStructArrayFieldTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    [TestCase(true, false)] [TestCase(false, false)]
    [TestCase(true, true)] [TestCase(false, true)]
    public void HfaPackReadsFirstFieldFromTheSameElementAsTheOtherLanes(bool scaledSnapshot, bool lowerBeforeArrayRecovery)
    {
        var t = _app.SystemTypes;
        var vector = MetadataQueryIndex.GetOrCreate(_app).FindType("UnityEngine.Vector4")!;
        var arrayType = new SzArrayTypeAnalysisContext(vector);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "ArrayFirst" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", vector, MethodAttributes.Public | MethodAttributes.Static, arrayType, t.SystemInt64Type);
        var array = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "ARRAY"), arrayType) { ParameterIndex = 0 };
        var index = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "INDEX"), t.SystemInt64Type) { ParameterIndex = 1 };
        var shifted = new LocalVariable("shifted", new Register(null, "SHIFT"), t.SystemInt64Type);
        var result = new LocalVariable("result", new Register(null, "RESULT"), vector);
        var shift = new Instruction(0, OpCode.ShiftLeft, shifted, index, new Immediate(4)) { IntegerShiftWidth = 64 };
        var pack = new Instruction(1, OpCode.PackFloatAggregate, new IOperand[] { result, vector }.Concat(
            Enumerable.Range(0, 4).Select(n => (IOperand)new MemoryOperand(array, scaledSnapshot ? shifted : index, 32 + 4 * n, scaledSnapshot ? 1 : 16))).ToList());
        var instructions = new System.Collections.Generic.List<Instruction> { shift };
        var lanes = new System.Collections.Generic.List<LocalVariable>();
        if (lowerBeforeArrayRecovery)
            for (var n = 0; n < 4; n++)
            {
                var lane = new LocalVariable("lane" + n, new Register(null, "LANE" + n));
                lanes.Add(lane);
                instructions.Add(new(-1, OpCode.Move, lane, pack.Operands[n + 2])
                    { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, true, false) });
                pack.SetOperand(n + 2, lane);
            }
        instructions.Add(pack); instructions.Add(new(2, OpCode.Return, result));
        method.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        method.ParameterLocals = [array, index]; method.Locals = [array, index, shifted, result]; method.AnalysisWarnings = [];
        method.Locals.AddRange(lanes);
        if (lowerBeforeArrayRecovery)
        {
            Assert.That(HfaValueRecovery.Run(method), Is.True);
            Simplifier.Simplify(method);
        }
        ArrayRecovery.Run(method);
        if (!lowerBeforeArrayRecovery)
        {
            Assert.That(pack.Operands.Skip(2).All(o => o is FieldReference), Is.True);
            Assert.That(HfaValueRecovery.Run(method), Is.True);
        }
        Assert.That(method.ControlFlowGraph.Instructions.SelectMany(i => i.Operands).OfType<MemoryOperand>(), Is.Empty);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        var arrayValue = Array.CreateInstance(element, 3);
        for (var e = 0; e < 3; e++)
        {
            var value = Activator.CreateInstance(element)!;
            var fields = element.GetFields(BindingFlags.Public | BindingFlags.Instance);
            for (var n = 0; n < 4; n++) fields[n].SetValue(value, e * 10f + n + 0.25f);
            arrayValue.SetValue(value, e);
        }
        for (var e = 0; e < 3; e++)
            Assert.That(AggregateExecutionHarness.Flatten(run.Invoke(null, [arrayValue, (long)e])!).ToArray(),
                Is.EqualTo(Enumerable.Range(0, 4).Select(n => (object)(e * 10f + n + 0.25f)).ToArray()));
    }
}
