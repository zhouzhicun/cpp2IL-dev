using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class OrderedFloatingComparisonTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    [Test, Combinatorial]
    public void OrderedComparisonsRejectNaNInEitherOperand([Values] bool single, [Values] bool greater)
    {
        var t = _app.SystemTypes; var scalar = single ? t.SystemSingleType : t.SystemDoubleType;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Ordered" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemBooleanType, MethodAttributes.Public | MethodAttributes.Static, scalar, scalar);
        var args = method.Parameters.Select((p, i) => new LocalVariable(p.ParameterName, new Register(null, "V" + i), scalar)).ToArray();
        var result = new LocalVariable("result", new Register(null, "RESULT"), t.SystemBooleanType);
        method.ParameterLocals = [.. args]; method.Locals = [.. args, result]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([new(0, greater ? OpCode.CheckGreaterOrEqual : OpCode.CheckLessOrEqual, result, args[0], args[1]), new(1, OpCode.Return, result)]);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;
        double[] values = [double.NaN, double.PositiveInfinity, double.NegativeInfinity, -0d, 0d, -1d, 1d];
        foreach (var a in values)
        foreach (var b in values)
        {
            object left = single ? (object)(float)a : a; object right = single ? (object)(float)b : b;
            Assert.That(run.Invoke(null, [left, right]), Is.EqualTo(greater ? a >= b : a <= b));
        }
    }
}
