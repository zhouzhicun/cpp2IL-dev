using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class LibmRemainderTests
{
    [TestCase(true)] [TestCase(false)]
    public void FloatingRemainderMatchesManagedPercentIncludingSignedZeroAndNonFiniteValues(bool single)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var type = single ? t.SystemSingleType : t.SystemDoubleType;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "Remainder" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", type, MethodAttributes.Public | MethodAttributes.Static, type, type);
        var args = method.Parameters.Select((p,i) => new LocalVariable(p.ParameterName, new Register(null,"V"+i), type) { ParameterIndex=i }).ToArray();
        var result = new LocalVariable("result", new Register(null,"RESULT"), type);
        var operation = LibmIntrinsics.Remainder(single ? "fmodf" : "fmod")!;
        operation.SetOperands(result, args[0], args[1]);
        method.Locals = [..args, result]; method.ParameterLocals = [..args]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([operation, new(1, OpCode.Return, result)]);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        double[] values = [0d, -0d, 1d, -1d, 7.5d, -7.5d, double.PositiveInfinity, double.NegativeInfinity, double.NaN, 0.3d];
        foreach (var a in values) foreach (var b in values)
        {
            object left = single ? (object)(float)a : a; object right = single ? (object)(float)b : b;
            var actual = run.Invoke(null, [left,right])!;
            var expected = single ? (double)((float)a % (float)b) : a % b;
            if (double.IsNaN(expected)) Assert.That(Convert.ToDouble(actual), Is.NaN);
            else if (single) Assert.That(BitConverter.SingleToInt32Bits((float)actual), Is.EqualTo(BitConverter.SingleToInt32Bits((float)expected)));
            else Assert.That(BitConverter.DoubleToInt64Bits((double)actual), Is.EqualTo(BitConverter.DoubleToInt64Bits(expected)));
        }
    }

    [TestCase("remainder")] [TestCase("remainderf")] [TestCase("modf")] [TestCase(null)]
    public void DifferentRoundingOrOutputContractsAreNotTreatedAsPercent(string? import)
        => Assert.That(LibmIntrinsics.Remainder(import), Is.Null);
}
