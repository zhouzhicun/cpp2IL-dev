using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class IterationDiagnosticsTests
{
    private MethodAnalysisContext _method = null!;
    [OneTimeSetUp]
    public void Load()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Iterations", "Subject",
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        _method = owner.InjectMethodContext("Run", app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static);
    }

    [TestCase(2)] [TestCase(30)]
    public void FinalUnchangedSweepAtLimitIsConverged(int limit)
    {
        using var iterations = new IterationDiagnostics(_method, "test", limit);
        for (var i = 1; i < limit; i++)
        { iterations.BeginRound(); iterations.Rule(true, "producer"); iterations.EndRound(true); }
        iterations.BeginRound(); iterations.EndRound(false);
        Assert.DoesNotThrow(iterations.AtExistingCap);
        Assert.That(iterations.Rounds, Is.EqualTo(limit));
        Assert.That(iterations.ChangedRounds, Is.EqualTo(limit - 1));
    }

    [TestCase(2)] [TestCase(30)]
    public void StillChangingFailsBeforeExecutingAnExtraSweep(int limit)
    {
        using var iterations = new IterationDiagnostics(_method, "test", limit);
        for (var i = 0; i < limit; i++)
        { iterations.BeginRound(); iterations.Rule(true, "oscillating-rule"); iterations.EndRound(true); }
        var failure = Assert.Throws<DecompilerException>(iterations.BeginRound)!;
        Assert.That(failure.Message, Does.Contain($"completed {limit} sweeps").And.Contain("oscillating-rule").And.Contain("0x"));
        Assert.That(iterations.Rounds, Is.EqualTo(limit));
    }

    [Test]
    public void NestedSolverHasItsOwnBudgetAndRestoresParent()
    {
        using var parent = new IterationDiagnostics(_method, "outer", 2);
        parent.BeginRound();
        using (var child = new IterationDiagnostics(_method, "inner", 1))
        { child.BeginRound(); child.EndRound(false); Assert.That(child.Rounds, Is.EqualTo(1)); }
        IterationDiagnostics.Changed("parent-rule"); parent.EndRound(true);
        parent.BeginRound(); parent.EndRound(false);
        Assert.That(parent.Rounds, Is.EqualTo(2));
        Assert.That(parent.ChangedRounds, Is.EqualTo(1));
    }

    [TestCase("0")] [TestCase("-1")] [TestCase("nonsense")]
    public void InvalidConfiguredBudgetIsRejected(string value)
    {
        const string name = "CPP2IL_TEST_ITERATION_LIMIT";
        try
        {
            Environment.SetEnvironmentVariable(name, value);
            Assert.Throws<ArgumentException>(() => IterationDiagnostics.Limit(name, 16));
        }
        finally { Environment.SetEnvironmentVariable(name, null); }
    }
}
