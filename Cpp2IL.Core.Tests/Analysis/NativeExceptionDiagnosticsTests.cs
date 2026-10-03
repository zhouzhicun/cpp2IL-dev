using System.Linq;
using System.Reflection;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeExceptionDiagnosticsTests
{
    [TestCase(0UL)] [TestCase(1UL)]
    public void CleanupAndCatchRegionsRemainVisibleAfterOrdinaryCfgPruning(ulong action)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "LostHandler" + action,
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", app.SystemTypes.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static);
        method.NativeUnwindInfo = new(0, 0x1000, 0x1100, 0x2000, [new(0x1004, 0x1008, 0x1080, action)], null);
        method.ControlFlowGraph = new([new(0, OpCode.Return, new Immediate(7)) { Address = 0x1040 }]);
        method.ParameterLocals = []; method.Locals = [];
        var harness = new AggregateExecutionHarness(app);
        var definition = harness.Method(method);
        for (var n = 0; n < 2; n++)
        {
            IlGenerator.GenerateIl(method, definition);
            var body = definition.CilMethodBody!;
            Assert.That(body.Instructions[0].OpCode, Is.EqualTo(CilOpCodes.Ldstr));
            Assert.That(body.Instructions[0].Operand?.ToString(), Does.Contain("offset: 0x1080").And.Contain("[0x1004,0x1008)"));
            Assert.That(body.Instructions[1].OpCode, Is.EqualTo(CilOpCodes.Call));
            Assert.That(body.Instructions.Count(i => i.OpCode == CilOpCodes.Call), Is.EqualTo(1));
            Assert.That(body.Instructions.Last().OpCode, Is.EqualTo(CilOpCodes.Ret));
            Assert.That(body.MaxStack, Is.GreaterThanOrEqualTo(1));
            Assert.That(method.AnalysisWarnings, Has.Count.EqualTo(1));
            Assert.That(body.ExceptionHandlers, Is.Empty, "Reporting missing EH is not a claim that catch/finally was recovered.");
        }
    }

    [Test] public void PlainUnwindAndNoLandingPadTablesDoNotInventHandlers()
    {
        Assert.That(NativeExceptionDiagnostics.Describe(0x1000, null, null), Is.Null);
        Assert.That(NativeExceptionDiagnostics.Describe(0x1000, new(0, 0x1000, 0x1100, 0, [], null), null), Is.Null);
        Assert.That(NativeExceptionDiagnostics.Describe(0x1000, new(0, 0x1000, 0x1100, 0x2000,
            [new(0x1004, 0x1008, 0, 0)], null), null), Is.Null);
    }

    [Test] public void IncompleteUnwindOrLsdaCannotBeMistakenForAnEmptyHandlerTable()
    {
        Assert.That(NativeExceptionDiagnostics.Describe(0x1234, null, "overlapping FDE coverage"), Does.Contain("0x1234").And.Contain("overlapping"));
        Assert.That(NativeExceptionDiagnostics.Describe(0x1000, new(0, 0x1000, 0x1100, 0x2345, [], "truncated table"), null),
            Does.Contain("0x2345").And.Contain("truncated table"));
    }
}
