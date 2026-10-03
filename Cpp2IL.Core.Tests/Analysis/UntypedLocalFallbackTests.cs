using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class UntypedLocalFallbackTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase(false)] [TestCase(true)]
    public void NullComparisonDoesNotMakeAnUnknownCallResultAnInteger(bool callResult)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Fallback", "Flow", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var value = new LocalVariable("value", new Register(null, "X0"));
        var flag = new LocalVariable("flag", new Register(null, "TEMP"));
        var instructions = new System.Collections.Generic.List<Instruction>();
        if (callResult) instructions.Add(new(0, OpCode.IndirectCall, new Immediate(0x1000), value));
        instructions.Add(new(1, OpCode.Move, value, new Immediate(0)));
        instructions.Add(new(2, OpCode.CheckNotEqual, flag, value, new Immediate(0)));
        method.ControlFlowGraph = new(instructions);
        UntypedLocalFallback.Run(method);
        Assert.That(value.Type, Is.Null);
        Assert.That(flag.Type, Is.SameAs(_app.SystemTypes.SystemBooleanType));
    }
}
