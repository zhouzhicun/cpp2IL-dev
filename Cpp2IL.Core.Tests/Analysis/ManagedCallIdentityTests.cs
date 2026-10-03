using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
namespace Cpp2IL.Core.Tests.Analysis;
public class ManagedCallIdentityTests
{
    [Test]
    public void UnrelatedNativeAddressCannotBorrowAConstantMethodInfo()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var type = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "Identity", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var caller = type.InjectMethodContext("Run", app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var represented = app.SystemTypes.SystemObjectType.Methods.Single(m => m.Name == ".ctor" && m.Parameters.Count == 0);
        var receiver = new LocalVariable("receiver", new Register(null, "X0"), app.SystemTypes.SystemObjectType);
        var target = new Immediate(0x7ffffffa);
        var call = new Instruction(0, OpCode.CallVoid, target, receiver, new RuntimeMethodInfoAnalysisContext(represented, app.Assemblies.First()));
        caller.ControlFlowGraph = new([call, new(1, OpCode.Return)]);
        Assert.That(MetadataResolver.ResolveCallsViaMethodInfo(caller), Is.False);
        Assert.That(call.Operands[0], Is.EqualTo(target));
    }
}
