using System;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public static class NullGuardObserver
{
    public static int Calls;
    public static void Touch() => Calls++;
}

public class ExplicitNullGuardTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Load() => app = TestGameLoader.LoadSimple2019Game();

    [TestCase(false)] [TestCase(true)]
    public void NativeGuardThrowsBeforeDirectInstanceCallCanProduceSideEffects(bool reversed)
    {
        var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "NullGuard" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var callee = owner.InjectMethodContext("Touch", t.SystemVoidType, MethodAttributes.Public);
        var method = owner.InjectMethodContext("Run", t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, owner);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new(null, "X0"), owner) { ParameterIndex = 0 };
        var condition = new LocalVariable("isNull", new(null, "NULL"), t.SystemBooleanType);
        var exception = app.Assemblies.Select(a => a.GetTypeByFullName("System.NullReferenceException")).First(a => a != null)!;
        var throwing = new Instruction(4, OpCode.Throw, exception) { Address = 0x1020 };
        var compare = new Instruction(0, OpCode.CheckEqual, condition, reversed ? new Immediate(0) : input, reversed ? input : new Immediate(0))
            { IntegerComparisonWidth = 64, Address = 0x1000 };
        var branch = new Instruction(1, OpCode.ConditionalJump, throwing, condition) { Address = 0x1004 };
        var call = new Instruction(2, OpCode.CallVoid, callee, input) { CallArgumentLayout = CallArgumentLayout.Signature, Address = 0x1008 };
        method.ControlFlowGraph = new([compare, branch, call, new(3, OpCode.Return, new Immediate(1)), throwing]);
        method.Locals = [input, condition]; method.ParameterLocals = [input]; method.AnalysisWarnings = [];
        var before = method.ControlFlowGraph.Instructions.ToArray();
        InjectedCheckRemover.Run(method);
        Assert.That(branch.OpCode, Is.EqualTo(OpCode.ConditionalJump));
        Assert.That(method.ControlFlowGraph.Instructions, Is.EqualTo(before));
        var harness = new AggregateExecutionHarness(app); var target = harness.Method(callee);
        target.CilMethodBody = new CilMethodBody();
        target.CilMethodBody.Instructions.Add(CilOpCodes.Call, target.DeclaringModule!.DefaultImporter.ImportMethod(typeof(NullGuardObserver).GetMethod(nameof(NullGuardObserver.Touch))!));
        target.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var run = harness.Emit(method).GetMethod("Run")!;
        NullGuardObserver.Calls = 0;
        Assert.That(Assert.Throws<TargetInvocationException>(() => run.Invoke(null, [null]))!.InnerException, Is.TypeOf<NullReferenceException>());
        Assert.That(NullGuardObserver.Calls, Is.Zero);
        var value = System.Runtime.CompilerServices.RuntimeHelpers.GetUninitializedObject(run.GetParameters()[0].ParameterType);
        Assert.That(run.Invoke(null, [value]), Is.EqualTo(1));
        Assert.That(NullGuardObserver.Calls, Is.EqualTo(1));
    }
}
