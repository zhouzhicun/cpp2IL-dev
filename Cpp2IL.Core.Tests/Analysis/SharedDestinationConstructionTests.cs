using System;
using System.Linq;
using System.Reflection;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class SharedDestinationConstructionTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private (MethodAnalysisContext Method, MethodAnalysisContext Constructor, Instruction[] Body, LocalVariable Result) Build()
    {
        var t = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "BranchValue" + Guid.NewGuid().ToString("N"), t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("X", t.SystemInt32Type, FieldAttributes.Public).Offset = 0;
        owner.InjectFieldContext("Y", t.SystemInt32Type, FieldAttributes.Public).Offset = 4;
        var ctor = owner.InjectMethodContext(".ctor", t.SystemVoidType, MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RTSpecialName, t.SystemInt32Type, t.SystemInt32Type);
        var method = owner.InjectMethodContext("Run", owner, MethodAttributes.Public | MethodAttributes.Static, t.SystemBooleanType, t.SystemInt32Type, t.SystemInt32Type, t.SystemInt32Type, t.SystemInt32Type);
        var args = method.Parameters.Select((p, n) => new LocalVariable(p.ParameterName, new Register(null, "ARG" + n), p.ParameterType) { ParameterIndex = n }).ToArray();
        var result = new LocalVariable("joined", new Register(null, "JOINED"), owner);
        var first = new Instruction(1, OpCode.Newobj, result, owner);
        var second = new Instruction(4, OpCode.Newobj, result, owner);
        var ret = new Instruction(6, OpCode.Return, result);
        Instruction[] body = [new(0, OpCode.ConditionalJump, second, args[0]), first, new(2, OpCode.CallVoid, ctor, result, args[1], args[2]), new(3, OpCode.Jump, ret), second, new(5, OpCode.CallVoid, ctor, result, args[3], args[4]), ret];
        method.ControlFlowGraph = new(body.ToList()); method.ParameterLocals = args.ToList(); method.Locals = args.Append(result).ToList(); method.AnalysisWarnings = [];
        return (method, ctor, body, result);
    }

    [Test]
    public void BothBranchesConstructTheirOwnArgumentsIntoTheSharedDestination()
    {
        var f = Build();
        Assert.That(ObjectConstructionRecovery.Run(f.Method), Is.True);
        Assert.That(f.Body[1].OpCode, Is.EqualTo(OpCode.ConstructObject));
        Assert.That(f.Body[4].OpCode, Is.EqualTo(OpCode.ConstructObject));
        Assert.That(f.Body[2].OpCode, Is.EqualTo(OpCode.Nop));
        Assert.That(f.Body[5].OpCode, Is.EqualTo(OpCode.Nop));
        var harness = new AggregateExecutionHarness(_app); var constructor = harness.Constructor(f.Constructor);
        var il = constructor.CilMethodBody!.Instructions; il.Clear();
        foreach (var (field, index) in constructor.DeclaringType!.Fields.Select((field, index) => (field, index)))
        {
            il.Add(CilOpCodes.Ldarg_0); il.Add(CilOpCodes.Ldarg, constructor.Parameters[index]); il.Add(CilOpCodes.Stfld, field);
        }
        il.Add(CilOpCodes.Ret);
        var run = harness.Emit(f.Method).GetMethod("Run")!;
        var random = new Random(5711);
        for (var n = 0; n < 3000; n++)
        {
            var choose = n % 2 == 0;
            var a = random.Next(); var b = random.Next(); var c = random.Next(); var d = random.Next();
            var value = run.Invoke(null, [choose, a, b, c, d])!;
            Assert.That(value.GetType().GetField("X")!.GetValue(value), Is.EqualTo(choose ? c : a));
            Assert.That(value.GetType().GetField("Y")!.GetValue(value), Is.EqualTo(choose ? d : b));
        }
    }

    [Test]
    public void AConstructorThatCanBeEnteredWithoutItsAllocationIsNotPaired()
    {
        var f = Build();
        // Retarget the initial edge to the first constructor itself, creating an entry that skips allocation.
        f.Body[0].SetOperand(0, f.Body[2]);
        f.Method.ControlFlowGraph = new(f.Body.ToList());
        ObjectConstructionRecovery.Run(f.Method);
        Assert.That(f.Body[1].OpCode, Is.EqualTo(OpCode.Newobj));
        Assert.That(f.Body[2].OpCode, Is.EqualTo(OpCode.CallVoid));
    }
}
