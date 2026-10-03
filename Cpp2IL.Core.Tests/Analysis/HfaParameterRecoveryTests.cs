using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Idioms;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class HfaParameterRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp]
    public void Load() => _app = TestGameLoader.LoadSimple2019Game();

    [TestCase("UnityEngine.Color", 4)]
    [TestCase("UnityEngine.Vector3", 3)]
    public void IncomingLanesReadFieldsAndWrittenVersionsStayLocal(string typeName, int count)
    {
        var type = _app.AllTypes.First(t => t.FullName == typeName);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "Hfa", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", _app.SystemTypes.SystemSingleType, MethodAttributes.Static, _app.SystemTypes.SystemSingleType, type);
        var convention = new Arm64CallingConventionResolver();
        method.ParameterOperands = convention.ResolveForManaged(method).ToList();
        var scalar = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "V0"));
        var aggregate = new LocalVariable(method.Parameters[1].ParameterName, new Register(null, "V1"));
        method.ParameterLocals = [scalar, aggregate];
        method.Locals = [scalar, aggregate];
        var result = new LocalVariable("result", new Register(null, "RESULT"));
        var rewritten = new LocalVariable("overwritten", new Register(null, "V1", 1));
        method.Locals.Add(result); method.Locals.Add(rewritten);
        var instructions = new System.Collections.Generic.List<Instruction>();
        for (var lane = 0; lane < count; lane++)
        {
            var source = lane == 0 ? aggregate : new LocalVariable($"lane{lane}", new Register(null, $"V{1 + lane}"));
            if (lane != 0) method.Locals.Add(source);
            instructions.Add(new(lane, OpCode.Add, result, source, scalar));
        }
        instructions.Add(new(count, OpCode.Move, rewritten, new FloatLiteral(1)));
        var wholeCallee = owner.InjectMethodContext("Whole", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, type);
        var scalarCallee = owner.InjectMethodContext("Scalar", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, _app.SystemTypes.SystemSingleType);
        var wholeCall = new Instruction(count + 1, OpCode.CallVoid, wholeCallee, aggregate);
        var scalarCall = new Instruction(count + 2, OpCode.CallVoid, scalarCallee, aggregate);
        instructions.Add(wholeCall);
        instructions.Add(scalarCall);
        instructions.Add(new(count + 3, OpCode.Return, rewritten));
        method.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        HfaParameterRecovery.Run(method, convention);
        var fields = GenericInstanceFieldLayout.Layout(type, 8).OrderBy(f => f.Offset).ToArray();
        for (var lane = 0; lane < count; lane++)
        {
            Assert.That(instructions[lane].Operands[1], Is.TypeOf<FieldReference>());
            var field = (FieldReference)instructions[lane].Operands[1];
            Assert.That(field.Local, Is.SameAs(aggregate));
            Assert.That(field.Field, Is.SameAs(fields[lane].Field));
            Assert.That(instructions[lane].Operands[2], Is.SameAs(scalar));
        }
        Assert.That(instructions[^1].Operands[0], Is.SameAs(rewritten));
        Assert.That(wholeCall.Operands[1], Is.SameAs(aggregate));
        Assert.That(scalarCall.Operands[1], Is.TypeOf<FieldReference>());
        Assert.That(aggregate.Type, Is.SameAs(type));
    }
    [Test]
    public void LaneTracingFollowsSingleInputPhiAfterGuardRemoval()
    {
        var vector = _app.AllTypes.First(t => t.FullName == "UnityEngine.Vector3");
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "PhiLanes", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var parameter = new LocalVariable("position", new Register(null, "V0"), vector);
        var fields = GenericInstanceFieldLayout.Layout(vector, 8).OrderBy(f => f.Offset).ToArray();
        var instructions = new System.Collections.Generic.List<Instruction>();
        var lanes = new System.Collections.Generic.List<LocalVariable>();
        for (var i = 0; i < 3; i++)
        {
            var copy = new LocalVariable($"copy{i}", new Register(null, $"COPY{i}"), fields[i].Type);
            var phi = new LocalVariable($"phi{i}", new Register(null, $"PHI{i}"), fields[i].Type);
            instructions.Add(new(i * 2, OpCode.Move, copy, new FieldReference(fields[i].Field, parameter, (int)fields[i].Offset)));
            instructions.Add(new(i * 2 + 1, OpCode.Phi, phi, copy));
            lanes.Add(phi);
        }
        var at = new Instruction(6, OpCode.Return);
        instructions.Add(at);
        method.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        var context = new MatchContext(method) { Current = at };
        for (var i = 0; i < 3; i++)
        {
            Assert.That(LaneAlgebra.Lane(lanes[i], 0, context, at), Is.EqualTo(new MemberLane(parameter, vector, i * 4)));
        }
    }

    [TestCase(false)]
    [TestCase(true)]
    public void RawCallPreservesWholeAggregateOnlyWhenEveryLaneMatches(bool mixed)
    {
        var vector = _app.AllTypes.First(t => t.FullName == "UnityEngine.Vector3");
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "RawHfa", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var caller = owner.InjectMethodContext("Caller", _app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var callee = owner.InjectMethodContext("Callee", _app.SystemTypes.SystemVoidType, MethodAttributes.Static, vector);
        var parameter = new LocalVariable("position", new Register(null, "PARAM"), vector);
        var other = new LocalVariable("other", new Register(null, "OTHER"), vector);
        var fields = GenericInstanceFieldLayout.Layout(vector, 8).OrderBy(f => f.Offset).ToArray();
        var instructions = new System.Collections.Generic.List<Instruction>();
        var operands = new System.Collections.Generic.List<IOperand> { callee };
        for (var i = 0; i < 8; i++) operands.Add(new LocalVariable($"x{i}", new Register(null, $"X{i}")));
        for (var i = 0; i < 8; i++)
        {
            var local = new LocalVariable($"v{i}", new Register(null, $"V{i}"), _app.SystemTypes.SystemSingleType);
            operands.Add(local);
            if (i < 3) instructions.Add(new(i, OpCode.Move, local, new FieldReference(fields[i].Field, mixed && i == 2 ? other : parameter, i * 4)));
        }
        var call = new Instruction(4, OpCode.CallVoid, operands);
        instructions.Add(call); instructions.Add(new(5, OpCode.Return));
        caller.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        var original = _app.InstructionSet;
        try
        {
            _app.InstructionSet = new Cpp2IL.Core.InstructionSets.NewArmV8InstructionSet();
            RawHfaArgumentRecovery.Remap(caller, call, callee);
        }
        finally { _app.InstructionSet = original; }
        Assert.That(call.Operands.Count, Is.EqualTo(3)); // target, Vector3, MethodInfo
        Assert.That(ReferenceEquals(call.Operands[1], parameter), Is.EqualTo(!mixed));
    }

    [Test]
    public void SpilledHfaUsesMemorySizeAndExhaustsFloatingRegisters()
    {
        var vector = _app.AllTypes.First(t => t.FullName == "UnityEngine.Vector3");
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "HfaStack", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", _app.SystemTypes.SystemVoidType, MethodAttributes.Static,
            vector, vector, vector, vector, _app.SystemTypes.SystemSingleType);
        var args = new Arm64CallingConventionResolver().ResolveForManaged(method);
        Assert.That(((Register)args[0]).Name, Is.EqualTo("V0"));
        Assert.That(((Register)args[1]).Name, Is.EqualTo("V3"));
        Assert.That(((StackOffset)args[2]).Offset, Is.EqualTo(0));
        Assert.That(((StackOffset)args[3]).Offset, Is.EqualTo(16));
        Assert.That(((StackOffset)args[4]).Offset, Is.EqualTo(32));
        Assert.That(((Register)args[5]).Name, Is.EqualTo("X0"));
    }

    [TestCase(0,false,"ordinary")] [TestCase(4,true,"ordinary")] [TestCase(8,false,"ordinary")] [TestCase(16,false,"ordinary")]
    [TestCase(4,false,"ordered")] [TestCase(4,false,"missing")] [TestCase(4,false,"mismatch")]
    public void NormalizedStackParameterRequiresScalarReadWidthAndPreservesKnownWholeCalls(int width,bool scalar,string evidence)
    {
        var vector=_app.AllTypes.First(t=>t.FullName=="UnityEngine.Vector3");
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Tests","StackProjection",_app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Flow",_app.SystemTypes.SystemVoidType,MethodAttributes.Static,[..Enumerable.Repeat(_app.SystemTypes.SystemSingleType,8),vector]);
        var callee=owner.InjectMethodContext("Observe",_app.SystemTypes.SystemVoidType,MethodAttributes.Static,vector);
        var parameter=new LocalVariable(method.Parameters[8].ParameterName,new Register(null,"stack_0"));
        var result=new LocalVariable("part",new Register(null,"PART"));
        var read=new Instruction(0,OpCode.Move,result,parameter){MemoryAccessSize=width,
            NativeMemoryAccess=evidence=="missing"?null:new(evidence=="mismatch"?8:width,width*8,false,true,evidence=="ordered")};
        var call=new Instruction(1,OpCode.CallVoid,new Immediate(123),parameter){PreResolvedMethod=callee};
        method.ControlFlowGraph=new ISILControlFlowGraph([read,call,new(2,OpCode.Return)]);
        method.Locals=[parameter,result];method.ParameterLocals=[parameter];
        method.ParameterOperands=new Arm64CallingConventionResolver().ResolveForManaged(method).ToList();method.ParameterOperands[8]=parameter.Register;
        HfaParameterRecovery.Run(method,new Arm64CallingConventionResolver());
        Assert.That(read.Operands[1] is FieldReference,Is.EqualTo(scalar));
        if(!scalar)Assert.That(read.Operands[1],Is.SameAs(parameter));
        Assert.That(call.Operands[1],Is.SameAs(parameter));Assert.That(parameter.ParameterIndex,Is.EqualTo(8));
    }

}
