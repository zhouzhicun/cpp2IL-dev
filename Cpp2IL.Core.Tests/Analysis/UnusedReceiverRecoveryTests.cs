using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class UnusedReceiverRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type=null) => new(name,new Register(null,name),type);
    private sealed record Flow(MethodAnalysisContext Method, MethodAnalysisContext Target, Instruction Call, Instruction Producer,
        Instruction Phi, LocalVariable Self, LocalVariable Flag, Block Entry, Block Left, Block Right, Block Merge);
    private Flow Build(bool isStatic=false, string relationship="same", MethodAttributes targetFlags=MethodAttributes.Public,
        TypeAttributes ownerFlags=TypeAttributes.Public)
    {
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","Receiver",_app.SystemTypes.SystemObjectType,ownerFlags);
        var caller=relationship=="same"?owner:new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","Caller",
            relationship=="derived"?owner:_app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var target=owner.InjectMethodContext("Query",_app.SystemTypes.SystemInt32Type,targetFlags);
        var producer=owner.InjectMethodContext("Effect",_app.SystemTypes.SystemBooleanType,MethodAttributes.Public|MethodAttributes.Static);
        var method=caller.InjectMethodContext("Flow",_app.SystemTypes.SystemInt32Type,MethodAttributes.Public|(isStatic?MethodAttributes.Static:0));
        var self=L("this",caller);self.IsThis=true;
        var flag=L("flag",_app.SystemTypes.SystemBooleanType);var phi=L("retaggedReceiver",owner);var result=L("result",_app.SystemTypes.SystemInt32Type);
        var effect=new Instruction(0,OpCode.Call,producer,flag);
        var entry=new Block{Instructions=[effect]};var left=new Block();var right=new Block();
        var mergeInstruction=new Instruction(4,OpCode.Phi,phi,new Immediate(0),flag);
        var call=new Instruction(5,OpCode.Call,target,result,phi);
        var merge=new Block{Instructions=[mergeInstruction,call,new(6,OpCode.Return,result)]};
        entry.Instructions.Add(new(1,OpCode.ConditionalJump,left,flag));left.Instructions.Add(new(2,OpCode.Jump,merge));right.Instructions.Add(new(3,OpCode.Jump,merge));
        var cfg=new ISILControlFlowGraph([]);cfg.EntryBlock.Successors.Clear();cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks=[cfg.EntryBlock,entry,left,right,merge,cfg.ExitBlock];
        static void Link(Block a,Block b){a.Successors.Add(b);b.Predecessors.Add(a);}
        Link(cfg.EntryBlock,entry);Link(entry,left);Link(entry,right);Link(left,merge);Link(right,merge);Link(merge,cfg.ExitBlock);
        for(var i=0;i<cfg.Blocks.Count;i++){cfg.Blocks[i].ID=i;cfg.Blocks[i].CalculateBlockType();}
        method.ControlFlowGraph=cfg;method.Locals=[self,flag,phi,result];method.ParameterLocals=isStatic?[]:[self];method.AnalysisWarnings=[];
        return new(method,target,call,effect,mergeInstruction,self,flag,entry,left,right,merge);
    }
    private static bool Proof(bool reads=false) => Arm64UnusedReceiver.IncomingReceiverIsUnused(Disassembler.Disassemble(
        (reads?new uint[]{0xAA0003E2U,0x52800020U,0xD65F03C0U}:new uint[]{0x52800020U,0xD65F03C0U}).SelectMany(BitConverter.GetBytes).ToArray(),0x1000).ToList());

    [TestCase(false, true)] [TestCase(true, false)]
    public void OpenGenericNativeSpecializationWithDeadPhiReceiverUsesManagedThis(bool readsReceiver, bool expected)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "GenericReceiver`1",
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var parameter = new GenericParameterTypeAnalysisContext("T", 0,
            LibCpp2IL.BinaryStructures.Il2CppTypeEnum.IL2CPP_TYPE_VAR, GenericParameterAttributes.None, owner);
        owner.GenericParameters.Add(parameter);
        var definition = owner.InjectMethodContext("CreateNewList", _app.SystemTypes.SystemObjectType,
            MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Final | MethodAttributes.NewSlot);
        var native = new ConcreteGenericMethodAnalysisContext(definition, [_app.SystemTypes.SystemInt32Type], []);
        var caller = owner.InjectMethodContext("GetRange", _app.SystemTypes.SystemObjectType, MethodAttributes.Public);
        var self = L("this", owner); self.IsThis = true;
        var stale = L("stale", native.DeclaringType);
        var result = L("result", _app.SystemTypes.SystemObjectType);
        var phi = new Instruction(0, OpCode.Phi, stale, new Immediate(0), new Immediate(0));
        var call = new Instruction(1, OpCode.Call, native, result, stale);
        caller.ControlFlowGraph = new ISILControlFlowGraph([phi, call, new(2, OpCode.Return, result)]);
        caller.Locals = [self, stale, result]; caller.ParameterLocals = [self];

        Assert.That(UnusedReceiverRecovery.Run(caller, _ => Proof(readsReceiver)), Is.EqualTo(expected));
        Assert.That(call.Operands[2], Is.SameAs(expected ? self : stale));
        Assert.That(GenericTypePreservation.RefineCalls(caller), Is.EqualTo(expected));
        Assert.That(((ConcreteGenericMethodAnalysisContext)call.Operands[0]).TypeGenericParameters[0],
            Is.SameAs(expected ? parameter : _app.SystemTypes.SystemInt32Type));
    }

    [TestCase(false,"same")] [TestCase(false,"derived")]
    public void NativeUnusedProofRemovesMisleadingTypedPhiButKeepsBothCalls(bool isStatic,string relationship)
    {
        var flow=Build(isStatic,relationship);var block=flow.Merge;var at=block.Instructions.IndexOf(flow.Call);
        Assert.That(UnusedReceiverRecovery.Run(flow.Method,_=>Proof()),Is.True);
        Assert.That(flow.Call.Operands[2],Is.SameAs(flow.Self));
        Assert.That(block.Instructions.IndexOf(flow.Call),Is.EqualTo(at));
        Assert.That(UnusedReceiverRecovery.Run(flow.Method,_=>throw new Exception("idempotence")),Is.False);
        SsaSimplifier.Run(flow.Method);DeadCodeEliminator.Run(flow.Method);
        Assert.That(flow.Method.ControlFlowGraph!.Instructions.Contains(flow.Producer),Is.True,"unused result does not erase producer effects");
        Assert.That(flow.Method.ControlFlowGraph.Instructions.Contains(flow.Call),Is.True);
    }

    [TestCase(false,"unrelated")] [TestCase(true,"same")]
    public void MissingCompatibleThisCannotIntroduceANullReceiver(bool isStatic,string relationship)
    {
        var flow=Build(isStatic,relationship);
        var original=flow.Call.Operands[2];
        Assert.That(UnusedReceiverRecovery.Run(flow.Method,_=>Proof()),Is.False);
        Assert.That(flow.Call.Operands[2],Is.SameAs(original));
    }

    [TestCase(OpCode.Add)] [TestCase(OpCode.Subtract)]
    public void NativeByteAddressCanBeDiscardedOnlyWithAnUnusedReceiverProof(OpCode operation)
    {
        var flow=Build();
        flow.Phi.OpCode=operation;
        flow.Phi.IntegerArithmeticWidth=64;
        flow.Phi.SetOperands(flow.Phi.Operands[0],flow.Self,new Immediate(88));
        Assert.That(UnusedReceiverRecovery.Run(flow.Method,_=>false),Is.False);
        Assert.That(UnusedReceiverRecovery.Run(flow.Method,_=>Proof()),Is.True);
        Assert.That(flow.Call.Operands[2],Is.SameAs(flow.Self));
    }

    [TestCase(false)] [TestCase(true)]
    public void AggregateArgumentKeepsTheSnapshotWhenItsRegisterIsAlsoADeadReceiver(bool consumed)
    {
        var flow = Build(); var t = _app.SystemTypes;
        var owner = (InjectedTypeAnalysisContext)flow.Target.DeclaringType!;
        var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "ReceiverPair", t.SystemValueTypeType,
            TypeAttributes.Public | TypeAttributes.SequentialLayout);
        definition.InjectFieldContext("Low", t.SystemUInt64Type, FieldAttributes.Public);
        definition.InjectFieldContext("High", t.SystemUInt64Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(definition, []);
        var observe = owner.InjectMethodContext("Observe", t.SystemVoidType, MethodAttributes.Static, type);
        var snapshot = L("snapshot", t.SystemUInt64Type); var pair = L("pair", type);
        var load = new Instruction(10, OpCode.Move, snapshot, new MemoryOperand(flow.Self, addend: 16))
            { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
        var pack = new Instruction(11, OpCode.PackIntegerPair, pair, type, snapshot, new Immediate(7));
        flow.Left.Instructions.InsertRange(0, [load, pack]);
        if (consumed) flow.Left.Instructions.Insert(2, new(12, OpCode.CallVoid, observe, pair));
        flow.Method.Locals.AddRange([snapshot, pair]); flow.Phi.SetOperand(1, snapshot);
        Assert.That(UnusedReceiverRecovery.Run(flow.Method, _ => Proof()), Is.EqualTo(consumed));
        if (!consumed) return;
        Assert.That(flow.Call.Operands[2], Is.SameAs(flow.Self));
        DeadCodeEliminator.Run(flow.Method);
        Assert.That(flow.Method.ControlFlowGraph!.Instructions.Contains(load), Is.True);
        Assert.That(flow.Method.ControlFlowGraph.Instructions.Contains(pack), Is.True);
    }

    [TestCase(false)] [TestCase(true)]
    public void IndependentlyStoredSnapshotSurvivesReceiverReplacement(bool ordered)
    {
        var flow = Build();
        var owner = (InjectedTypeAnalysisContext)flow.Target.DeclaringType!;
        var source = owner.InjectFieldContext("Source", _app.SystemTypes.SystemObjectType, FieldAttributes.Public);
        var destination = owner.InjectFieldContext("Destination", _app.SystemTypes.SystemObjectType, FieldAttributes.Public);
        var snapshot = L("snapshot", _app.SystemTypes.SystemObjectType);
        var load = new Instruction(10, OpCode.Move, snapshot, new FieldReference(source, flow.Self, 0));
        if (ordered) load.NativeMemoryAccess = new(8, 64, false, false, true);
        var store = new Instruction(11, OpCode.Move, new FieldReference(destination, flow.Self, 8), snapshot);
        flow.Left.Instructions.InsertRange(0, [load, store]); flow.Phi.SetOperand(1, snapshot);
        Assert.That(UnusedReceiverRecovery.Run(flow.Method, _ => Proof()), Is.True);
        SsaSimplifier.Run(flow.Method); DeadCodeEliminator.Run(flow.Method);
        Assert.That(load.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(store.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(flow.Call.Operands[2], Is.SameAs(flow.Self));
    }

    [TestCase("read_receiver")] [TestCase("virtual")] [TestCase("interface")] [TestCase("static")]
    [TestCase("missing_argument")] [TestCase("indirect")] [TestCase("unknown_target")]
    [TestCase("memory")] [TestCase("field")] [TestCase("array")] [TestCase("ordered")]
    [TestCase("multiple_definitions")] [TestCase("unknown_value")]
    public void ProofAndEvaluationRequirementsCannotBeBypassedByReceiverType(string kind)
    {
        var flags=MethodAttributes.Public|(kind=="virtual"?MethodAttributes.Virtual:0)|(kind=="static"?MethodAttributes.Static:0);
        var flow=Build(targetFlags:flags,ownerFlags:TypeAttributes.Public|(kind=="interface"?TypeAttributes.Interface|TypeAttributes.Abstract:0));
        var phi=flow.Phi;var holder=L("loaded",flow.Target.DeclaringType);
        switch(kind)
        {
            case "missing_argument":flow.Call.SetOperands(flow.Target,flow.Call.Operands[1]);break;
            case "indirect":flow.Call.OpCode=OpCode.IndirectCall;break;
            case "unknown_target":flow.Call.SetOperand(0,new Immediate(0x1000));break;
            case "unknown_value":phi.SetOperand(1,holder);break;
            case "multiple_definitions":
                phi.SetOperand(1,holder);flow.Left.Instructions.Insert(0,new(10,OpCode.Move,holder,new Immediate(0)));flow.Left.Instructions.Insert(1,new(11,OpCode.Move,holder,new Immediate(1)));break;
            case "memory":case "field":case "array":case "ordered":
                IOperand read=kind switch
                {
                    "memory"=>new MemoryOperand(flow.Self),
                    "field"=>new FieldReference(((InjectedTypeAnalysisContext)flow.Target.DeclaringType!).InjectFieldContext("Payload",_app.SystemTypes.SystemObjectType,FieldAttributes.Public),flow.Self,0),
                    "array"=>new ArrayAccess(flow.Self,new Immediate(0)),
                    _=>new Immediate(0),
                };
                var load=new Instruction(10,OpCode.Move,holder,read);
                if(kind=="ordered")load.NativeMemoryAccess=new(8,64,false,false,true);
                flow.Left.Instructions.Insert(0,load);phi.SetOperand(1,holder);break;
        }
        var before=string.Join("\n",flow.Method.ControlFlowGraph!.Instructions);
        Assert.That(UnusedReceiverRecovery.Run(flow.Method,_=>Proof(kind=="read_receiver")),Is.False);
        Assert.That(string.Join("\n",flow.Method.ControlFlowGraph.Instructions),Is.EqualTo(before));
    }
}
