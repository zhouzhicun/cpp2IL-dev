using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class StackProtectorRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name) => new(name,new Register(null,name));
    private static Instruction Load(LocalVariable to, LocalVariable from, long offset=0x28) =>
        new(-1,OpCode.Move,to,new MemoryOperand(from,addend:offset)) { MemoryAccessSize=8,NativeMemoryAccess=new(8,64,false,false,false) };
    private static void Edge(Block a, Block b) { a.Successors.Add(b);b.Predecessors.Add(a); }
    private sealed record Fixture(ISILControlFlowGraph Graph, Instruction Thread, Instruction First, Instruction Last,
        Instruction Save, Instruction Compare, Instruction FailCall, Block Check, Block Good, Block Fail, LocalVariable Canary, LocalVariable Slot);
    private static Fixture Graph(bool equality=false,bool savedPointer=false,bool localSystemRegister=true)
    {
        var g=new ISILControlFlowGraph([]);g.Blocks.RemoveAll(b=>b!=g.EntryBlock&&b!=g.ExitBlock);
        g.EntryBlock.Successors.Clear();g.ExitBlock.Predecessors.Clear();
        var pre=new Block{ID=2};var check=new Block{ID=3};var good=new Block{ID=4};var fail=new Block{ID=5};
        var tp=L("tp");var tpSlot=L("stack_-18");var reloaded=L("tpReloaded");var first=L("first");var last=L("last");var slot=L("stack_-8");var condition=L("condition");
        var thread=new Instruction(0,OpCode.Move,tp,localSystemRegister?L("SYSREG"):new Register(null,"SYSREG"));
        var initial=Load(first,tp);var save=new Instruction(2,OpCode.Move,slot,first);
        pre.Instructions.AddRange([thread,initial,save]);
        if(savedPointer){pre.Instructions.Add(new(3,OpCode.Move,tpSlot,tp));check.Instructions.Add(new(4,OpCode.Move,reloaded,tpSlot));}
        var final=Load(last,savedPointer?reloaded:tp);var compare=new Instruction(6,equality?OpCode.CheckEqual:OpCode.CheckNotEqual,condition,last,slot);
        check.Instructions.AddRange([final,compare,new(7,OpCode.ConditionalJump,equality?good:fail,condition)]);
        var call=new Instruction(9,OpCode.CallVoid,new Immediate(0x9876));fail.Instructions.Add(call);
        good.Instructions.Add(new(8,OpCode.Return,new Immediate(17)));
        Edge(g.EntryBlock,pre);Edge(pre,check);Edge(check,good);Edge(check,fail);Edge(good,g.ExitBlock);Edge(fail,g.ExitBlock);g.Blocks.AddRange([pre,check,good,fail]);
        return new(g,thread,initial,final,save,compare,call,check,good,fail,first,slot);
    }
    private static bool Run(Fixture f,bool correctThread=true)=>StackProtectorRemover.Run(f.Graph,i=>correctThread&&i==f.Thread,i=>i==f.FailCall);

    [TestCase(false,false,false)] [TestCase(false,false,true)] [TestCase(false,true,true)] [TestCase(true,true,true)]
    public void WholeGuardSurvivesSsaRepresentationAndPointerSpills(bool equality,bool pointerSpill,bool localSystemRegister)
    {
        var f=Graph(equality,pointerSpill,localSystemRegister);Assert.That(Run(f),Is.True);
        Assert.That(f.First.OpCode,Is.EqualTo(OpCode.Nop));Assert.That(f.Last.OpCode,Is.EqualTo(OpCode.Nop));Assert.That(f.Save.OpCode,Is.EqualTo(OpCode.Nop));
        Assert.That(f.Check.Successors,Is.EqualTo(new[]{f.Good}));Assert.That(f.Graph.Instructions.Any(i=>i==f.FailCall),Is.False);
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Guard","Host"+Guid.NewGuid().ToString("N"),_app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var m=owner.InjectMethodContext("Run",_app.SystemTypes.SystemInt32Type,MethodAttributes.Public|MethodAttributes.Static);
        m.ControlFlowGraph=f.Graph;m.Locals=f.Graph.Instructions.SelectMany(i=>i.Operands.SelectMany(OperandLocals.Read)).Distinct().ToList();
        LocalVariables.RemoveUnused(m);
        Assert.That(new AggregateExecutionHarness(_app).Emit(m).GetMethod("Run")!.Invoke(null,null),Is.EqualTo(17));
    }

    [TestCase("ordinaryCondition")] [TestCase("otherSysreg")] [TestCase("narrowLoad")] [TestCase("differentOffset")]
    [TestCase("addressTaken")] [TestCase("reassignedSlot")] [TestCase("wrongPolarity")]
    [TestCase("observableFailure")]
    public void IncompleteOrObservablePatternsRemainIntact(string kind)
    {
        var f=Graph();
        if(kind=="ordinaryCondition")f.Compare.SetOperand(2,new Immediate(37));
        if(kind=="narrowLoad"){f.First.MemoryAccessSize=4;f.First.NativeMemoryAccess=new(4,32,false,false,false);}
        if(kind=="differentOffset")f.Last.SetOperand(1,new MemoryOperand(((MemoryOperand)f.Last.Operands[1]).Base,addend:0x30));
        if(kind=="addressTaken")f.Check.Instructions.Insert(0,new(-1,OpCode.CallVoid,new Immediate(5),new AddressOf(f.Slot)));
        if(kind=="reassignedSlot")f.Check.Instructions.Insert(0,new(-1,OpCode.Move,f.Slot,new Immediate(42)));
        if(kind=="wrongPolarity")f.Compare.OpCode=OpCode.CheckEqual;
        if(kind=="observableFailure")f.Fail.Instructions.Insert(0,new(-1,OpCode.CallVoid,new Immediate(42)));
        Assert.That(Run(f,kind!="otherSysreg"),Is.False);Assert.That(f.First.OpCode,Is.EqualTo(OpCode.Move));Assert.That(f.Check.Successors,Does.Contain(f.Fail));
    }

    [TestCase(0xd53bd040U,true)] [TestCase(0xd53bd05eU,true)] [TestCase(0xd53b4208U,false)] [TestCase(0xd53bd060U,false)]
    public void NativeThreadRegisterIdentityIsChecked(uint word,bool expected)=>Assert.That(StackProtectorRemover.IsThreadPointerRead(word),Is.EqualTo(expected));

    [TestCase(false)] [TestCase(true)]
    public void RemovingTheGuardPreservesOtherReadersAndTheirDependencies(bool snapshot)
    {
        var f=Graph();var result=f.Canary;
        if(snapshot)
        {
            result=L("CALL_STACK_snapshot");
            f.Good.Instructions.Insert(0,new(-1,OpCode.Move,result,f.Slot));
        }
        f.Good.Instructions.Last().SetOperands(result);
        Assert.That(Run(f),Is.True);
        Assert.That(f.First.OpCode,Is.EqualTo(OpCode.Move));
        Assert.That(f.Last.OpCode,Is.EqualTo(OpCode.Nop));
        Assert.That(f.Save.OpCode,Is.EqualTo(snapshot?OpCode.Move:OpCode.Nop));
    }

    [Test]
    public void OpaqueSystemRegisterCanBeAThreadSourceOnlyWithACompleteNativeDomainProof()
    {
        byte[] Bytes(params uint[] words)=>words.SelectMany(BitConverter.GetBytes).ToArray();
        Assert.That(StackProtectorRemover.HasOnlyThreadPointerReads(Bytes(0xd503201f,0xd53bd048,0xd53bd056)),Is.True);
        Assert.That(StackProtectorRemover.HasOnlyThreadPointerReads(Bytes(0xd53bd048,0xd53b4208)),Is.False);
        Assert.That(StackProtectorRemover.HasOnlyThreadPointerReads(Bytes(0xd53bd048,0xd51bd048)),Is.False);
        Assert.That(StackProtectorRemover.HasOnlyThreadPointerReads(Bytes(0xd503201f)),Is.False);
        Assert.That(StackProtectorRemover.HasOnlyThreadPointerReads([]),Is.False);
    }

    [Test]
    public void PureMergeAtNoReturnFailureIsNotAnObservableFailureEffect()
    {
        var f=Graph();var merged=L("failureArgument");
        f.Fail.Instructions.Insert(0,new(-1,OpCode.Phi,merged,f.Canary));
        f.FailCall.SetOperands(new Immediate(0x9876),merged);
        Assert.That(Run(f),Is.True);
        Assert.That(f.Graph.Blocks,Does.Not.Contain(f.Fail));
    }

    [TestCase(true,false)] [TestCase(false,false)] [TestCase(true,true)] [TestCase(false,true)]
    public void MergeRequiresEveryIncomingThreadPointerOrGuardToBeProven(bool pointerPhi,bool unknownIncoming)
    {
        var f=Graph();var pre=f.Check.Predecessors.Single();
        var left=new Block{ID=6};var right=new Block{ID=7};
        var original=((MemoryOperand)f.Last.Operands[1]).Base!;
        var a=L("incomingLeft");var b=L("incomingRight");var merged=L("merged");
        f.Graph.RemoveEdge(pre,f.Check);Edge(pre,left);Edge(pre,right);Edge(left,f.Check);Edge(right,f.Check);
        pre.Instructions.Add(new(-1,OpCode.ConditionalJump,right,new Immediate(1)));
        f.Graph.Blocks.AddRange([left,right]);
        if(pointerPhi)
        {
            left.Instructions.Add(new(-1,OpCode.Move,a,original));
            var spill=L("stack_-20");right.Instructions.Add(new(-1,OpCode.Move,spill,original));
            right.Instructions.Add(new(-1,OpCode.Move,b,unknownIncoming?new Immediate(12):spill));
            f.Check.Instructions.Insert(0,new(-1,OpCode.Phi,merged,a,b));
            f.Last.SetOperand(1,new MemoryOperand(merged,addend:0x28));
        }
        else
        {
            left.Instructions.Add(Load(a,(LocalVariable)original));
            right.Instructions.Add(Load(b,(LocalVariable)original,unknownIncoming?0x30:0x28));
            f.Check.Instructions.Remove(f.Last);
            f.Check.Instructions.Insert(0,new(-1,OpCode.Phi,f.Last.Destination!,a,b));
        }
        Assert.That(Run(f),Is.EqualTo(!unknownIncoming));
        Assert.That(f.Check.Successors.Contains(f.Fail),Is.EqualTo(unknownIncoming));
        if(!unknownIncoming)
        {
            var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Guard","Merge"+Guid.NewGuid().ToString("N"),_app.SystemTypes.SystemObjectType,TypeAttributes.Public);
            var method=owner.InjectMethodContext("Run",_app.SystemTypes.SystemInt32Type,MethodAttributes.Public|MethodAttributes.Static);
            method.ControlFlowGraph=f.Graph;method.Locals=f.Graph.Instructions.SelectMany(i=>i.Operands.SelectMany(OperandLocals.Read)).Distinct().ToList();
            LocalVariables.RemoveUnused(method);
            Assert.That(new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!.Invoke(null,null),Is.EqualTo(17));
        }
    }
}
