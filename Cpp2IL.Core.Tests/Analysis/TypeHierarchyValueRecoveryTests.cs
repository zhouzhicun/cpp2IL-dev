using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class TypeHierarchyValueRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string n, TypeAnalysisContext? t = null) => new(n, new Register(null, n), t);
    private static void Link(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
    private sealed record Sample(MethodAnalysisContext Method, Block Guard, Block Arm, Block Failure, Block Join,
        Instruction Branch, Instruction Table, Instruction Compare, Instruction Phi, LocalVariable Subject, TypeAnalysisContext Target);
    private Sample Make(bool invertGuard = false, bool unequal = false)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "HierarchyBase", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var target = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Tests", "HierarchyTarget", owner, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Choose", _app.SystemTypes.SystemSingleType, MethodAttributes.Public | MethodAttributes.Static, _app.SystemTypes.SystemObjectType);
        var subject=L(method.Parameters[0].ParameterName,_app.SystemTypes.SystemObjectType); subject.ParameterIndex=0;
        var klass=L("klass",new RuntimeClassTypeAnalysisContext(owner,owner.DeclaringAssembly)); var tklass=L("target",new RuntimeClassTypeAnalysisContext(target,target.DeclaringAssembly));
        var zero=L("zero",_app.SystemTypes.SystemBooleanType); var depth=L("depth"); var td=L("targetDepth"); var ge=L("guard",_app.SystemTypes.SystemBooleanType);
        var hierarchy=L("hierarchy");var shift=L("shift");var address=L("entryAddress");var entry=L("entry");var eq=L("equal",_app.SystemTypes.SystemBooleanType);var tableBase=L("tableBase");
        var result=L("selected",_app.SystemTypes.SystemSingleType);var fallback=L("fallback",_app.SystemTypes.SystemSingleType);var joined=L("joined",_app.SystemTypes.SystemSingleType);
        var guard=new Block();var arm=new Block();var failure=new Block();var join=new Block();var stop=new Block { Instructions=[new(99,OpCode.Return,new FloatLiteral(-1))] };
        var nullGuard=new Block { Instructions=[new(0,OpCode.CheckEqual,zero,subject,new Immediate(0)),new(1,OpCode.ConditionalJump,stop,zero)] };
        var branch=new Instruction(8,OpCode.ConditionalJump,invertGuard?failure:arm,ge) { Address=0x1020 };
        guard.Instructions=[new(2,OpCode.Move,klass,new MemoryOperand(subject,null,0,0)),new(3,OpCode.Move,tklass,target),
            new(4,OpCode.Move,depth,new MemoryOperand(klass,addend:0x12C)),new(5,OpCode.Move,td,new MemoryOperand(tklass,addend:0x12C)),
            new(6,invertGuard?OpCode.CheckLessUnsigned:OpCode.CheckGreaterOrEqualUnsigned,ge,depth,td),branch];
        var compare=new Instruction(14,unequal?OpCode.CheckNotEqual:OpCode.CheckEqual,eq,entry,tklass) { Address=0x1038 };
        var table=new Instruction(16,OpCode.Move,result,new MemoryOperand(tableBase,eq,scale:4)) { Address=0x1040,MemoryAccessSize=4,NativeMemoryAccess=new(4,32,false,true,false) };
        arm.Instructions=[new(10,OpCode.Move,hierarchy,new MemoryOperand(klass,addend:0xC8)),new(11,OpCode.ShiftLeft,shift,td,new Immediate(3)),
            new(12,OpCode.Add,address,hierarchy,shift),new(13,OpCode.Move,entry,new MemoryOperand(address,addend:-8)),compare,
            new(15,OpCode.Move,tableBase,new Immediate(0x8000)),table,new(17,OpCode.Jump,join)];
        failure.Instructions=[new(20,OpCode.Move,fallback,new FloatLiteral(unequal?3.5f:1.25f)),new(21,OpCode.Jump,join)];
        var phi=new Instruction(22,OpCode.Phi,joined,result,fallback);
        join.Instructions=[phi,new(23,OpCode.Return,joined)];
        foreach(var instruction in guard.Instructions.Concat(arm.Instructions))
            if(instruction is { OpCode:OpCode.Move, Operands:[_,MemoryOperand memory] } && instruction!=table)
            {
                var width=memory.Addend==0x12C?1:8;
                instruction.MemoryAccessSize=width;instruction.NativeMemoryAccess=new(width,width==1?32:64,false,false,false);
            }
        var cfg=method.ControlFlowGraph=new ISILControlFlowGraph([]);cfg.EntryBlock.Successors.Clear();cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks=[cfg.EntryBlock,nullGuard,guard,arm,failure,join,stop,cfg.ExitBlock];for(var i=0;i<cfg.Blocks.Count;i++)cfg.Blocks[i].ID=i;
        Link(cfg.EntryBlock,nullGuard);Link(nullGuard,stop);Link(nullGuard,guard);Link(guard,arm);Link(guard,failure);Link(arm,join);Link(failure,join);Link(join,cfg.ExitBlock);Link(stop,cfg.ExitBlock);
        foreach(var b in cfg.Blocks)b.CalculateBlockType();
        method.ParameterLocals=[subject];method.AnalysisWarnings=[];
        return new(method,guard,arm,failure,join,branch,table,compare,phi,subject,target);
    }
    private static uint? Read(ulong at) => at==0x8000?unchecked((uint)BitConverter.SingleToInt32Bits(1.25f)):at==0x8004?unchecked((uint)BitConverter.SingleToInt32Bits(3.5f)):null;

    [Test] public void ConstantBitsRespectTheBinaryByteOrder()
    {
        Assert.That(TypeHierarchyValueRecovery.DecodeConstant(new byte[]{0,0,0x80,0x3F},false),Is.EqualTo(0x3F800000U));
        Assert.That(TypeHierarchyValueRecovery.DecodeConstant(new byte[]{0x3F,0x80,0,0},true),Is.EqualTo(0x3F800000U));
    }

    [TestCase(false,false)] [TestCase(true,false)] [TestCase(false,true)] [TestCase(true,true)]
    public void RecoversATypeTestUsedAsDataAndPreservesBothPhiEdges(bool invert,bool unequal)
    {
        var s=Make(invert,unequal);var predecessors=s.Join.Predecessors.ToArray();
        Assert.That(TypeHierarchyValueRecovery.Run(s.Method,Read),Is.True);
        var test=s.Guard.Instructions.Single(i=>i.OpCode==OpCode.IsInst);
        Assert.That(test.Operands[1],Is.SameAs(s.Target));Assert.That(test.Operands[2],Is.SameAs(s.Subject));
        Assert.That(s.Table.Operands[1],Is.EqualTo(new FloatLiteral(unequal?1.25f:3.5f)));
        Assert.That(s.Join.Predecessors,Is.EqualTo(predecessors));Assert.That(s.Phi.Operands.Count,Is.EqualTo(3));
        Assert.That(test.Address,Is.EqualTo(0x1020UL));Assert.That(TypeHierarchyValueRecovery.Run(s.Method,Read),Is.False);
    }
    [Test] public void DifferentFailureValueKeepsNativeGraph()
    { var s=Make();s.Failure.Instructions[0].SetOperand(1,new FloatLiteral(9));Assert.That(TypeHierarchyValueRecovery.Run(s.Method,Read),Is.False); }
    [Test] public void MissingTableEntryKeepsNativeGraph()
    { var s=Make();Assert.That(TypeHierarchyValueRecovery.Run(s.Method,a=>a==0x8000?Read(a):null),Is.False); }
    [Test] public void OrderedLoadKeepsNativeGraph()
    { var s=Make();s.Table.NativeMemoryAccess=new(4,32,false,true,true);Assert.That(TypeHierarchyValueRecovery.Run(s.Method,Read),Is.False); }
    [Test] public void ExtraEffectOnMatchingArmKeepsNativeGraph()
    { var s=Make();s.Arm.Instructions.Insert(0,new(55,OpCode.CallVoid,new Immediate(0x7777)));Assert.That(TypeHierarchyValueRecovery.Run(s.Method,Read),Is.False); }
    [Test] public void WrongDepthComparisonKeepsNativeGraph()
    { var s=Make();s.Guard.Instructions[^2].OpCode=OpCode.CheckEqual;Assert.That(TypeHierarchyValueRecovery.Run(s.Method,Read),Is.False); }
    [Test] public void AdditionalArmEntryKeepsNativeGraph()
    { var s=Make();Link(s.Method.ControlFlowGraph!.EntryBlock,s.Arm);Assert.That(TypeHierarchyValueRecovery.Run(s.Method,Read),Is.False); }
    [Test] public void EscapingIntermediateKeepsNativeGraph()
    { var s=Make();s.Join.Instructions.Add(new(56,OpCode.Return,s.Compare.Operands[0]));Assert.That(TypeHierarchyValueRecovery.Run(s.Method,Read),Is.False); }
    [Test] public void MissingNonNullProofKeepsNativeGraph()
    { var s=Make();var b=s.Method.ControlFlowGraph!.Blocks[1];b.Instructions[0].SetOperand(1,L("other"));Assert.That(TypeHierarchyValueRecovery.Run(s.Method,Read),Is.False); }

    [TestCase("klass")] [TestCase("depth")] [TestCase("hierarchy")] [TestCase("entry")]
    [TestCase("ordered")]
    public void NativeLoadEvidenceMustProveTheCompleteOrdinaryPointerOrDepth(string change)
    {
        var s=Make();var instruction=change switch { "klass"=>s.Guard.Instructions[0],"depth"=>s.Guard.Instructions[2],"hierarchy"=>s.Arm.Instructions[0],_=>s.Arm.Instructions[3] };
        instruction.NativeMemoryAccess=change=="ordered"?new(8,64,false,false,true):new(4,32,false,false,false);
        instruction.MemoryAccessSize=instruction.NativeMemoryAccess.ByteCount;
        Assert.That(TypeHierarchyValueRecovery.Run(s.Method,Read),Is.False);
    }
    [Test] public void ReassignedSubjectCannotReuseAnEarlierClassAndNullProof()
    {
        var s=Make();s.Guard.Instructions.Insert(1,new(88,OpCode.Move,s.Subject,new Immediate(0)));
        Assert.That(TypeHierarchyValueRecovery.Run(s.Method,Read),Is.False);
    }
    [Test] public void MultiplePhiConsumersAreRejectedWithoutThrowing()
    {
        var s=Make();s.Join.Instructions.Insert(1,new(89,OpCode.Phi,L("another",_app.SystemTypes.SystemSingleType),s.Phi.Operands[1],s.Phi.Operands[2]));
        Assert.That(()=>TypeHierarchyValueRecovery.Run(s.Method,Read),Throws.Nothing);
        Assert.That(s.Table.Operands[1],Is.TypeOf<MemoryOperand>());
    }
    [Test] public void AddressExposedSubjectCannotReuseAnEarlierNullProof()
    {
        var s=Make();s.Guard.Instructions.Insert(1,new(88,OpCode.CallVoid,new Immediate(0x7777),new AddressOf(s.Subject)));
        Assert.That(TypeHierarchyValueRecovery.Run(s.Method,Read),Is.False);
    }

    [TestCase(false,false)] [TestCase(true,false)] [TestCase(false,true)] [TestCase(true,true)]
    public void EmittedCilSelectsTheNativeConstantsForMatchingNonmatchingAndNull(bool invert,bool unequal)
    {
        var s=Make(invert,unequal);Assert.That(TypeHierarchyValueRecovery.Run(s.Method,Read),Is.True);
        var cfg=s.Method.ControlFlowGraph!;var result=(LocalVariable)cfg.Instructions.Single(i=>i.OpCode==OpCode.IsInst).Destination!;
        s.Method.Locals=cfg.Instructions.Select(i=>i.Destination).OfType<LocalVariable>().Distinct().ToList();
        SsaForm.Remove(s.Method);LocalVariables.RemoveUnused(s.Method);
        var emitted=new AggregateExecutionHarness(_app).Emit(s.Method);
        var target=emitted.Assembly.GetType(result.Type!.FullName)!;
        var run=emitted.GetMethod("Choose")!;
        Assert.That(run.Invoke(null,[Activator.CreateInstance(target)]),Is.EqualTo(unequal?1.25f:3.5f));
        Assert.That(run.Invoke(null,[new object()]),Is.EqualTo(unequal?3.5f:1.25f));
        Assert.That(run.Invoke(null,[null]),Is.EqualTo(-1f));
    }
}
