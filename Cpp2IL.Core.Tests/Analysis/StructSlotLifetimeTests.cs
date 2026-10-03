using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class StructSlotLifetimeTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app=TestGameLoader.LoadSimple2019Game();
    [TestCase(false)] [TestCase(true)]
    public void AUniqueStructLayoutStillMustDominateItsFieldRead(bool initializedFirst)
    {
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","Lifetime",_app.SystemTypes.SystemValueTypeType,TypeAttributes.Public|TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("A",_app.SystemTypes.SystemInt64Type,FieldAttributes.Public);
        owner.InjectFieldContext("B",_app.SystemTypes.SystemInt64Type,FieldAttributes.Public);
        var type=new GenericInstanceTypeAnalysisContext(owner,[]);
        var method=owner.InjectMethodContext("Flow",_app.SystemTypes.SystemVoidType,MethodAttributes.Static);
        var frame=new LocalVariable("frame",new Register(null,"stack_-40"),type);
        var slot=new LocalVariable("part",new Register(null,"stack_-38"));
        var output=new LocalVariable("value",new Register(null,"X0"));
        var read=new Instruction(1,OpCode.Move,output,slot);
        var init=new Instruction(0,OpCode.Move,frame,new Immediate(0));
        method.ControlFlowGraph=new ISILControlFlowGraph(initializedFirst?[init,read,new(2,OpCode.Return)]:[read,init,new(2,OpCode.Return)]);
        method.Locals=[frame,slot,output];
        Assert.That(StructSlotFieldTyping.Run(method),Is.EqualTo(initializedFirst));
        if(initializedFirst)Assert.That(read.Operands[1],Is.TypeOf<FieldReference>());
        else Assert.That(read.Operands[1],Is.SameAs(slot));
    }

    [TestCase(false)] [TestCase(true)]
    public void RejectedWideOrOrderedReadsDoNotSelectOneNarrowNestedMember(bool ordered)
    {
        var t = _app.SystemTypes;
        var child = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Child", t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        child.InjectFieldContext("X", t.SystemSingleType, FieldAttributes.Public);
        child.InjectFieldContext("Y", t.SystemSingleType, FieldAttributes.Public);
        child.InjectFieldContext("Z", t.SystemSingleType, FieldAttributes.Public);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Outer", t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("A", new GenericInstanceTypeAnalysisContext(child, []), FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var method = owner.InjectMethodContext("Run", t.SystemVoidType, MethodAttributes.Static);
        var frame = new LocalVariable("frame", new(null, "stack_-40"), type);
        var last = new LocalVariable("last", new(null, "stack_-38"));
        var result = new LocalVariable("result", new(null, "X0"));
        var read = new Instruction(1, OpCode.Move, result, last)
            { MemoryAccessSize = ordered ? 4 : 8, NativeMemoryAccess = new(ordered ? 4 : 8, ordered ? 32 : 64, false, false, ordered) };
        method.ControlFlowGraph = new([new(0, OpCode.Move, frame, new Immediate(0)), read, new(2, OpCode.Return)]);
        method.Locals = [frame, last, result];
        for (var n = 0; n < 3; n++)
        {
            Assert.That(StructSlotFieldTyping.Run(method), Is.False);
            Assert.That(read.Operands[1], Is.SameAs(last));
            Assert.That(method.ControlFlowGraph.Instructions.Count(), Is.EqualTo(3));
            Assert.That(result.Type, Is.Null);
        }
    }
}
