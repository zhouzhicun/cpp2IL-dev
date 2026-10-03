using System.Collections.Generic;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class InterfaceSlotExtensionTests
{
    private ApplicationAnalysisContext _app=null!;
    [OneTimeSetUp] public void Load()=>_app=TestGameLoader.LoadSimple2019Game();

    [TestCase(4,false,false,true)]
    [TestCase(8,false,false,false)]
    [TestCase(4,true,false,false)]
    [TestCase(4,false,true,false)]
    public void SlotLookupFollowsOnlyTheSignedWordLoad(int loadBytes,bool unsigned,bool byteTruncation,bool expected)
    {
        LocalVariable V(string name)=>new(name,new Register(null,name));
        var t=_app.SystemTypes;var source=V("source");var low=V("low");var wide=V("wide");
        var load=new Instruction(0,OpCode.Move,source,new MemoryOperand(V("entry"))){MemoryAccessSize=loadBytes};
        var narrowType=byteTruncation?t.SystemByteType:unsigned?t.SystemUInt32Type:t.SystemInt32Type;
        var narrow=new Instruction(1,OpCode.Convert,low,narrowType,source);
        var extension=new Instruction(2,OpCode.Convert,wide,unsigned?t.SystemUInt64Type:t.SystemInt64Type,low,narrowType);
        Dictionary<LocalVariable,Instruction> definitions=new(){{source,load},{low,narrow},{wide,extension}};
        Assert.That(InterfaceDispatchRecovery.ChaseSlotIndex(definitions,wide),Is.SameAs(expected?load:extension));
    }

    [TestCase(32, true), TestCase(64, false)]
    public void WordSizedSlotAdditionCanPrecedeTheExtension(int width, bool expected)
    {
        LocalVariable V(string name)=>new(name,new Register(null,name));
        var t=_app.SystemTypes;var source=V("source");var sum=V("sum");var low=V("low");var wide=V("wide");
        var load=new Instruction(0,OpCode.Move,source,new MemoryOperand(V("entry"))){MemoryAccessSize=4};
        var add=new Instruction(1,OpCode.Add,sum,source,new Immediate(2)){IntegerArithmeticWidth=width};
        var narrow=new Instruction(2,OpCode.Convert,low,t.SystemInt32Type,sum);
        var extension=new Instruction(3,OpCode.Convert,wide,t.SystemInt64Type,low,t.SystemInt32Type);
        Dictionary<LocalVariable,Instruction> definitions=new(){{source,load},{sum,add},{low,narrow},{wide,extension}};
        Assert.That(InterfaceDispatchRecovery.ChaseSlotIndex(definitions,wide),Is.SameAs(expected?add:extension));
    }

    [TestCase(32, true), TestCase(64, false)]
    public void FoldedInterfaceOffsetWordLoadCanPrecedeTheExtension(int width, bool expected)
    {
        LocalVariable V(string name)=>new(name,new Register(null,name));
        var t=_app.SystemTypes;var sum=V("sum");var low=V("low");var wide=V("wide");
        var add=new Instruction(0,OpCode.Add,sum,new MemoryOperand(V("interfaceOffsetPair")),new Immediate(3))
            {IntegerArithmeticWidth=width};
        var narrow=new Instruction(1,OpCode.Convert,low,t.SystemInt32Type,sum);
        var extension=new Instruction(2,OpCode.Convert,wide,t.SystemInt64Type,low,t.SystemInt32Type);
        Dictionary<LocalVariable,Instruction> definitions=new(){{sum,add},{low,narrow},{wide,extension}};
        Assert.That(InterfaceDispatchRecovery.ChaseSlotIndex(definitions,wide),Is.SameAs(expected?add:extension));
    }
}
