using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis.HighLevel;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class HighLevelExpressionTests
{
    private ApplicationAnalysisContext _app=null!;
    [OneTimeSetUp] public void Load()=>_app=TestGameLoader.LoadSimple2019Game();
    private MethodAnalysisContext Flow(params Instruction[] body)
    {
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Tests","HL"+Guid.NewGuid().ToString("N"),_app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Run",_app.SystemTypes.SystemInt32Type,MethodAttributes.Public|MethodAttributes.Static);
        method.ControlFlowGraph=new(body.ToList());method.Locals=[];method.ParameterLocals=[];method.AnalysisWarnings=[];
        return method;
    }
    private static HighStatement[] Statements(HighLevelMethod body)=>body.Blocks.SelectMany(b=>b.Statements).Where(s=>s.Kind!=HighStatementKind.Nop).ToArray();

    [Test]
    public void UnknownCallArgumentRemainsAnUnknownEffect()
    {
        var f=Flow();
        var callee=((InjectedTypeAnalysisContext)f.DeclaringType!).InjectMethodContext("Take",_app.SystemTypes.SystemVoidType,MethodAttributes.Public|MethodAttributes.Static,_app.SystemTypes.SystemInt32Type);
        var local=new LocalVariable("x",new(null,"X"),_app.SystemTypes.SystemInt32Type);
        f.ControlFlowGraph=new([new(0,OpCode.CallVoid,callee,new MemoryOperand(local)){Address=0x100,CallArgumentLayout=CallArgumentLayout.Signature},new(1,OpCode.Return,new Immediate(0))]);
        Assert.That(Statements(HighLevelBuilder.Build(f))[0].Effects.HasFlag(HighEffects.Unknown),Is.True);
    }

    [Test]
    public void NativeExceptionRegionsCannotDisappearFromTheHighLevelContract()
    {
        var f=Flow(new Instruction(0,OpCode.Return,new Immediate(0)));
        f.NativeUnwindInfo=new ElfUnwindIndex.Frame(0,0x1000,0x1100,0x2000,[new(0x1004,0x1008,0x1080,0)],null);
        Assert.That(HighLevelBuilder.Build(f).Diagnostics.Any(d=>d.Reason.Contains("exception",StringComparison.OrdinalIgnoreCase)),Is.True);
    }

    [Test]
    public void ArrayFieldAddressStaysAReferenceAndRetainsRealFieldIdentity()
    {
        var color=_app.AllTypes.Single(t=>t.FullName=="UnityEngine.Color");var green=color.Fields.Single(f=>f.Name=="g");
        var array=new LocalVariable("a",new(null,"A"),new SzArrayTypeAnalysisContext(color));
        var index=new LocalVariable("i",new(null,"I"),_app.SystemTypes.SystemInt32Type);
        var owner=new LocalVariable("r",new(null,"R"),new ByRefTypeAnalysisContext(color));
        var leaf=new LocalVariable("p",new(null,"P"),new ByRefTypeAnalysisContext(_app.SystemTypes.SystemSingleType));
        var f=Flow(new(0,OpCode.Move,owner,new AddressOf(new ArrayAccess(array,index))){Address=0x1000},
            new(1,OpCode.Move,leaf,new AddressOf(new FieldReference(green,owner,4))){Address=0x1004},new(2,OpCode.Return,new Immediate(0)));
        var h=HighLevelBuilder.Build(f);var statements=Statements(h);
        Assert.That(statements.Length,Is.EqualTo(3));
        Assert.That(statements[0].Value!.Kind,Is.EqualTo(HighValueKind.Address));
        Assert.That(statements[0].Value!.Arguments[0].Kind,Is.EqualTo(HighValueKind.ArrayElement));
        var address=statements[1].Value!;
        Assert.That(address.Kind,Is.EqualTo(HighValueKind.Address));
        Assert.That(address.Type,Is.TypeOf<ByRefTypeAnalysisContext>());
        Assert.That(address.Arguments[0].Field,Is.SameAs(green));
        Assert.That(statements[1].Evidence.Address,Is.EqualTo(0x1004));
        owner.Name="changed";owner.Type=null;
        Assert.That(h.Locals.Single(l=>l.Name=="r").Type,Is.TypeOf<ByRefTypeAnalysisContext>());
    }

    [Test]
    public void WriteCallReadOrderIsPreservedAndSetterIdentityIsNotGuessed()
    {
        var rect=_app.AllTypes.Single(t=>t.FullName=="UnityEngine.Rect");var field=rect.Fields.Single(f=>f.Name=="m_XMin");
        var setter=rect.Properties.Single(p=>p.Name=="x").Setter!;
        var receiver=new LocalVariable("self",new(null,"SELF"),new ByRefTypeAnalysisContext(rect));
        var value=new LocalVariable("v",new(null,"V"),_app.SystemTypes.SystemSingleType);
        var f=Flow(new(0,OpCode.Move,new FieldReference(field,receiver,0),value){Address=0x10},
            new(1,OpCode.CallVoid,setter,receiver,value){Address=0x20,CallArgumentLayout=CallArgumentLayout.Signature},
            new(2,OpCode.Move,value,new FieldReference(field,receiver,0)){Address=0x30},new(3,OpCode.Return,new Immediate(0)));
        var s=Statements(HighLevelBuilder.Build(f));
        Assert.That(s.Select(x=>x.Evidence.Address).Take(3),Is.EqualTo(new ulong[]{0x10,0x20,0x30}));
        Assert.That(s[0].Effects.HasFlag(HighEffects.WriteMemory),Is.True);
        Assert.That(s[1].Value!.Method,Is.SameAs(setter));
        Assert.That(s[1].Value!.Accessor!.IsWrite,Is.True);
        Assert.That(s[2].Effects.HasFlag(HighEffects.ReadMemory),Is.True);
    }

    [Test]
    public void UnknownMemoryAndUnsupportedOperationsKeepNativeDiagnostics()
    {
        var v=new LocalVariable("v",new(null,"V"),_app.SystemTypes.SystemInt32Type);
        var f=Flow(new(0,OpCode.Move,v,new MemoryOperand(v,addend:8)){Address=0x1234,MemoryAccessSize=4},
            new(1,OpCode.ReadCallResult,v,new Immediate(0)){Address=0x1238},new(2,OpCode.Return,v));
        var h=HighLevelBuilder.Build(f);
        Assert.That(h.Diagnostics.Select(d=>d.Address),Does.Contain(0x1234UL).And.Contain(0x1238UL));
        Assert.That(Statements(h)[0].Value!.Kind,Is.EqualTo(HighValueKind.Unsupported));
        Assert.That(Statements(h)[0].Evidence.MemoryWidth,Is.EqualTo(4));
    }

    [Test]
    public void BranchEdgesAndMachineArithmeticWidthSurviveTheSnapshot()
    {
        var v=new LocalVariable("v",new(null,"V"),_app.SystemTypes.SystemInt32Type);
        var c=new LocalVariable("c",new(null,"C"),_app.SystemTypes.SystemBooleanType);
        var last=new Instruction(4,OpCode.Return,v);
        var f=Flow(new(0,OpCode.Add,v,v,new Immediate(1)){Address=0x100,IntegerArithmeticWidth=32},
            new(1,OpCode.CheckEqual,c,v,new Immediate(0)){Address=0x104,IntegerComparisonWidth=32},
            new(2,OpCode.ConditionalJump,last,c){Address=0x108},new(3,OpCode.Return,new Immediate(1)),last);
        var h=HighLevelBuilder.Build(f);var s=Statements(h);
        Assert.That(s[0].Evidence.IntegerWidth,Is.EqualTo(32));
        var branch=s.Single(x=>x.Kind==HighStatementKind.ConditionalJump);
        Assert.That(h.Blocks.Single(b=>b.Statements.Contains(branch)).Successors,Does.Contain(branch.BranchTarget!.Value));
    }
}
