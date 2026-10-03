using System;
using System.Linq;
using System.Reflection;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using OpCode = Cpp2IL.Core.ISIL.OpCode;

namespace Cpp2IL.Core.Tests.Analysis;

public class RecursiveFieldAddressTests
{
    [TestCase(false)] [TestCase(true)]
    public void NullableAddressWhichMayNeverBeReadIsNotChangedToLdflda(bool fieldBase)
    {
        var app=TestGameLoader.LoadSimple2019Game(); var t=app.SystemTypes;
        var color=app.AllTypes.First(c=>c.FullName=="UnityEngine.Color");
        var definition=new InjectedTypeAnalysisContext(app.Assemblies.First(),"Tests","NullableSkin",t.SystemObjectType,TypeAttributes.Public);
        definition.InjectFieldContext("color",color,FieldAttributes.Public);
        var skin=new GenericInstanceTypeAnalysisContext(definition,[]);
        var parent=new InjectedTypeAnalysisContext(app.Assemblies.First(),"Tests","Parent",t.SystemObjectType,TypeAttributes.Public);
        var field=parent.InjectFieldContext("skin",skin,FieldAttributes.Public);
        var method=parent.InjectMethodContext("Run",t.SystemVoidType,MethodAttributes.Static);
        var owner=new LocalVariable("owner",new(null,"OWNER"),fieldBase ? parent : skin);
        var address=new LocalVariable("address",new(null,"ADDRESS"));
        IOperand source=fieldBase ? new FieldReference(field,owner,16) : owner;
        var add=new Instruction(0,OpCode.Add,address,source,new Immediate(20)) { IntegerArithmeticWidth=64,Address=0x1000 };
        method.Locals=[owner,address]; method.ControlFlowGraph=new([add,new(1,OpCode.Return)]);
        Assert.That(InstanceFieldAddressRecovery.Run(method),Is.False,"An unused native address must not introduce a null dereference.");
        Assert.That(add.OpCode,Is.EqualTo(OpCode.Add));
    }

    [TestCase(2)] [TestCase(6)] [TestCase(16)]
    public void ScalarInteriorAndPastEndAreNotInventedFields(int offset)
    {
        var app=TestGameLoader.LoadSimple2019Game();
        var color=app.AllTypes.First(t=>t.FullName=="UnityEngine.Color");
        Assert.That(RecursiveFieldAccess.AddressPath(color,offset,app.Binary.PointerSizeBytes),Is.Null);
    }

    [Test]
    public void ReferenceSlotIsNotTraversedAsInlineStorage()
    {
        var app=TestGameLoader.LoadSimple2019Game();
        var def=new InjectedTypeAnalysisContext(app.Assemblies.First(),"Tests","ReferenceSlot",app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        def.InjectFieldContext("reference",app.SystemTypes.SystemStringType,FieldAttributes.Public);
        var owner=new GenericInstanceTypeAnalysisContext(def,[]);
        Assert.That(RecursiveFieldAccess.AddressPath(owner,20,8),Is.Null);
    }

    [TestCase(false, false, 1)] [TestCase(false, true, 1)]
    [TestCase(true, false, 1)] [TestCase(true, true, 1)]
    [TestCase(false, false, 2)] [TestCase(false, true, 2)]
    [TestCase(true, false, 2)] [TestCase(true, true, 2)]
    public void BranchSelectedNestedFieldUsesManagedAddressAndUpdatesOriginalObject(bool fieldBase, bool other, int component)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        GenericInstanceTypeAnalysisContext Record(bool value, params (string Name, TypeAnalysisContext Type)[] fields)
        {
            var def = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "Nested" + Guid.NewGuid().ToString("N"),
                value ? t.SystemValueTypeType : t.SystemObjectType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            foreach (var (name, type) in fields) def.InjectFieldContext(name, type, FieldAttributes.Public);
            return new(def, []);
        }
        var color = Record(true, ("r",t.SystemSingleType),("g",t.SystemSingleType),("b",t.SystemSingleType),("a",t.SystemSingleType));
        var skin = Record(false, ("on",color),("off",color));
        var container = Record(false, ("skin",skin));
        var input = fieldBase ? container : skin;
        var method = ((InjectedTypeAnalysisContext)skin.GenericType).InjectMethodContext("Run", t.SystemSingleType,
            MethodAttributes.Public | MethodAttributes.Static, input, t.SystemBooleanType);
        var source = new LocalVariable(method.Parameters[0].ParameterName, new(null,"P0"), input) { ParameterIndex=0 };
        var condition = new LocalVariable(method.Parameters[1].ParameterName, new(null,"P1"), t.SystemBooleanType) { ParameterIndex=1 };
        var address = new LocalVariable("address", new(null,"ADDRESS"));
        var result = new LocalVariable("result", new(null,"RESULT"),t.SystemSingleType);
        IOperand owner = fieldBase ? new FieldReference(new ConcreteGenericFieldAnalysisContext(container.GenericType.Fields[0],container),source,16) : source;
        var left = new Instruction(3,OpCode.Add,address,owner,new Immediate(16+component*4)) { IntegerArithmeticWidth=64,Address=0x1004 };
        var right = new Instruction(5,OpCode.Add,address,owner,new Immediate(32+component*4)) { IntegerArithmeticWidth=64,Address=0x100C };
        var read = new Instruction(6,OpCode.Move,result,new MemoryOperand(address)) { MemoryAccessSize=4,NativeMemoryAccess=new(4,32,false,true,false),Address=0x1010 };
        var write = new Instruction(7,OpCode.Move,new MemoryOperand(address),new FloatLiteral(99)) { MemoryAccessSize=4,NativeMemoryAccess=new(4,32,false,true,false),Address=0x1014 };
        var isNull=new LocalVariable("isNull",new(null,"NULL"),t.SystemBooleanType);
        var nullReturn=new Instruction(9,OpCode.Return,new FloatLiteral(0));
        method.ControlFlowGraph = new([new(0,OpCode.CheckEqual,isNull,owner,new Immediate(0)),new(1,OpCode.ConditionalJump,nullReturn,isNull),
            new(2,OpCode.ConditionalJump,right,condition),left,new(4,OpCode.Jump,read),right,read,write,new(8,OpCode.Return,result),nullReturn]);
        method.ParameterLocals=[source,condition]; method.Locals=[source,condition,address,result,isNull]; method.AnalysisWarnings=[];
        Assert.That(InstanceFieldAddressRecovery.Run(method),Is.True);
        Assert.That(address.Type,Is.TypeOf<ByRefTypeAnalysisContext>());
        Assert.That(((ByRefTypeAnalysisContext)address.Type!).ElementType,Is.SameAs(t.SystemSingleType));
        Assert.That(ScalarMemoryRecovery.TryLift(read,8),Is.True);
        Assert.That(ScalarMemoryRecovery.TryLift(write,8),Is.True);
        var harness = new AggregateExecutionHarness(app);
        var run = harness.Emit(method).GetMethod("Run")!;
        object[] leaves=[1f,2f,3f,4f,10f,20f,30f,40f]; var index=0;
        var instance=AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType,leaves,ref index);
        Assert.That(run.Invoke(null,[instance,other]),Is.EqualTo(other ? component==1 ? 20f : 30f : component==1 ? 2f : 3f));
        leaves[(other ? 4 : 0)+component]=99f;
        Assert.That(AggregateExecutionHarness.Flatten(instance),Is.EqualTo(leaves),"Write must reach the chosen field, preserving all other components.");
        var body=harness.Owner.Methods.Single(m=>m.Name=="Run").CilMethodBody!;
        Assert.That(body.Instructions.Count(i=>i.OpCode==CilOpCodes.Ldflda),Is.GreaterThanOrEqualTo(4));
        Assert.That(body.Instructions.Any(i=>i.OpCode==CilOpCodes.Add),Is.False,"No native pointer arithmetic may remain in this field access.");
    }
}
