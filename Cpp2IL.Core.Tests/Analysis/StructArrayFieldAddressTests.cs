using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Tests.Analysis;

public class StructArrayFieldAddressTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private sealed record Flow(MethodAnalysisContext Method, Instruction Scale, Instruction Read, Instruction Store, LocalVariable Index, LocalVariable Scaled);

    private Flow Build(bool multiply = false, bool biased = false, int size = 32)
    {
        var t = _app.SystemTypes;
        var definition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Flags" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        definition.InjectFieldContext("Head", t.SystemInt64Type, FieldAttributes.Public);
        definition.InjectFieldContext("isExpand", t.SystemBooleanType, FieldAttributes.Public);
        definition.InjectFieldContext("Neighbor", t.SystemBooleanType, FieldAttributes.Public);
        definition.InjectFieldContext("Middle", t.SystemInt64Type, FieldAttributes.Public);
        if (size == 32) definition.InjectFieldContext("Tail", t.SystemInt64Type, FieldAttributes.Public);
        var element = new GenericInstanceTypeAnalysisContext(definition, []);
        Assert.That(TypeSizes.UnboxedSize(element, 8), Is.EqualTo(size));
        var method = definition.InjectMethodContext("Toggle", t.SystemBooleanType, MethodAttributes.Public | MethodAttributes.Static,
            new SzArrayTypeAnalysisContext(element), t.SystemInt64Type);
        var p = method.Parameters.Select((a,i)=>new LocalVariable(a.ParameterName,new Register(null,"P"+i),a.ParameterType){ParameterIndex=i}).ToArray();
        var scaled = new LocalVariable("bytes",new Register(null,"X10"),t.SystemInt64Type);
        var offset = new LocalVariable("offset",new Register(null,"X11"),t.SystemInt64Type);
        var result = new LocalVariable("result",new Register(null,"W9"));
        var scale = new Instruction(0,multiply?OpCode.Multiply:OpCode.ShiftLeft,scaled,p[1],new Immediate(multiply?size:5))
            {IntegerShiftWidth=multiply?0:64,IntegerArithmeticWidth=multiply?64:0};
        var bias = new Instruction(1,OpCode.Add,offset,scaled,new Immediate(size)){IntegerArithmeticWidth=64};
        MemoryOperand Memory()=>new(p[0],biased?offset:scaled,40,1);
        var read = new Instruction(2,OpCode.Xor,result,Memory(),new Immediate(1)){IntegerArithmeticWidth=32,MemoryAccessSize=1,NativeMemoryAccess=new(1,32,false,false,false)};
        var store = new Instruction(3,OpCode.Move,Memory(),result){MemoryAccessSize=1,NativeMemoryAccess=new(1,32,false,false,false)};
        method.ControlFlowGraph=new(biased?[scale,bias,read,store,new(4,OpCode.Return,result)]:[scale,read,store,new(4,OpCode.Return,result)]);
        method.AnalysisWarnings=[]; method.Locals=[..p,scaled,offset,result]; method.ParameterLocals=[..p];
        return new(method,scale,read,store,p[1],scaled);
    }

    [TestCase("stride"),TestCase("word_scale"),TestCase("outside"),TestCase("padding"),TestCase("ordered"),
     TestCase("domain"),TestCase("width"),TestCase("register"),TestCase("redefined"),TestCase("escaped")]
    public void UnprovedScalarByteAddressRemainsUnresolved(string boundary)
    {
        var f=Build(true,false,24);
        var result=(LocalVariable)f.Read.Operands[0];result.Type=_app.SystemTypes.SystemInt64Type;
        f.Read.OpCode=OpCode.Move;f.Read.SetOperands(result,new MemoryOperand(f.Method.ParameterLocals[0],f.Scaled,32,1));
        f.Read.MemoryAccessSize=8;f.Read.NativeMemoryAccess=new(8,64,false,false,false);
        var block=f.Method.ControlFlowGraph!.Blocks.Single(b=>b.Instructions.Contains(f.Read));
        switch(boundary)
        {
            case "stride":f.Scale.SetOperand(2,new Immediate(32));break;
            case "word_scale":f.Scale.IntegerArithmeticWidth=32;break;
            case "outside":f.Read.SetOperand(1,new MemoryOperand(f.Method.ParameterLocals[0],f.Scaled,56,1));break;
            case "padding":f.Read.SetOperand(1,new MemoryOperand(f.Method.ParameterLocals[0],f.Scaled,44,1));break;
            case "ordered":f.Read.NativeMemoryAccess=new(8,64,false,false,true);break;
            case "domain":f.Read.NativeMemoryAccess=new(8,64,false,true,false);break;
            case "width":f.Read.MemoryAccessSize=4;break;
            case "register":f.Read.NativeMemoryAccess=new(8,32,false,false,false);break;
            case "redefined":block.Instructions.Insert(1,new(8,OpCode.Move,f.Index,new Immediate(2)));break;
            case "escaped":block.Instructions.Insert(0,new(8,OpCode.Move,new LocalVariable("address",new Register(null,"ADDRESS")),new AddressOf(f.Index)));break;
        }
        ArrayRecovery.Run(f.Method);
        Assert.That(f.Read.Operands[1],Is.TypeOf<MemoryOperand>());
    }

    // A missing field-address rewrite or a value-copy rewrite loses the actual array write.
    [TestCase(false,false,32),TestCase(true,false,32),TestCase(true,true,32),TestCase(true,false,24)]
    public void GeneratedIlTogglesTheOriginalElementAndPreservesNeighbors(bool multiply,bool biased,int size)
    {
        var f=Build(multiply,biased,size); ArrayRecovery.Run(f.Method); TypeInference.Run(f.Method);
        Assert.That(f.Read.Operands[1],Is.TypeOf<FieldReference>());
        Assert.That(f.Store.Operands[0],Is.TypeOf<FieldReference>());
        var before=f.Method.ControlFlowGraph!.Instructions.Select(i=>i.ToString()).ToArray();
        ArrayRecovery.Run(f.Method);
        Assert.That(f.Method.ControlFlowGraph.Instructions.Select(i=>i.ToString()),Is.EqualTo(before));
        DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run=new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Toggle")!;
        var element=run.GetParameters()[0].ParameterType.GetElementType()!;
        var flag=element.GetField("isExpand")!;
        for(var trial=0;trial<60;trial++)
        {
            var array=Array.CreateInstance(element,3);
            for(var i=0;i<3;i++)
            {
                var value=Activator.CreateInstance(element)!;
                element.GetField("Head")!.SetValue(value,0x1234567800000000L+i);
                flag.SetValue(value,(trial+i)%2==0);
                element.GetField("Neighbor")!.SetValue(value,i%2==0);
                element.GetField("Middle")!.SetValue(value,long.MinValue+i);
                element.GetField("Tail")?.SetValue(value,long.MaxValue-i);
                array.SetValue(value,i);
            }
            var index=trial%3; var arg=biased?index-1:index; var old=(bool)flag.GetValue(array.GetValue(index))!;
            Assert.That(run.Invoke(null,[array,(long)arg]),Is.EqualTo(!old));
            for(var i=0;i<3;i++)
            {
                var value=array.GetValue(i)!;
                Assert.That(flag.GetValue(value),Is.EqualTo(i==index?!old:(trial+i)%2==0));
                Assert.That(element.GetField("Head")!.GetValue(value),Is.EqualTo(0x1234567800000000L+i));
                Assert.That(element.GetField("Neighbor")!.GetValue(value),Is.EqualTo(i%2==0));
                Assert.That(element.GetField("Middle")!.GetValue(value),Is.EqualTo(long.MinValue+i));
                if(size==32)Assert.That(element.GetField("Tail")!.GetValue(value),Is.EqualTo(long.MaxValue-i));
            }
        }
    }

    [TestCase("stride"),TestCase("word_scale"),TestCase("redefined_source"),TestCase("future_definition"),TestCase("wide_load"),TestCase("ordered"),TestCase("narrow_copy"),TestCase("escaped_source"),TestCase("multiple_definitions"),TestCase("interior_alias"),TestCase("field_write")]
    public void UnprovedAddressOrTransferRemainsUnresolved(string boundary)
    {
        var f=Build(); var block=f.Method.ControlFlowGraph!.Blocks.Single(b=>b.Instructions.Contains(f.Scale));
        switch(boundary)
        {
            case "stride":f.Scale.SetOperand(2,new Immediate(6));break;
            case "word_scale":f.Scale.IntegerShiftWidth=32;break;
            case "redefined_source":block.Instructions.Insert(1,new(9,OpCode.Move,f.Index,new Immediate(2)));break;
            case "future_definition":block.Instructions.Remove(f.Scale);block.Instructions.Insert(block.Instructions.IndexOf(f.Store)+1,f.Scale);break;
            case "wide_load":f.Read.MemoryAccessSize=8;f.Read.NativeMemoryAccess=new(8,64,false,false,false);break;
            case "ordered":f.Read.NativeMemoryAccess=new(1,32,false,false,true);break;
            case "narrow_copy":
                var narrow=new LocalVariable("narrow",new Register(null,"W10"),_app.SystemTypes.SystemInt32Type);
                block.Instructions.Insert(1,new(9,OpCode.Move,narrow,f.Scaled));
                var memory=(MemoryOperand)f.Read.Operands[1];
                f.Read.SetOperand(1,new MemoryOperand(memory.Base,narrow,memory.Addend,memory.Scale));
                break;
            case "escaped_source":
                block.Instructions.Insert(0,new(9,OpCode.Move,new LocalVariable("address",new Register(null,"X8")),new AddressOf(f.Index)));
                break;
            case "multiple_definitions":
                block.Instructions.Insert(1,new(9,OpCode.Move,f.Scaled,new Immediate(64)));
                break;
            case "interior_alias":
                var address=new LocalVariable("address",new Register(null,"X8"));
                var interior=new FieldReference(_app.SystemTypes.SystemInt64Type.Fields.Single(x=>!x.IsStatic),f.Index,0);
                block.Instructions.Insert(1,new(9,OpCode.Move,address,new AddressOf(interior)));
                break;
            case "field_write":
                var field=new FieldReference(_app.SystemTypes.SystemInt64Type.Fields.Single(x=>!x.IsStatic),f.Index,0);
                block.Instructions.Insert(1,new(9,OpCode.Move,field,new Immediate(2)));
                break;
        }
        ArrayRecovery.Run(f.Method);
        Assert.That(f.Read.Operands[1],Is.TypeOf<MemoryOperand>());
    }

    [Test]
    public void BiasedWideIndexDoesNotWrapIntoAnInBoundsElement()
    {
        var f=Build(true,true); ArrayRecovery.Run(f.Method); TypeInference.Run(f.Method);
        DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run=new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Toggle")!;
        var array=Array.CreateInstance(run.GetParameters()[0].ParameterType.GetElementType()!,3);
        Assert.That(()=>run.Invoke(null,[array,1L<<32]),Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<IndexOutOfRangeException>());
    }

    [TestCase(false),TestCase(true)]
    public void ReferenceFieldUsesPointerWidthAndWritesBackTheSameObject(bool objectField)
    {
        var t=_app.SystemTypes;
        var referenceType=objectField?t.SystemObjectType:t.SystemStringType;
        var definition=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","References"+Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType,TypeAttributes.Public|TypeAttributes.SequentialLayout);
        definition.InjectFieldContext("Head",t.SystemInt64Type,FieldAttributes.Public);
        definition.InjectFieldContext("Value",referenceType,FieldAttributes.Public);
        definition.InjectFieldContext("Tail",t.SystemInt64Type,FieldAttributes.Public);
        var element=new GenericInstanceTypeAnalysisContext(definition,[]);
        Assert.That(TypeSizes.UnboxedSize(element,8),Is.EqualTo(24));
        var method=definition.InjectMethodContext("Replace",referenceType,MethodAttributes.Public|MethodAttributes.Static,
            new SzArrayTypeAnalysisContext(element),t.SystemInt64Type,referenceType);
        var p=method.Parameters.Select((a,i)=>new LocalVariable(a.ParameterName,new Register(null,"P"+i),a.ParameterType){ParameterIndex=i}).ToArray();
        var scaled=new LocalVariable("bytes",new Register(null,"X10"),t.SystemInt64Type);
        var old=new LocalVariable("old",new Register(null,"X11"),referenceType);
        var read=new Instruction(1,OpCode.Move,old,new MemoryOperand(p[0],scaled,40,1)){MemoryAccessSize=8,NativeMemoryAccess=new(8,64,false,false,false)};
        var store=new Instruction(2,OpCode.Move,new MemoryOperand(p[0],scaled,40,1),p[2]){MemoryAccessSize=8,NativeMemoryAccess=read.NativeMemoryAccess};
        method.ControlFlowGraph=new([new(0,OpCode.Multiply,scaled,p[1],new Immediate(24)){IntegerArithmeticWidth=64},read,store,new(3,OpCode.Return,old)]);
        method.Locals=[..p,scaled,old];method.ParameterLocals=[..p];method.AnalysisWarnings=[];
        ArrayRecovery.Run(method);
        Assert.That(read.Operands[1],Is.TypeOf<FieldReference>());
        Assert.That(store.Operands[0],Is.TypeOf<FieldReference>());
        DeadCodeEliminator.Run(method);LocalVariables.RemoveUnused(method);
        var run=new AggregateExecutionHarness(_app).Emit(method).GetMethod("Replace")!;
        var type=run.GetParameters()[0].ParameterType.GetElementType()!;
        var array=Array.CreateInstance(type,3);var original=new string('o',3);var replacement=new string('r',5);
        for(var i=0;i<3;i++)
        {
            var value=Activator.CreateInstance(type)!;
            type.GetField("Head")!.SetValue(value,123L+i);type.GetField("Value")!.SetValue(value,original);type.GetField("Tail")!.SetValue(value,-456L-i);
            array.SetValue(value,i);
        }
        Assert.That(run.Invoke(null,[array,1L,replacement]),Is.SameAs(original));
        for(var i=0;i<3;i++)
        {
            var value=array.GetValue(i)!;
            Assert.That(type.GetField("Value")!.GetValue(value),Is.SameAs(i==1?replacement:original));
            Assert.That(type.GetField("Head")!.GetValue(value),Is.EqualTo(123L+i));
            Assert.That(type.GetField("Tail")!.GetValue(value),Is.EqualTo(-456L-i));
        }
        Assert.That(run.Invoke(null,[array,1L,null]),Is.SameAs(replacement));
        Assert.That(type.GetField("Value")!.GetValue(array.GetValue(1)),Is.Null);
    }

    [TestCase("array"),TestCase("index"),TestCase("reused_pointer")]
    public void HoistedAddressDoesNotFollowLaterSourceAssignments(string changed)
    {
        var f=Build();var block=f.Method.ControlFlowGraph!.Blocks.Single(b=>b.Instructions.Contains(f.Scale));
        var array=f.Method.ParameterLocals[0];
        var pointer=new LocalVariable("pointer",new Register(null,"X12"));
        block.Instructions.Insert(1,new(8,OpCode.Add,pointer,array,f.Scaled){IntegerArithmeticWidth=64});
        block.Instructions.Insert(2,new(9,OpCode.Move,changed=="array"?array:changed=="reused_pointer"?f.Index:f.Scaled,new Immediate(0)));
        if(changed=="reused_pointer")block.Instructions.Insert(block.Instructions.IndexOf(f.Store)+1,new(10,OpCode.Move,pointer,new Immediate(0)));
        f.Read.SetOperand(1,new MemoryOperand(pointer,addend:40));
        f.Store.SetOperand(0,new MemoryOperand(pointer,addend:40));
        ArrayRecovery.Run(f.Method);
        Assert.That(f.Read.Operands[1],Is.TypeOf<MemoryOperand>());
        Assert.That(((MemoryOperand)f.Read.Operands[1]).Base,Is.SameAs(pointer));
        ArrayRecovery.Run(f.Method);
        Assert.That(f.Read.Operands[1],Is.TypeOf<MemoryOperand>());
    }

    [TestCase(false),TestCase(true)]
    public void AddressSnapshotCanUseLoopIndexUpdatedAfterTheAccess(bool narrow)
    {
        var f = Build();
        var block = f.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(f.Scale));
        var index = f.Index;
        if (narrow)
        {
            index = new LocalVariable("wordIndex", new Register(null,"W13"), _app.SystemTypes.SystemInt32Type);
            f.Method.Locals.Add(index);
            block.Instructions.Insert(0,new(7,OpCode.Subtract,index,f.Index,new Immediate(1)){IntegerArithmeticWidth=32});
            f.Scale.SetOperand(1,index);
        }
        var pointer = new LocalVariable("pointer",new Register(null,"X12"));
        block.Instructions.Insert(block.Instructions.IndexOf(f.Scale)+1,new(8,OpCode.Add,pointer,f.Method.ParameterLocals[0],f.Scaled){IntegerArithmeticWidth=64});
        // The later definition must not invalidate this earlier snapshot.
        block.Instructions.Insert(block.Instructions.IndexOf(f.Store)+1,new(9,OpCode.Move,index,new Immediate(2)));
        f.Read.SetOperand(1,new MemoryOperand(pointer,addend:40));
        f.Store.SetOperand(0,new MemoryOperand(pointer,addend:40));
        ArrayRecovery.Run(f.Method);
        Assert.That(f.Read.Operands[1],Is.TypeOf<FieldReference>());
        Assert.That(f.Store.Operands[0],Is.TypeOf<FieldReference>());
        TypeInference.Run(f.Method); DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Toggle")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        var array = Array.CreateInstance(element,3);
        for(var i=0;i<3;i++) array.SetValue(Activator.CreateInstance(element),i);
        Assert.That(run.Invoke(null,[array,narrow?2L:1L]),Is.EqualTo(true));
        Assert.That(element.GetField("isExpand")!.GetValue(array.GetValue(1)),Is.EqualTo(true));
        Assert.That(element.GetField("isExpand")!.GetValue(array.GetValue(2)),Is.EqualTo(false));
    }

    [TestCase(false),TestCase(true)]
    public void HoistedScalePreservesIntermediateWordTruncation(bool wide)
    {
        var f=Build();var block=f.Method.ControlFlowGraph!.Blocks.Single(b=>b.Instructions.Contains(f.Scale));
        f.Scale.SetOperand(2,new Immediate(1));
        var bytes=new LocalVariable("bytes2",new Register(null,"X11"),wide?_app.SystemTypes.SystemInt64Type:_app.SystemTypes.SystemInt32Type);
        var pointer=new LocalVariable("pointer",new Register(null,"X12"));
        block.Instructions.Insert(1,new(8,OpCode.ShiftLeft,bytes,f.Scaled,new Immediate(4)){IntegerShiftWidth=wide?64:32});
        block.Instructions.Insert(2,new(9,OpCode.Add,pointer,f.Method.ParameterLocals[0],bytes){IntegerArithmeticWidth=64});
        f.Read.SetOperand(1,new MemoryOperand(pointer,addend:40));
        f.Store.SetOperand(0,new MemoryOperand(pointer,addend:40));
        ArrayRecovery.Run(f.Method);
        Assert.That(f.Read.Operands[1],wide?Is.TypeOf<FieldReference>():Is.TypeOf<MemoryOperand>());
    }

    [TestCase(false), TestCase(true)]
    public void StabilityChecksEveryBranchBeforeTheUseButStopsAtEachLoopSnapshot(bool mutateBeforeUse)
    {
        var f = Build();
        var cfg = new Cpp2IL.Core.Graphs.ISILControlFlowGraph([]);
        var pointer = new LocalVariable("pointer", new Register(null,"X12"));
        var snapshot = new Cpp2IL.Core.Graphs.Block { ID = 2, Instructions = [f.Scale,
            new(8,OpCode.Add,pointer,f.Method.ParameterLocals[0],f.Scaled){IntegerArithmeticWidth=64}] };
        var left = new Cpp2IL.Core.Graphs.Block { ID = 3 };
        var right = new Cpp2IL.Core.Graphs.Block { ID = 4 };
        if (mutateBeforeUse) right.Instructions.Add(new(9,OpCode.Move,f.Index,new Immediate(2)));
        var use = new Cpp2IL.Core.Graphs.Block { ID = 5, Instructions = [f.Read, f.Store] };
        var update = new Cpp2IL.Core.Graphs.Block { ID = 6, Instructions = [new(10,OpCode.Add,f.Index,f.Index,new Immediate(1))] };
        void Link(Cpp2IL.Core.Graphs.Block a, Cpp2IL.Core.Graphs.Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        Link(cfg.EntryBlock,snapshot); Link(snapshot,left); Link(snapshot,right); Link(left,use); Link(right,use);
        Link(use,update); Link(update,snapshot); Link(update,cfg.ExitBlock);
        cfg.Blocks.AddRange([snapshot,left,right,use,update]);
        var normalizer = new StructFieldIndexNormalizer(cfg);
        Assert.That(normalizer.CanReuseHoistedBase(pointer,f.Read), Is.EqualTo(!mutateBeforeUse));
    }

    [TestCase(false), TestCase(true)]
    public void HoistTablesMustNotEraseNarrowPointersOrReusedShiftSnapshots(bool narrowPointer)
    {
        var f = Build();
        var block = f.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(f.Scale));
        var element = (GenericInstanceTypeAnalysisContext)((SzArrayTypeAnalysisContext)f.Method.ParameterLocals[0].Type!).ElementType;
        element.GenericType.Fields.RemoveAt(4);
        element.GenericType.Fields.RemoveAt(3); // long + two bools, padded to 16 bytes
        f.Scale.SetOperand(2, new Immediate(4));
        var pointer = new LocalVariable("pointer",new Register(null,"X12"));
        block.Instructions.Insert(1,new(8,OpCode.Add,pointer,f.Method.ParameterLocals[0],f.Scaled){IntegerArithmeticWidth=narrowPointer?32:64});
        if (!narrowPointer)
        {
            block.Instructions.Insert(2,new(9,OpCode.Move,f.Index,new Immediate(2)));
            block.Instructions.Insert(block.Instructions.IndexOf(f.Store)+1,new(10,OpCode.Move,f.Scaled,new Immediate(0)));
        }
        f.Read.SetOperand(1,new MemoryOperand(pointer,addend:40));
        f.Store.SetOperand(0,new MemoryOperand(pointer,addend:40));
        ArrayRecovery.Run(f.Method);
        Assert.That(f.Read.Operands[1],Is.TypeOf<MemoryOperand>());
        Assert.That(f.Store.Operands[0],Is.TypeOf<MemoryOperand>());
    }

    [Test]
    public void InPlaceParameterShiftDoesNotSubstituteItsAlreadyScaledValueForTheInput()
    {
        var f = Build();
        f.Scale.SetOperand(0,f.Index);
        f.Read.SetOperand(1,new MemoryOperand(f.Method.ParameterLocals[0],f.Index,40,1));
        f.Store.SetOperand(0,new MemoryOperand(f.Method.ParameterLocals[0],f.Index,40,1));
        var normalizer = new StructFieldIndexNormalizer(f.Method.ControlFlowGraph!);
        Assert.That(normalizer.Normalize((MemoryOperand)f.Read.Operands[1],f.Read,32,8),Is.Null);
    }

    [Test]
    public void IndexedStructArrayRecoversNestedScalarFieldsFromAnIndexSnapshot()
    {
        var t = _app.SystemTypes;
        var assembly = _app.Assemblies.First();
        var vector = new InjectedTypeAnalysisContext(assembly, "Independent", "Vector" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        vector.InjectFieldContext("x", t.SystemInt32Type, FieldAttributes.Public);
        vector.InjectFieldContext("y", t.SystemInt32Type, FieldAttributes.Public);
        var vectorType = new GenericInstanceTypeAnalysisContext(vector, []);
        var sheet = new InjectedTypeAnalysisContext(assembly, "Independent", "Sheet" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        sheet.InjectFieldContext("texture", t.SystemObjectType, FieldAttributes.Public);
        sheet.InjectFieldContext("textureSize", vectorType, FieldAttributes.Public);
        sheet.InjectFieldContext("spriteSize", vectorType, FieldAttributes.Public);
        sheet.InjectFieldContext("columns", t.SystemInt32Type, FieldAttributes.Public);
        sheet.InjectFieldContext("rows", t.SystemInt32Type, FieldAttributes.Public);
        sheet.InjectFieldContext("tail", t.SystemInt64Type, FieldAttributes.Public);
        sheet.InjectFieldContext("last", t.SystemInt64Type, FieldAttributes.Public);
        var sheetType = new GenericInstanceTypeAnalysisContext(sheet, []);
        Assert.That(TypeSizes.UnboxedSize(sheetType, 8), Is.EqualTo(48));
        var method = sheet.InjectMethodContext("ReadSpriteSize", t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static,
            new SzArrayTypeAnalysisContext(sheetType), new SzArrayTypeAnalysisContext(t.SystemInt32Type), t.SystemInt32Type);
        var p = method.Parameters.Select((parameter, index) => new LocalVariable(parameter.ParameterName,
            new Register(null, "P" + index), parameter.ParameterType) { ParameterIndex = index }).ToArray();
        var bytes = new LocalVariable("bytes", new Register(null, "X10"), t.SystemInt64Type);
        var address = new LocalVariable("address", new Register(null, "X8"));
        var x = new LocalVariable("x", new Register(null, "W9"), t.SystemInt32Type);
        var y = new LocalVariable("y", new Register(null, "W21"), t.SystemInt32Type);
        var scale = new Instruction(0, OpCode.Multiply, bytes, new ArrayAccess(p[1], p[2]), new Immediate(48)) { IntegerArithmeticWidth = 64 };
        var add = new Instruction(1, OpCode.Add, address, p[0], bytes) { IntegerArithmeticWidth = 64 };
        var readX = new Instruction(2, OpCode.Move, x, new MemoryOperand(address, addend: 48))
            { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) };
        var readY = new Instruction(3, OpCode.Move, y, new MemoryOperand(address, addend: 52))
            { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) };
        var condition = new LocalVariable("condition", new Register(null, "C"), t.SystemBooleanType);
        var compare = new Instruction(4, OpCode.CheckLessOrEqual, condition, new MemoryOperand(address, addend: 52), new Immediate(0));
        var other = new LocalVariable("other", new Register(null, "W22"), t.SystemInt32Type);
        var barrier = new Instruction(5, OpCode.Move, other, new Immediate(1));
        var laterCompare = new Instruction(6, OpCode.CheckLessOrEqual, condition, new MemoryOperand(address, addend: 52), new Immediate(0));
        method.ControlFlowGraph = new([scale, add, readX, readY, new(7, OpCode.Nop), compare, barrier, laterCompare, new(8, OpCode.Return, x)]);
        method.AnalysisWarnings = []; method.Locals = [..p, bytes, address, x, y]; method.ParameterLocals = [..p];

        ArrayRecovery.Run(method);

        Assert.That(scale.Operands[1], Is.TypeOf<LocalVariable>());
        Assert.That(readX.Operands[1], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)readX.Operands[1]).Field.Name, Is.EqualTo("x"));
        Assert.That(readY.Operands[1], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)readY.Operands[1]).Field.Name, Is.EqualTo("y"));
        Assert.That(compare.Operands[1], Is.SameAs(y));
        Assert.That(laterCompare.Operands[1], Is.TypeOf<MemoryOperand>());
        Assert.That(method.ControlFlowGraph.Instructions.Any(instruction => instruction.Operands.Any(operand =>
            operand is AddressOf { Target: FieldReference { Field.Name: "spriteSize" } })), Is.True);
    }
}
