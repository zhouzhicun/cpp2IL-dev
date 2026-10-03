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
public class NativeFieldBitTransferRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static bool Recover(MethodAnalysisContext m) => (bool?)(typeof(MetadataResolver).Assembly.GetType("Cpp2IL.Core.Analysis.NativeFieldBitTransferRecovery")?.GetMethod("Run",BindingFlags.Static|BindingFlags.NonPublic)?.Invoke(null,[m]))??false;
    private GenericInstanceTypeAnalysisContext Pair(TypeAnalysisContext scalar)
    {
        var type=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","Payload"+Guid.NewGuid().ToString("N"),_app.SystemTypes.SystemValueTypeType,TypeAttributes.Public|TypeAttributes.SequentialLayout);
        type.InjectFieldContext("First",scalar,FieldAttributes.Public);type.InjectFieldContext("Neighbor",scalar,FieldAttributes.Public);return new(type,[]);
    }
    private static object Floating(bool wide,ulong bits)=>wide?(object)BitConverter.Int64BitsToDouble((long)bits):BitConverter.Int32BitsToSingle((int)bits);
    private static ulong Bits(bool wide,object value)=>wide?(ulong)BitConverter.DoubleToInt64Bits((double)value):(uint)BitConverter.SingleToInt32Bits((float)value);
    private static object Value(Type type,bool nested,object first,object neighbor)
    {
        if(!nested)return first;var value=Activator.CreateInstance(type)!;type.GetField("First")!.SetValue(value,first);type.GetField("Neighbor")!.SetValue(value,neighbor);return value;
    }
    private static object First(object value,bool nested)=>nested?value.GetType().GetField("First")!.GetValue(value)!:value;
    [Test,Combinatorial]
    public void DecodedGpTransfersPreserveFloatingBitsAndWordZeroExtension([Values] bool wide,[Values] bool nested,[Values("instance","ref","static")] string storage,[Values("read","copy","xor")] string shape)
    {
        var t=_app.SystemTypes;var width=wide?8:4;var scalar=wide?t.SystemDoubleType:t.SystemSingleType;var unsigned=wide?t.SystemUInt64Type:t.SystemUInt32Type;
        TypeAnalysisContext payload=nested?Pair(scalar):scalar;
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","Owner"+Guid.NewGuid().ToString("N"),storage=="ref"?t.SystemValueTypeType:t.SystemObjectType,TypeAttributes.Public|TypeAttributes.SequentialLayout);
        var attrs=FieldAttributes.Public|(storage=="static"?FieldAttributes.Static:0);var offset=storage=="instance"?16:0;var payloadWidth=width*(nested?2:1);
        owner.Fields.Add(new MetadataLayoutTestField("Input",payload,attrs,owner,offset));owner.Fields.Add(new MetadataLayoutTestField("Output",payload,attrs,owner,offset+payloadWidth));owner.Fields.Add(new MetadataLayoutTestField("Tail",t.SystemInt64Type,attrs,owner,offset+2*payloadWidth));
        TypeAnalysisContext managedOwner=storage=="ref"?new GenericInstanceTypeAnalysisContext(owner,[]):owner;
        TypeAnalysisContext inputType=storage=="static"?new StaticFieldStorageTypeAnalysisContext(owner,owner.DeclaringAssembly):storage=="ref"?new ByRefTypeAnalysisContext(managedOwner):owner;
        var method=owner.InjectMethodContext("Run",t.SystemUInt64Type,MethodAttributes.Public|MethodAttributes.Static,inputType,unsigned);
        List<uint> words=[(wide?0xf9400008U:0xb9400008U)|((uint)(offset/width)<<10)];
        if(shape=="xor")words.Add(wide?0xca010108U:0x4a010108U);
        if(shape!="read")words.Add((wide?0xf9000008U:0xb9000008U)|((uint)((offset+payloadWidth)/width)<<10));
        words.Add(0xaa0803e0U); // MOV X0,X8 observes zero extension after W operations.
        var native=Disassembler.Disassemble(words.SelectMany(BitConverter.GetBytes).ToArray(),0xd000).ToList();Assert.That(native[0].Mnemonic,Is.EqualTo(Arm64Mnemonic.LDR));
        var body=new List<Instruction>();for(var i=0;i<native.Count;i++)new NewArmV8InstructionSet().ConvertInstructionStatement(native[i],native,i,body,[],method);
        body.Add(new(body.Count,OpCode.Return,new Register(null,"X0")));method.ParameterOperands=[new Register(null,"X0"),new Register(null,"X1")];method.AnalysisWarnings=[];
        method.ControlFlowGraph=new(body);method.DominatorInfo=new(method.ControlFlowGraph);SsaForm.Build(method);LocalVariables.CreateAll(method);LocalVariables.ResolveTypesAndFields(method);
        Assert.That(method.ControlFlowGraph.Instructions.Any(i=>i.OpCode==OpCode.BitCast),Is.True,"native GP transfer requires explicit bit semantics");Assert.That(Recover(method),Is.False);
        for(var i=0;i<3;i++){SsaSimplifier.Run(method);DeadCodeEliminator.Run(method);}SsaForm.Remove(method);CopyCoalescer.Run(method);LocalVariables.RemoveUnused(method);
        if(storage=="static")method.Parameters[0].ParameterType=owner;
        var run=new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;var record=run.GetParameters()[0].ParameterType;if(record.IsByRef)record=record.GetElementType()!;
        var input=record.GetField("Input")!;var output=record.GetField("Output")!;var tail=record.GetField("Tail")!;var random=new Random(392);var bytes=new byte[8];
        ulong[] edges=[0,ulong.MaxValue,0x8000000080000000,0x7ff000007f800000,0xfff00000ff800000,0x7ff0000000000001,0x7ff123457f800001,0xfff12345ff812345];
        for(var trial=0;trial<2000;trial++)
        {
            random.NextBytes(bytes);var bits=trial<edges.Length?edges[trial]:BitConverter.ToUInt64(bytes);random.NextBytes(bytes);var mask=BitConverter.ToUInt64(bytes);var expected=shape=="xor"?bits^mask:bits;if(!wide){bits=(uint)bits;expected=(uint)expected;}
            var instance=Activator.CreateInstance(record)!;var receiver=storage=="static"?null:instance;
            input.SetValue(receiver,Value(input.FieldType,nested,Floating(wide,bits),Floating(wide,~bits)));output.SetValue(receiver,Value(output.FieldType,nested,Floating(wide,19),Floating(wide,37)));tail.SetValue(receiver,937L);
            object?[] args=[storage=="static"&&trial%2==0?null:instance,wide?(object)mask:(uint)mask];Assert.That(run.Invoke(null,args),Is.EqualTo(expected),$"{wide}/{storage}/{shape}/{trial}");if(storage=="ref")receiver=args[0];
            var original=input.GetValue(receiver)!;var written=output.GetValue(receiver)!;Assert.That(Bits(wide,First(original,nested)),Is.EqualTo(bits));Assert.That(Bits(wide,First(written,nested)),Is.EqualTo(shape=="read"?19UL:expected));
            if(nested){Assert.That(Bits(wide,original.GetType().GetField("Neighbor")!.GetValue(original)!),Is.EqualTo(wide?~bits:(uint)~bits));Assert.That(Bits(wide,written.GetType().GetField("Neighbor")!.GetValue(written)!),Is.EqualTo(37UL));}
            Assert.That(tail.GetValue(receiver),Is.EqualTo(937L));
        }
    }
    [TestCase("unknown")] [TestCase("ordered")] [TestCase("signed")] [TestCase("narrow")] [TestCase("wide")]
    [TestCase("register-width")] [TestCase("fp-bank")] [TestCase("parameter-result")] [TestCase("frame-result")]
    [TestCase("redefined-result")] [TestCase("addressed-result")] [TestCase("pointer-owner")] [TestCase("reference-slot")]
    [TestCase("integer-leaf")] [TestCase("explicit-layout")] [TestCase("unknown-source")] [TestCase("pointer-source")]
    public void IncompleteNativeOrStorageEvidenceDoesNotRewrite(string kind)
    {
        var t=_app.SystemTypes;var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","Refusal",t.SystemObjectType,TypeAttributes.Public);var payload=Pair(kind=="integer-leaf"?t.SystemInt32Type:t.SystemSingleType);
        if(kind=="explicit-layout")payload.GenericType.OverrideAttributes=TypeAttributes.Public|TypeAttributes.ExplicitLayout;
        var field=owner.InjectFieldContext("Storage",payload,FieldAttributes.Public);var method=owner.InjectMethodContext("Run",t.SystemVoidType,MethodAttributes.Public|MethodAttributes.Static);
        var receiver=new LocalVariable("receiver",new Register(null,"OWNER"),kind=="pointer-owner"?new PointerTypeAnalysisContext(owner):kind=="reference-slot"?new ByRefTypeAnalysisContext(owner):owner);
        var value=new LocalVariable("bits",new Register(null,"BITS"));var reference=new FieldReference(field,receiver,16);var write=kind is "unknown-source" or "pointer-source";if(kind=="pointer-source")value.Type=new PointerTypeAnalysisContext(t.SystemInt32Type);
        var transfer=new Instruction(0,OpCode.Move,write?[reference,value]:[value,reference]){Address=0xd000,MemoryAccessSize=4,NativeMemoryAccess=new(4,32,false,false,false)};
        List<Instruction> body=[transfer,new(1,OpCode.Return)];method.ParameterLocals=[];method.Locals=[receiver,value];method.AnalysisWarnings=[];
        switch(kind)
        {
            case "unknown":transfer.NativeMemoryAccess=null;break;case "ordered":transfer.NativeMemoryAccess=new(4,32,false,false,true);break;case "signed":transfer.NativeMemoryAccess=new(4,32,true,false,false);break;
            case "narrow":transfer.MemoryAccessSize=2;transfer.NativeMemoryAccess=new(2,32,false,false,false);break;case "wide":transfer.MemoryAccessSize=8;transfer.NativeMemoryAccess=new(8,64,false,false,false);break;
            case "register-width":transfer.NativeMemoryAccess=new(4,64,false,false,false);break;case "fp-bank":transfer.NativeMemoryAccess=new(4,32,false,true,false);break;
            case "parameter-result":method.ParameterLocals.Add(value);break;case "frame-result":value.Register=new Register(null,"stack_-20");break;
            case "redefined-result":body.Insert(1,new(-1,OpCode.Move,value,new Immediate(0)));break;case "addressed-result":body.Insert(1,new(-1,OpCode.Move,new LocalVariable("address",new Register(null,"ADDRESS")),new AddressOf(value)));break;
        }
        for(var i=0;i<body.Count;i++)body[i].Index=i;method.ControlFlowGraph=new(body);var before=string.Join("\n",method.ControlFlowGraph.Instructions);Assert.That(Recover(method),Is.False);Assert.That(string.Join("\n",method.ControlFlowGraph.Instructions),Is.EqualTo(before));
    }
}
