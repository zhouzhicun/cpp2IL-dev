using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class KeyValuePairSemanticRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static bool Run(MethodAnalysisContext method) => (bool?)typeof(IntegerAggregateParameterRecovery).Assembly
        .GetType("Cpp2IL.Core.Analysis.NullableSemanticRecovery")?.GetMethod("RunKeyValuePairs", BindingFlags.NonPublic | BindingFlags.Static)?.Invoke(null,[method]) ?? false;
    private GenericInstanceTypeAnalysisContext Pair(string key, string value) => new(
        _app.AllTypes.Single(t => t.FullName == "System.Collections.Generic.KeyValuePair`2"),
        [_app.AllTypes.Single(t => t.FullName == "System."+key),_app.AllTypes.Single(t => t.FullName == "System."+value)]);
    private static object? Value(string type, ulong bits, int trial) => type switch
    {
        "System.Int32" => (object)(int)bits, "System.UInt64" => bits,
        "System.Single" => (object)BitConverter.Int32BitsToSingle((int)bits),
        "System.Double" => (object)BitConverter.Int64BitsToDouble((long)bits),
        _ => trial % 5 == 0 ? null : new string((char)(trial+1),trial%15+1)
    };
    private static void Same(object? actual, object? expected)
    {
        if (expected is float single) Assert.That(BitConverter.SingleToInt32Bits((float)actual!),Is.EqualTo(BitConverter.SingleToInt32Bits(single)));
        else if (expected is double wide) Assert.That(BitConverter.DoubleToInt64Bits((double)actual!),Is.EqualTo(BitConverter.DoubleToInt64Bits(wide)));
        else if (expected is string || expected == null) Assert.That(actual,Is.SameAs(expected));
        else Assert.That(actual,Is.EqualTo(expected));
    }

    [Test, Combinatorial]
    public void PublicPairReadersPreserveAllValuesAndReferenceIdentity([Values(0,1,2,3)] int shape,[Values] bool key,[Values] bool byref)
    {
        var type = shape switch { 0=>Pair("Int32","String"),1=>Pair("UInt64","Object"),2=>Pair("Double","Int32"),_=>Pair("String","Single") };
        var part = GenericInstanceFieldLayout.Layout(type,8).Single(f=>f.Field.Name==(key?"key":"value"));
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","PairReader",_app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var method = owner.InjectMethodContext("Read",part.Type,MethodAttributes.Public|MethodAttributes.Static,byref?new ByRefTypeAnalysisContext(type):type);
        var input = new LocalVariable(method.Parameters[0].ParameterName,new Register(null,"ARG"),method.Parameters[0].ParameterType);
        var output = new LocalVariable("result",new Register(null,"RESULT"),part.Type);
        method.ParameterLocals=[input];method.Locals=[input,output];method.AnalysisWarnings=[];
        method.ControlFlowGraph=new ISILControlFlowGraph([new(0,OpCode.Move,output,new FieldReference(part.Field,input,(int)part.Offset)),new(1,OpCode.Return,output)]);
        Assert.That(Run(method),Is.True);Assert.That(Run(method),Is.False);
        var call=method.ControlFlowGraph.Instructions.Single(i=>i.OpCode==OpCode.Call);
        Assert.That(((MethodAnalysisContext)call.Operands[0]).Name,Is.EqualTo(key?"get_Key":"get_Value"));
        Assert.That(call.CallArgumentLayout,Is.EqualTo(CallArgumentLayout.Signature));
        var run=new AggregateExecutionHarness(_app).Emit(method).GetMethod("Read")!;
        var clrType=run.GetParameters()[0].ParameterType;if(clrType.IsByRef)clrType=clrType.GetElementType()!;
        var random=new Random(3901);var bytes=new byte[8];
        for(var i=0;i<1000;i++)
        {
            random.NextBytes(bytes);var bits=i<7?new ulong[]{0,ulong.MaxValue,0x8000000000000000,0x7ff0000000000001,0x80000000,0x7f800001,0x7fc12345}[i]:BitConverter.ToUInt64(bytes);
            var first=Value(type.GenericArguments[0].FullName,bits,i);var second=Value(type.GenericArguments[1].FullName,bits,i);
            object?[] args=[Activator.CreateInstance(clrType,first,second)];
            Same(run.Invoke(null,args),key?first:second);
            Same(clrType.GetProperty("Key")!.GetValue(args[0]),first);
            Same(clrType.GetProperty("Value")!.GetValue(args[0]),second);
        }
    }

    [TestCase("pointer")] [TestCase("wrong-owner")] [TestCase("offset")] [TestCase("wide")]
    [TestCase("ordered")] [TestCase("store")] [TestCase("address")] [TestCase("unrelated-field")]
    public void PairReadersRequireTheExactCoreLibraryField(string kind)
    {
        var type=Pair("Int32","String");var part=GenericInstanceFieldLayout.Layout(type,8).First();
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","Reader",_app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Read",part.Type,MethodAttributes.Public|MethodAttributes.Static,type);
        var input=new LocalVariable(method.Parameters[0].ParameterName,new Register(null,"ARG"),kind=="pointer"?new PointerTypeAnalysisContext(type):kind=="wrong-owner"?_app.SystemTypes.SystemObjectType:type);
        var output=new LocalVariable("result",new Register(null,"RESULT"),part.Type);
        var field=kind=="unrelated-field"?new ConcreteGenericFieldAnalysisContext(owner.InjectFieldContext("key",part.Type,FieldAttributes.Private),type):part.Field;
        var reference=new FieldReference(field,input,kind=="offset"?1:0);
        var read=kind=="store"?new Instruction(0,OpCode.Move,reference,new Immediate(0))
            :new Instruction(0,OpCode.Move,output,kind=="address"?new AddressOf(reference):reference);
        if(kind=="wide"){read.MemoryAccessSize=8;read.NativeMemoryAccess=new(8,64,false,false,false);}
        if(kind=="ordered"){read.MemoryAccessSize=4;read.NativeMemoryAccess=new(4,32,false,false,true);}
        method.ParameterLocals=[input];method.Locals=[input,output];method.ControlFlowGraph=new ISILControlFlowGraph([read,new(1,OpCode.Return,output)]);
        var before=string.Join("\n",method.ControlFlowGraph.Instructions);
        Assert.That(Run(method),Is.False);Assert.That(string.Join("\n",method.ControlFlowGraph.Instructions),Is.EqualTo(before));
    }
}

