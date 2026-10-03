using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public partial class ArrayScalarElementTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private sealed record Flow(MethodAnalysisContext Method, Instruction Read, Instruction Store, TypeAnalysisContext Element, TypeAnalysisContext Scalar);
    private TypeAnalysisContext Scalar(string kind) => kind switch
    {
        "float" => _app.SystemTypes.SystemSingleType, "double" => _app.SystemTypes.SystemDoubleType,
        "uint" => _app.SystemTypes.SystemUInt32Type, "long" => _app.SystemTypes.SystemInt64Type,
        "ulong" => _app.SystemTypes.SystemUInt64Type, "string" => _app.SystemTypes.SystemStringType,
        _ => _app.SystemTypes.SystemInt32Type
    };
    private GenericInstanceTypeAnalysisContext Shape(string name, params (string Name, TypeAnalysisContext Type)[] fields)
    {
        var type = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", name + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        foreach (var (field, kind) in fields) type.InjectFieldContext(field, kind, FieldAttributes.Public);
        return new(type, []);
    }
    private Flow Build(string kind, bool nested, bool constant)
    {
        var scalar = Scalar(kind); var pair = Shape("Pair", ("Head", scalar), ("Other", scalar));
        var element = nested ? Shape("Parent", ("First", pair), ("Tag", _app.SystemTypes.SystemStringType)) : Shape("Record", ("Head", scalar), ("Other", scalar), ("Tag", _app.SystemTypes.SystemStringType));
        var arrayType = new SzArrayTypeAnalysisContext(element);
        var method = ((InjectedTypeAnalysisContext)element.GenericType).InjectMethodContext("Run", scalar,
            MethodAttributes.Public | MethodAttributes.Static, arrayType, _app.SystemTypes.SystemInt32Type, scalar);
        var parameters = method.Parameters.Select((p,i) => new LocalVariable(p.ParameterName,new Register(null,"P"+i),p.ParameterType){ParameterIndex=i}).ToArray();
        var result = new LocalVariable("oldHead",new Register(null,"OLD"),scalar);
        var size = (int)TypeSizes.UnboxedSize(element,8); var width = (int)TypeSizes.SizeAndAlignment(scalar,8)!.Value.Size;
        MemoryOperand Memory() => constant ? new(parameters[0],addend:32+size) : new(parameters[0],parameters[1],32,size);
        var read = new Instruction(0,OpCode.Move,result,Memory()){MemoryAccessSize=width,NativeMemoryAccess=new(width,width*8,false,kind is "float" or "double",false)};
        var store = new Instruction(1,OpCode.Move,Memory(),parameters[2]){MemoryAccessSize=width,NativeMemoryAccess=read.NativeMemoryAccess};
        method.ControlFlowGraph=new([read,store,new(2,OpCode.Return,result)]);method.AnalysisWarnings=[];
        method.Locals=[..parameters,result];method.ParameterLocals=[..parameters];
        return new(method,read,store,element,scalar);
    }
    private static bool Leaf(Type type) => type.IsPrimitive || type == typeof(string);
    private static object? Make(Type type, object?[] values, ref int index)
    {
        if(Leaf(type))return values[index++];
        var value=Activator.CreateInstance(type)!;
        foreach(var field in type.GetFields())field.SetValue(value,Make(field.FieldType,values,ref index));
        return value;
    }
    private static IEnumerable<object?> Flatten(object? value) => value==null || Leaf(value.GetType()) ? [value] : value.GetType().GetFields().SelectMany(f=>Flatten(f.GetValue(value)));
    private static object? Bits(object? value) => value is float f ? BitConverter.SingleToInt32Bits(f) : value is double d ? BitConverter.DoubleToInt64Bits(d) : value;
    private static object? Value(string kind,int trial,Random random)
    {
        var bits=(trial%11) switch {0=>0UL,1=>0x8000000000000000UL,2=>ulong.MaxValue,3=>0x7FF0000000000000UL,4=>0x7FF8123456789ABCUL,_=>(ulong)random.NextInt64()};
        return kind switch {"float"=>BitConverter.Int32BitsToSingle((trial%7) switch {0=>int.MinValue,1=>0x7FC12345,2=>0x7F800000,_=>(int)bits}),"double"=>BitConverter.Int64BitsToDouble((long)bits),"uint"=>(uint)bits,"long"=>(long)bits,"ulong"=>bits,"string"=>trial%4==0?null:new string((char)('a'+trial%20),trial%13),_=>(int)bits};
    }

    [Test,Combinatorial]
    public void FirstLeafReadsAndWritesPreserveSnapshotsAndOtherStorage(
        [Values("float","double","int","uint","long","ulong","string")] string kind,
        [Values(false,true)] bool nested,[Values(false,true)] bool constant)
    {
        var f=Build(kind,nested,constant);ArrayRecovery.Run(f.Method);
        Assert.That(f.Read.Operands[1],Is.TypeOf<FieldReference>());Assert.That(f.Store.Operands[0],Is.TypeOf<FieldReference>());
        var before=f.Method.ControlFlowGraph!.Instructions.Select(i=>i.ToString()).ToArray();ArrayRecovery.Run(f.Method);
        Assert.That(f.Method.ControlFlowGraph.Instructions.Select(i=>i.ToString()),Is.EqualTo(before));
        DeadCodeEliminator.Run(f.Method);LocalVariables.RemoveUnused(f.Method);
        var run=new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        var element=run.GetParameters()[0].ParameterType.GetElementType()!;var random=new Random(402);
        for(var trial=0;trial<1000;trial++)
        {
            var array=Array.CreateInstance(element,3);var expected=new object?[3][];
            for(var i=0;i<3;i++){expected[i]=[Value(kind,trial+i,random),Value(kind,trial+i+3,random),new string('z',i+1)];var at=0;array.SetValue(Make(element,expected[i],ref at),i);}
            var index=constant?1:trial%3;var incoming=Value(kind,trial+5,random);var snapshot=expected[index][0];
            var returned=run.Invoke(null,[array,index,incoming]);Assert.That(Bits(returned),Is.EqualTo(Bits(snapshot)));
            if(kind=="string")Assert.That(returned,Is.SameAs(snapshot));
            expected[index][0]=incoming;
            for(var i=0;i<3;i++){var actual=Flatten(array.GetValue(i)).ToArray();Assert.That(actual.Select(Bits),Is.EqualTo(expected[i].Select(Bits)));Assert.That(actual[2],Is.SameAs(expected[i][2]));if(kind=="string")Assert.That(actual[0],Is.SameAs(expected[i][0]));}
        }
        var empty=Array.CreateInstance(element,0);
        Assert.That(()=>run.Invoke(null,[empty,0,Value(kind,0,random)]),Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<IndexOutOfRangeException>());
        Assert.That(()=>run.Invoke(null,[null,0,Value(kind,0,random)]),Throws.TypeOf<TargetInvocationException>().With.InnerException.TypeOf<NullReferenceException>());
    }

    [TestCase("unknown"),TestCase("size"),TestCase("descriptor"),TestCase("register"),TestCase("signed"),TestCase("ordered"),TestCase("domain"),TestCase("aggregate"),TestCase("type"),TestCase("deferred"),TestCase("layout")]
    public void UnprovedPartialTransfersAreNotReclassified(string boundary)
    {
        var f=Build("float",false,false);var store=f.Store;
        var access=(MemoryOperand)store.Operands[0];store.SetOperand(0,new ArrayAccess((LocalVariable)access.Base!,access.Index!));
        f.Method.ControlFlowGraph!.Blocks.Single(b=>b.Instructions.Contains(f.Read)).Instructions.Remove(f.Read);
        switch(boundary)
        {
            case "unknown":store.NativeMemoryAccess=null;break;
            case "size":store.MemoryAccessSize=8;break;
            case "descriptor":store.NativeMemoryAccess=new(8,64,false,true,false);break;
            case "register":store.NativeMemoryAccess=new(4,64,false,true,false);break;
            case "signed":store.NativeMemoryAccess=new(4,32,true,true,false);break;
            case "ordered":store.NativeMemoryAccess=new(4,32,false,true,true);break;
            case "domain":store.NativeMemoryAccess=new(4,32,false,false,false);break;
            case "aggregate":store.AggregateStoreSize=4;break;
            case "type":f.Method.ParameterLocals[2].Type=_app.SystemTypes.SystemInt32Type;break;
            case "deferred":store.SetOperand(1,new FieldReference(((GenericInstanceTypeAnalysisContext)f.Element).GenericType.Fields[0],f.Method.ParameterLocals[0],0));break;
            case "layout":((GenericInstanceTypeAnalysisContext)f.Element).GenericType.Attributes=TypeAttributes.Public|TypeAttributes.ExplicitLayout;break;
        }
        // Use the existing public entry point so the same fixture runs against the frozen old Core.
        ArrayRecovery.Run(f.Method);Assert.That(store.Operands[0],Is.TypeOf<ArrayAccess>());
    }

    [TestCase("string", true)] [TestCase("float", true)]
    [TestCase("string", false)] [TestCase("float", false)]
    public void CheckedBiasedIndexKeepsItsFieldRegion(string kind, bool unsignedGuard)
    {
        var f = Build(kind, false, false); var t = _app.SystemTypes;
        var counter = new LocalVariable("counter", new Register(null, "COUNTER"), t.SystemInt64Type);
        var index = new LocalVariable("index", new Register(null, "INDEX"), t.SystemInt64Type);
        var length = new LocalVariable("length", new Register(null, "LENGTH"), t.SystemInt32Type);
        var condition = new LocalVariable("outside", new Register(null, "OUTSIDE"), t.SystemBooleanType);
        var p = f.Method.ParameterLocals;
        var old = (MemoryOperand)f.Read.Operands[1];
        f.Read.SetOperand(1, new MemoryOperand(p[0], index, old.Addend, old.Scale));
        f.Store.SetOperand(0, new MemoryOperand(p[0], index, old.Addend, old.Scale));
        var invalid = new Instruction(8, OpCode.Return, p[2]);
        f.Read.Index = 5; f.Store.Index = 6;
        f.Method.ControlFlowGraph = new([
            new(0, OpCode.Convert, counter, t.SystemInt64Type, p[1]),
            new(1, OpCode.Subtract, index, counter, new Immediate(4)) { IntegerArithmeticWidth = 64 },
            new(2, OpCode.Move, length, new ArrayLength(p[0])),
            new(3, unsignedGuard ? OpCode.CheckGreaterOrEqualUnsigned : OpCode.CheckGreaterOrEqual, condition, index, length) { IntegerComparisonWidth = 64 },
            new(4, OpCode.ConditionalJump, invalid, condition), f.Read, f.Store,
            new(7, OpCode.Return, f.Read.Destination!), invalid]);
        f.Method.Locals.AddRange([counter, index, length, condition]);
        Assert.That(ArrayFieldStoreRecovery.RecoverScalarElements(f.Method), Is.EqualTo(unsignedGuard));
        if (!unsignedGuard) { Assert.That(f.Read.Operands[1], Is.TypeOf<MemoryOperand>()); return; }
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Run")!;
        var element = run.GetParameters()[0].ParameterType.GetElementType()!;
        var random = new Random(17);
        for (var i = 0; i < 3; i++)
        {
            var array = Array.CreateInstance(element, 3);
            var oldValue = Value(kind, i + 1, random); var newValue = Value(kind, i + 5, random);
            var at = 0; array.SetValue(Make(element, [oldValue, Value(kind, 2, random), "tag"], ref at), i);
            Assert.That(Bits(run.Invoke(null, [array, i + 4, newValue])), Is.EqualTo(Bits(oldValue)));
            Assert.That(Bits(Flatten(array.GetValue(i)).First()), Is.EqualTo(Bits(newValue)));
        }
    }

    [TestCase(false,false),TestCase(false,true),TestCase(true,false),TestCase(true,true)]
    public void DecodedFpPairsAddressBothScalarFields(bool wide,bool read)
    {
        var scalar=Scalar(wide?"double":"float");var element=Shape("NativePair",("Head",scalar),("Other",scalar));var arrayType=new SzArrayTypeAnalysisContext(element);
        var method=((InjectedTypeAnalysisContext)element.GenericType).InjectMethodContext("Run",scalar,MethodAttributes.Public|MethodAttributes.Static,arrayType,scalar,scalar);
        var p=method.Parameters.Select((a,i)=>new LocalVariable(a.ParameterName,new Register(null,"P"+i),a.ParameterType){ParameterIndex=i}).ToArray();
        var a=new LocalVariable("a",new Register(null,"V0"),scalar);var b=new LocalVariable("b",new Register(null,"V1"),scalar);
        var opcode=(wide?0x6D020400U:0x2D040400U)|(read?0x00400000U:0);
        var native=Disassembler.Disassemble(BitConverter.GetBytes(opcode),0).ToList();Assert.That(native[0].Mnemonic,Is.EqualTo(read?Arm64Mnemonic.LDP:Arm64Mnemonic.STP));
        List<Instruction> body=[];new NewArmV8InstructionSet().ConvertInstructionStatement(native[0],native,0,body,[],method);
        var aliases=new Dictionary<string,LocalVariable>();
        foreach(var instruction in body)
        for(var i=0;i<instruction.Operands.Count;i++)
        {
            if(instruction.Operands[i] is MemoryOperand memory) { memory.Base=p[0]; instruction.SetOperand(i,memory); }
            else if(instruction.Operands[i] is Register register)
            {
                if(register.Name=="V0")instruction.SetOperand(i,read?a:p[1]);
                else if(register.Name=="V1")instruction.SetOperand(i,read?b:p[2]);
                else
                {
                    if(!aliases.TryGetValue(register.Name,out var alias))aliases[register.Name]=alias=new(register.Name,register,scalar);
                    instruction.SetOperand(i,alias);
                }
            }
        }
        var transfers=body.Where(i=>i.MemoryAccessSize!=0).ToArray();Assert.That(transfers,Has.Length.EqualTo(2));
        body.Add(new(2,OpCode.Return,read?a:p[1]));method.ControlFlowGraph=new(body);method.Locals=[..p,a,b,..aliases.Values];method.ParameterLocals=[..p];method.AnalysisWarnings=[];
        ArrayRecovery.Run(method);Assert.That(transfers.All(i=>i.Operands[read?1:0] is FieldReference),Is.True);
        DeadCodeEliminator.Run(method);LocalVariables.RemoveUnused(method);var run=new AggregateExecutionHarness(_app).Emit(method).GetMethod("Run")!;var type=run.GetParameters()[0].ParameterType.GetElementType()!;var random=new Random(403);
        for(var trial=0;trial<1000;trial++)
        {
            var array=Array.CreateInstance(type,1);var values=new[]{Value(wide?"double":"float",trial,random),Value(wide?"double":"float",trial+1,random)};var at=0;array.SetValue(Make(type,values,ref at),0);
            var first=Value(wide?"double":"float",trial+2,random);var second=Value(wide?"double":"float",trial+3,random);
            Assert.That(Bits(run.Invoke(null,[array,first,second])),Is.EqualTo(Bits(read?values[0]:first)));
            Assert.That(Flatten(array.GetValue(0)).Select(Bits),Is.EqualTo((read?values:new[]{first,second}).Select(Bits)));
        }
    }
}
