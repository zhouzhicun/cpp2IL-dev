using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.InstructionSets;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Tests.Analysis;

public class IntegerAggregateParameterRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private GenericInstanceTypeAnalysisContext Record(params TypeAnalysisContext[] fields)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Value"+Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public|TypeAttributes.SequentialLayout);
        for (var i=0;i<fields.Length;i++) owner.InjectFieldContext("Field"+i,fields[i],FieldAttributes.Public);
        return new(owner,[]);
    }
    private static LocalVariable Local(string name, TypeAnalysisContext? type=null) => new(name,new Register(null,name),type);
    private static Instruction Copy(LocalVariable target, IOperand value, int width=0) => new(-1,OpCode.Move,target,value)
        {MemoryAccessSize=width,NativeMemoryAccess=width==0?null:new(width,width*8,false,false,false),IntegerMoveWidth=width==0?64:0};
    private sealed record Fixture(MethodAnalysisContext Method,LocalVariable Input,LocalVariable High,LocalVariable Frame,
        Instruction LowAlias,Instruction HighAlias,Instruction First,Instruction Second,List<Instruction> Body);
    private Fixture Build(GenericInstanceTypeAnalysisContext type)
    {
        var owner=(InjectedTypeAnalysisContext)type.GenericType;
        // An unused earlier parameter must not shift the signature's ABI association.
        var method=owner.InjectMethodContext("Flow",type,MethodAttributes.Public|MethodAttributes.Static,_app.SystemTypes.SystemInt32Type,type);
        var input=new LocalVariable(method.Parameters[1].ParameterName,new Register(null,"X1"),type);
        var high=Local("X2");var lowAlias=Local("LOW");var highAlias=Local("HIGH");var frame=Local("stack_-40",type);
        var first=Copy(frame,lowAlias,8);var second=Copy(Local("stack_-38"),highAlias,(int)TypeSizes.UnboxedSize(type,8)-8);
        var a=Copy(lowAlias,input);var b=Copy(highAlias,high);
        List<Instruction> body=[a,b,first,second,new(-1,OpCode.Return,frame)];
        method.ParameterOperands=[new Register(null,"X0"),input.Register,new Register(null,"X3")];method.ParameterLocals=[input];method.AnalysisWarnings=[];
        var f=new Fixture(method,input,high,frame,a,b,first,second,body);Refresh(f);return f;
    }
    private static void Refresh(Fixture f)
    {
        for(var i=0;i<f.Body.Count;i++)f.Body[i].Index=i;
        f.Method.ControlFlowGraph=new ISILControlFlowGraph(f.Body);
        f.Method.Locals=f.Body.SelectMany(Cpp2IL.Core.Analysis.Patterns.MatchContext.ReadLocals)
            .Concat(f.Body.Select(i=>i.Destination).OfType<LocalVariable>()).Concat(f.Method.ParameterLocals).Distinct().ToList();
    }
    private static void Cleanup(MethodAnalysisContext method)
    {
        for(var i=0;i<3;i++)DeadCodeEliminator.Run(method);
        SsaSimplifier.Run(method);SsaForm.Remove(method);CopyCoalescer.Run(method);Simplifier.Simplify(method);
        DeadCodeEliminator.Run(method);LocalVariables.RemoveUnused(method);
    }
    private static object Make(Type type,Queue<object> values)
    {
        if(type.IsPrimitive||type==typeof(string))return values.Dequeue();
        var value=Activator.CreateInstance(type)!;
        foreach(var field in type.GetFields())field.SetValue(value,Make(field.FieldType,values));return value;
    }
    private static IEnumerable<object> Flatten(object value) => value.GetType().IsPrimitive||value is string ? [value]
        :value.GetType().GetFields().SelectMany(f=>Flatten(f.GetValue(value)!));
    private static object Bits(object value) => value is float f?BitConverter.SingleToInt32Bits(f):value is double d?BitConverter.DoubleToInt64Bits(d):value;

    [TestCase(false, false)] [TestCase(true, false)]
    [TestCase(false, true)] [TestCase(true, true)]
    [TestCase(false, false, true)] [TestCase(true, false, true)]
    public void ReferenceLanesReadTheirOwnCapturedManagedFields(bool upper, bool nested, bool mutate = false)
    {
        var t = _app.SystemTypes;
        var member = nested ? (TypeAnalysisContext)Record(t.SystemStringType) : t.SystemStringType;
        var f = Build(Record(member, member));
        f.Method.ReturnType = t.SystemStringType;
        f.Body.Clear();
        f.Body.Add(f.LowAlias); f.Body.Add(f.HighAlias);
        if (mutate)
        {
            var type = (GenericInstanceTypeAnalysisContext)f.Input.Type!;
            var field = new ConcreteGenericFieldAnalysisContext(type.GenericType.Fields[upper ? 1 : 0], type);
            f.Body.Add(new(-1, OpCode.Move, new FieldReference(field, f.Input, upper ? 8 : 0), new StringLiteral("changed")));
        }
        f.Body.Add(new(-1, OpCode.Return, upper ? f.HighAlias.Destination! : f.LowAlias.Destination!));
        Refresh(f);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method, new Arm64CallingConventionResolver()), Is.True);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method, new Arm64CallingConventionResolver()), Is.False);
        Assert.That(f.Input.Type, Is.SameAs(f.Method.Parameters[1].ParameterType));
        Cleanup(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Flow")!;
        foreach (var low in new string?[] { "low", null })
        foreach (var high in new string?[] { "high", null })
        {
            var value = Make(run.GetParameters()[1].ParameterType, new Queue<object>(new object[] { low!, high! }));
            Assert.That(run.Invoke(null, [123, value]), Is.SameAs(upper ? high : low));
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void ArrayReferenceLanesPreserveExactElementTypeAndObjectIdentity(bool upper)
    {
        var arrayType = new SzArrayTypeAnalysisContext(_app.SystemTypes.SystemInt32Type);
        var f = Build(Record(arrayType, arrayType)); f.Method.ReturnType = arrayType;
        f.Body.Clear(); f.Body.Add(f.LowAlias); f.Body.Add(f.HighAlias);
        f.Body.Add(new(-1, OpCode.Return, upper ? f.HighAlias.Destination! : f.LowAlias.Destination!)); Refresh(f);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method, new Arm64CallingConventionResolver()), Is.True);
        Cleanup(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Flow")!;
        var value = Activator.CreateInstance(run.GetParameters()[1].ParameterType)!;
        int[] low = [1, 2]; int[] high = [3, 4];
        value.GetType().GetField("Field0")!.SetValue(value, low);
        value.GetType().GetField("Field1")!.SetValue(value, high);
        Assert.That(run.Invoke(null, [123, value]), Is.SameAs(upper ? high : low));
    }

    [Test]
    public void WordCopyCannotCarryACompleteManagedReference()
    {
        var f = Build(Record(_app.SystemTypes.SystemStringType, _app.SystemTypes.SystemStringType));
        f.Body.Clear(); f.LowAlias.IntegerMoveWidth = 32; f.Body.Add(f.LowAlias);
        f.Body.Add(new(-1, OpCode.Return, f.LowAlias.Destination!)); Refresh(f);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method, new Arm64CallingConventionResolver()), Is.False);
        Assert.That(f.LowAlias.Operands[1], Is.SameAs(f.Input));
    }

    [Test]
    public void DirectUpperReferenceUseDoesNotBecomeAnUninitializedLocal()
    {
        var f = Build(Record(_app.SystemTypes.SystemStringType, _app.SystemTypes.SystemStringType));
        f.Method.ReturnType = _app.SystemTypes.SystemStringType;
        f.Body.Clear(); f.Body.Add(new(-1, OpCode.Return, f.High)); Refresh(f);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method, new Arm64CallingConventionResolver()), Is.True);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method, new Arm64CallingConventionResolver()), Is.False);
        Cleanup(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Flow")!;
        var value = Make(run.GetParameters()[1].ParameterType, new Queue<object>(new object[] { "low", "high" }));
        Assert.That(run.Invoke(null, [123, value]), Is.EqualTo("high"));
    }

    [Test]
    public void WholeUpperRegisterCapturesBothWordsOfTheIncomingManagedParameter()
    {
        var t = _app.SystemTypes;
        var f = Build(Record(t.SystemInt32Type, t.SystemInt32Type, t.SystemInt32Type, t.SystemInt32Type));
        f.Method.ReturnType = t.SystemUInt64Type;
        f.Body.Clear(); f.Body.Add(new(0, OpCode.Return, f.High)); Refresh(f);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method, new Arm64CallingConventionResolver()), Is.True);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method, new Arm64CallingConventionResolver()), Is.False);
        Cleanup(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Flow")!;
        var value = Make(run.GetParameters()[1].ParameterType, new Queue<object>(new object[] { 2, 3, int.MinValue, -1 }));
        Assert.That(run.Invoke(null, [123, value]), Is.EqualTo(0xFFFFFFFF80000000UL));
    }

    [Test]
    public void ArithmeticAcrossTwoIncomingRegistersUsesTheirDistinctFields()
    {
        var t = _app.SystemTypes;
        var f = Build(Record(t.SystemInt32Type, t.SystemInt32Type, t.SystemInt32Type, t.SystemInt32Type));
        f.Method.ReturnType = t.SystemUInt32Type;
        var result = Local("RESULT", t.SystemUInt32Type);
        var add = new Instruction(0, OpCode.Add, result, f.High, f.Input)
            { Address = 0x9F99F4, IntegerArithmeticWidth = 32 };
        f.Body.Clear(); f.Body.Add(add); f.Body.Add(new(1, OpCode.Return, result)); Refresh(f);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method, new Arm64CallingConventionResolver()), Is.True);
        Assert.That(add.Operands[1], Is.TypeOf<FieldReference>());
        Assert.That(add.Operands[2], Is.TypeOf<FieldReference>());
        Assert.That(((FieldReference)add.Operands[1]).Field.Name, Is.EqualTo("Field2"));
        Assert.That(((FieldReference)add.Operands[2]).Field.Name, Is.EqualTo("Field0"));
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Flow")!;
        var value = Make(run.GetParameters()[1].ParameterType, new Queue<object>(new object[] { 2, 3, 5, 7 }));
        Assert.That(run.Invoke(null, [123, value]), Is.EqualTo((uint)7));
    }

    [TestCase(false, false)] [TestCase(false, true)] [TestCase(true, false)] [TestCase(true, true)]
    public void ExactUpperIntegerLanePreservesAllBitsIncludingAfterParameterMutation(bool padding, bool nested)
    {
        var t = _app.SystemTypes;
        var upper = nested ? (TypeAnalysisContext)Record(t.SystemInt64Type) : t.SystemInt64Type;
        var type = Record(padding ? t.SystemInt32Type : t.SystemInt64Type, upper);
        var f = Build(type); f.Method.ReturnType = t.SystemInt64Type;
        var field = new ConcreteGenericFieldAnalysisContext(type.GenericType.Fields[1], type);
        f.Body.Clear();
        if (nested)
        {
            var address = Local("MEMBER_ADDRESS", new ByRefTypeAnalysisContext(upper));
            f.Body.Add(new(-1, OpCode.Move, address, new AddressOf(new FieldReference(field, f.Input, 8))));
            var member = (GenericInstanceTypeAnalysisContext)upper;
            f.Body.Add(new(-1, OpCode.Move, new FieldReference(new ConcreteGenericFieldAnalysisContext(member.GenericType.Fields[0], member), address, 0), new Immediate(1)));
        }
        else f.Body.Add(new(-1, OpCode.Move, new FieldReference(field, f.Input, 8), new Immediate(1)));
        f.Body.Add(new(-1, OpCode.Return, f.High)); Refresh(f);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method, new Arm64CallingConventionResolver()), Is.True);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method, new Arm64CallingConventionResolver()), Is.False);
        Cleanup(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Flow")!;
        foreach (var high in new long[] { 0, 1, -1, long.MinValue, long.MaxValue, 0x123456789ABCDEF })
        {
            object low = padding ? (object)int.MinValue : long.MinValue;
            var value = Make(run.GetParameters()[1].ParameterType, new Queue<object>(new[] { low, (object)high }));
            Assert.That(run.Invoke(null, [123, value]), Is.EqualTo(high));
        }
    }

    [TestCase(32, false)] [TestCase(33, false)] [TestCase(63, false)]
    [TestCase(32, true)] [TestCase(33, true)] [TestCase(63, true)]
    public void LeftShiftDiscardingUpperWordUsesOnlyTheLowMetadataWord(int shift, bool padding)
    {
        var t = _app.SystemTypes;
        var f = Build(padding ? Record(t.SystemInt32Type, t.SystemInt64Type)
            : Record(t.SystemInt32Type, t.SystemInt32Type, t.SystemInt64Type));
        var result = Local("RESULT", t.SystemUInt64Type); f.Method.ReturnType = t.SystemUInt64Type;
        f.Body.Clear();
        f.Body.Add(new(-1, OpCode.ShiftLeft, result, f.Input, new Immediate(shift)) { Address = 0x1000, IntegerShiftWidth = 64 });
        f.Body.Add(new(-1, OpCode.Return, result)); Refresh(f);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method, new Arm64CallingConventionResolver()), Is.True);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method, new Arm64CallingConventionResolver()), Is.False);
        Cleanup(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Flow")!;
        var random = new Random(526);
        for (var trial = 0; trial < 1000; trial++)
        {
            var low = unchecked((int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1));
            var value = Make(run.GetParameters()[1].ParameterType, new Queue<object>(padding
                ? new object[] { low, long.MinValue } : new object[] { low, -1, long.MinValue }));
            Assert.That(run.Invoke(null, [123, value]), Is.EqualTo((ulong)(uint)low << shift));
        }
    }

    [TestCase(0)] [TestCase(31)] [TestCase(64)]
    public void LeftShiftObservingUnprovedBytesDoesNotSelectOnlyTheLowWord(int shift)
    {
        var t = _app.SystemTypes; var f = Build(Record(t.SystemInt32Type, t.SystemInt64Type));
        var result = Local("RESULT", t.SystemUInt64Type);
        var instruction = new Instruction(-1, OpCode.ShiftLeft, result, f.Input, new Immediate(shift)) { IntegerShiftWidth = 64 };
        f.Body.Clear(); f.Body.Add(instruction); f.Body.Add(new(-1, OpCode.Return, result)); Refresh(f);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method, new Arm64CallingConventionResolver()), Is.False);
        Assert.That(instruction.Operands[1], Is.SameAs(f.Input));
    }

    [TestCase("nested")] [TestCase("longs")] [TestCase("reference")] [TestCase("tail")]
    public void ExecutedWholeCopyPreservesBothOriginalRegisterLanesAfterSourceMutation(string shape)
    {
        var t=_app.SystemTypes;
        var type=shape switch {
            "nested"=>Record(t.SystemBooleanType,Record(t.SystemSingleType,t.SystemSingleType,t.SystemSingleType)),
            "reference"=>Record(t.SystemInt64Type,t.SystemStringType),
            "tail"=>Record(t.SystemInt32Type,t.SystemInt32Type,t.SystemInt32Type),
            _=>Record(t.SystemInt64Type,t.SystemInt64Type)};
        var f=Build(type);
        var field=new ConcreteGenericFieldAnalysisContext(type.GenericType.Fields[0],type);
        f.Body.Insert(2,new(-1,OpCode.Move,new FieldReference(field,f.Input,0),new Immediate(1)));Refresh(f);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method,new Arm64CallingConventionResolver()),Is.True);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method,new Arm64CallingConventionResolver()),Is.False);
        Assert.That(f.First.AggregateStoreSize,Is.EqualTo(TypeSizes.UnboxedSize(type,8)));
        Assert.That(f.Second.OpCode,Is.EqualTo(OpCode.Nop));
        Cleanup(f.Method);
        var run=new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Flow")!;var random=new Random(326);
        for(var trial=0;trial<3000;trial++)
        {
            long Word()=>random.NextInt64(long.MinValue,long.MaxValue);
            float Float()=>BitConverter.Int32BitsToSingle(trial%7==0?unchecked((int)0x80000000):trial%7==1?0x7fc00001:(int)Word());
            var text=new string((char)(trial+1),1);
            object[] values=shape switch {"nested"=>[trial%2==0,Float(),Float(),Float()],"reference"=>[Word(),text],
                "tail"=>[(int)Word(),(int)Word(),(int)Word()],_=>[Word(),Word()]};
            var input=Make(run.GetParameters()[1].ParameterType,new(values));var result=run.Invoke(null,[123,input])!;
            Assert.That(Flatten(result).Select(Bits),Is.EqualTo(values.Select(Bits)));
            if(shape=="reference")Assert.That(Flatten(result).Last(),Is.SameAs(text));
        }
    }

    [TestCase(false, false)] [TestCase(false, true)] [TestCase(true, false)] [TestCase(true, true)]
    public void ForwardingBothUnchangedLanesKeepsACompleteParameterSnapshot(bool padding, bool alias)
    {
        var t = _app.SystemTypes;
        var type = Record(padding ? t.SystemInt32Type : t.SystemInt64Type, t.SystemInt64Type);
        var f = Build(type); var result = Local("PACKED", type);
        f.Body.Clear();
        if (alias) { f.Body.Add(f.LowAlias); f.Body.Add(f.HighAlias); }
        var field = new ConcreteGenericFieldAnalysisContext(type.GenericType.Fields[0], type);
        f.Body.Add(new(-1, OpCode.Move, new FieldReference(field, f.Input, 0), new Immediate(1)));
        var pack = new Instruction(-1, OpCode.PackIntegerPair, result, type,
            alias ? f.LowAlias.Destination! : f.Input, alias ? f.HighAlias.Destination! : f.High) { Address = 0x1000 };
        f.Body.Add(pack); f.Body.Add(new(-1, OpCode.Return, result)); Refresh(f);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method, new Arm64CallingConventionResolver()), Is.True);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method, new Arm64CallingConventionResolver()), Is.False);
        Assert.That(pack.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(pack.AggregateStoreSize, Is.EqualTo(16));
        Assert.That(pack.Address, Is.EqualTo(0x1000));
        Cleanup(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Flow")!;
        foreach (var high in new long[] { 0, -1, long.MinValue, long.MaxValue, 0x123456789ABCDEF })
        {
            object low = padding ? (object)int.MinValue : long.MinValue;
            var values = new[] { low, (object)high };
            var value = Make(run.GetParameters()[1].ParameterType, new Queue<object>(values));
            Assert.That(Flatten(run.Invoke(null, [123, value])!), Is.EqualTo(values));
        }
    }

    [TestCase("narrow-low")] [TestCase("narrow-high")] [TestCase("changed-high")]
    [TestCase("different-register")] [TestCase("different-type")]
    public void APartialOrChangedLaneCannotBecomeACompleteParameterCopy(string kind)
    {
        var t = _app.SystemTypes; var type = Record(t.SystemInt64Type, t.SystemInt64Type);
        var f = Build(type); var result = Local("PACKED", type);
        f.Body.Clear(); f.Body.Add(f.LowAlias); f.Body.Add(f.HighAlias);
        var pack = new Instruction(-1, OpCode.PackIntegerPair, result, type, f.LowAlias.Destination!, f.HighAlias.Destination!);
        switch (kind)
        {
            case "narrow-low": f.LowAlias.IntegerMoveWidth = 32; break;
            case "narrow-high": f.HighAlias.IntegerMoveWidth = 32; break;
            case "changed-high": f.Body.Add(new(-1, OpCode.Move, f.HighAlias.Destination!, new Immediate(5))); break;
            case "different-register": pack.SetOperand(3, Local("X7", t.SystemInt64Type)); break;
            case "different-type": pack.SetOperand(1, Record(t.SystemInt64Type, t.SystemInt64Type)); break;
        }
        f.Body.Add(pack); f.Body.Add(new(-1, OpCode.Return, result)); Refresh(f);
        IntegerAggregateParameterRecovery.Run(f.Method, new Arm64CallingConventionResolver());
        Assert.That(pack.OpCode, Is.EqualTo(OpCode.PackIntegerPair));
    }

    [TestCase(0,0,1,32)] [TestCase(0,8,1,64)] [TestCase(0,16,2,32)]
    [TestCase(0,32,4,64)] [TestCase(1,0,4,64)] [TestCase(1,32,4,32)]
    public void ExecutedMasksSelectMetadataLeafWithUnsignedBits(int lane,int shift,int width,int operationWidth)
    {
        var t=_app.SystemTypes;
        var type=Record(t.SystemByteType,t.SystemSByteType,t.SystemInt16Type,t.SystemInt32Type,t.SystemInt32Type,t.SystemInt32Type);
        var f=Build(type);var ret=operationWidth==64?t.SystemUInt64Type:t.SystemUInt32Type;f.Method.ReturnType=ret;
        var source=lane==0?f.LowAlias.Destination!:f.HighAlias.Destination!;var shifted=Local("SHIFTED");var result=Local("RESULT",ret);
        f.Body.RemoveRange(2,f.Body.Count-2);
        if(shift!=0){f.Body.Add(new(-1,OpCode.ShiftRightUnsigned,shifted,source,new Immediate(shift)){IntegerShiftWidth=64});source=shifted;}
        f.Body.Add(new(-1,OpCode.And,result,source,new Immediate(width==4?uint.MaxValue:(1L<<(width*8))-1)){IntegerArithmeticWidth=operationWidth});
        f.Body.Add(new(-1,OpCode.Return,result));Refresh(f);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method,new Arm64CallingConventionResolver()),Is.True);Cleanup(f.Method);
        var run=new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Flow")!;var random=new Random(326+shift);
        for(var trial=0;trial<3000;trial++)
        {
            var bytes=new byte[16];random.NextBytes(bytes);
            object[] values=[bytes[0],unchecked((sbyte)bytes[1]),BitConverter.ToInt16(bytes,2),BitConverter.ToInt32(bytes,4),BitConverter.ToInt32(bytes,8),BitConverter.ToInt32(bytes,12)];
            var input=Make(run.GetParameters()[1].ParameterType,new(values));var actual=Convert.ToUInt64(run.Invoke(null,[321,input]));
            var expected=(BitConverter.ToUInt64(bytes,lane*8)>>shift)&(width==4?uint.MaxValue:(1UL<<(width*8))-1);
            Assert.That(actual,Is.EqualTo(expected));
        }
    }

    [TestCase("low32")] [TestCase("unknown-alias")] [TestCase("wrong-high")] [TestCase("wrong-offset")]
    [TestCase("ordered-first")] [TestCase("ordered-second")] [TestCase("width-mismatch")] [TestCase("unknown-width")]
    [TestCase("partial")] [TestCase("call-between")] [TestCase("read-between")] [TestCase("redefined")]
    public void IncompleteOrUnprovedCopiesRemainUntouched(string kind)
    {
        var f=Build(Record(_app.SystemTypes.SystemInt64Type,_app.SystemTypes.SystemInt64Type));
        switch(kind)
        {
            case "low32":f.LowAlias.IntegerMoveWidth=32;break;
            case "unknown-alias":f.LowAlias.IntegerMoveWidth=0;break;
            case "wrong-high":f.HighAlias.SetOperand(1,Local("X7"));break;
            case "wrong-offset":f.Second.SetOperand(0,Local("stack_-30"));break;
            case "ordered-first":f.First.NativeMemoryAccess=new(8,64,false,false,true);break;
            case "ordered-second":f.Second.NativeMemoryAccess=new(8,64,false,false,true);break;
            case "width-mismatch":f.Second.NativeMemoryAccess=new(4,32,false,false,false);break;
            case "unknown-width":f.First.NativeMemoryAccess=null;break;
            case "partial":f.Second.MemoryAccessSize=4;break;
            case "call-between":f.Body.Insert(3,new(-1,OpCode.CallVoid,new Immediate(123)));break;
            case "read-between":f.Body.Insert(3,Copy(Local("OBSERVED"),f.Frame,8));break;
            case "redefined":f.Body.Insert(2,Copy((LocalVariable)f.LowAlias.Destination!,new Immediate(7)));break;
        }
        // An independently proven upper integer parameter may be bound even when
        // the attempted frame copy is invalid. The copy itself must remain raw.
        Refresh(f);IntegerAggregateParameterRecovery.Run(f.Method,new Arm64CallingConventionResolver());
        Assert.That(f.First.AggregateStoreSize, Is.Zero);
        Assert.That(f.First.MemoryAccessSize,Is.EqualTo(8));Assert.That(f.Second.OpCode,Is.EqualTo(OpCode.Move));
    }

    [TestCase(0, 123, false)] [TestCase(1, 0, true)] [TestCase(int.MinValue, -1, true)]
    public void WordZeroComparisonReadsOnlyTheFirstIncomingMember(int low, int high, bool expected)
    {
        var t = _app.SystemTypes; var f = Build(Record(t.SystemInt32Type, t.SystemInt32Type));
        f.Method.ReturnType = t.SystemBooleanType;
        var result = Local("FLAG", t.SystemBooleanType);
        f.Body.RemoveRange(2, f.Body.Count - 2);
        f.Body.Add(new(-1, OpCode.CheckNotEqual, result, f.LowAlias.Destination!, new Immediate(0)) { IntegerComparisonWidth = 32 });
        f.Body.Add(new(-1, OpCode.Return, result)); Refresh(f);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method, new Arm64CallingConventionResolver()), Is.True);
        Cleanup(f.Method);
        var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Flow")!;
        var input = Make(run.GetParameters()[1].ParameterType, new(new object[] { low, high }));
        Assert.That(run.Invoke(null, [0, input]), Is.EqualTo(expected));
    }

    [TestCase(0)] [TestCase(64)]
    public void UnprovedOrWholeLaneComparisonDoesNotSelectOnlyTheLowMember(int width)
    {
        var t = _app.SystemTypes; var f = Build(Record(t.SystemInt32Type, t.SystemInt32Type));
        f.Method.ReturnType = t.SystemBooleanType;
        var result = Local("FLAG", t.SystemBooleanType);
        f.Body.RemoveRange(2, f.Body.Count - 2);
        var compare = new Instruction(-1, OpCode.CheckNotEqual, result, f.LowAlias.Destination!, new Immediate(0)) { IntegerComparisonWidth = width };
        f.Body.Add(compare); f.Body.Add(new(-1, OpCode.Return, result)); Refresh(f);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method, new Arm64CallingConventionResolver()), Is.False);
        Assert.That(compare.Operands[1], Is.SameAs(f.LowAlias.Destination));
    }

    [TestCase(32)] [TestCase(64)]
    public void BooleanByteSelectionPreservesAllNativeByteValues(int width)
    {
        var t=_app.SystemTypes;var type=Record(t.SystemBooleanType,Record(t.SystemSingleType,t.SystemSingleType,t.SystemSingleType));
        var f=Build(type);var ret=width==32?t.SystemUInt32Type:t.SystemUInt64Type;f.Method.ReturnType=ret;
        var result=Local("RESULT",ret);f.Body.RemoveRange(2,f.Body.Count-2);
        f.Body.Add(new(-1,OpCode.And,result,f.LowAlias.Destination!,new Immediate(255)){IntegerArithmeticWidth=width});
        f.Body.Add(new(-1,OpCode.Return,result));Refresh(f);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method,new Arm64CallingConventionResolver()),Is.True);Cleanup(f.Method);
        var run=new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Flow")!;
        for(var n=0;n<256;n++)
        {
            var raw=(byte)n;var flag=System.Runtime.CompilerServices.Unsafe.As<byte,bool>(ref raw);
            var input=Make(run.GetParameters()[1].ParameterType,new(new object[]{flag,1f,2f,3f}));
            Assert.That(Convert.ToUInt64(run.Invoke(null,[0,input])),Is.EqualTo((ulong)n));
        }
    }

    [Test]
    public void HighLaneOnlyStillLoadsCorrectSignatureParameterAfterTypePropagation()
    {
        var t=_app.SystemTypes;var type=Record(t.SystemInt64Type,t.SystemInt32Type,t.SystemInt32Type);var f=Build(type);
        f.Method.ReturnType=t.SystemUInt32Type;var result=Local("RESULT",t.SystemUInt32Type);
        f.Body.Clear();f.Body.Add(f.HighAlias);
        f.Body.Add(new(-1,OpCode.And,result,f.HighAlias.Destination!,new Immediate(uint.MaxValue)){IntegerArithmeticWidth=32});
        f.Body.Add(new(-1,OpCode.Return,result));f.Method.ParameterLocals=[];Refresh(f);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method,new Arm64CallingConventionResolver()),Is.True);
        var parameter=f.Method.ParameterLocals.Single();Assert.That(parameter.ParameterIndex,Is.EqualTo(1));
        LocalVariables.ResolveTypesAndFields(f.Method);Assert.That(parameter.Type!.FullName,Is.EqualTo(type.FullName));
        Cleanup(f.Method);var run=new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Flow")!;var random=new Random(327);
        for(var trial=0;trial<3000;trial++)
        {
            var value=(int)random.NextInt64(int.MinValue,(long)int.MaxValue+1);
            var input=Make(run.GetParameters()[1].ParameterType,new(new object[]{random.NextInt64(),value,~value}));
            Assert.That(run.Invoke(null,[123,input]),Is.EqualTo(unchecked((uint)value)));
        }
    }

    [TestCase("padding")] [TestCase("partial-leaf")] [TestCase("floating-leaf")] [TestCase("unknown-operation")]
    [TestCase("unknown-shift")] [TestCase("non-byte-shift")] [TestCase("truncated-alias")]
    public void MasksRequireACompleteMetadataScalarAndKnownRegisterWidth(string kind)
    {
        var t=_app.SystemTypes;var type=Record(t.SystemBooleanType,Record(t.SystemSingleType,t.SystemSingleType,t.SystemSingleType));var f=Build(type);
        f.Body.RemoveRange(2,f.Body.Count-2);var shifted=Local("SHIFTED");var result=Local("RESULT",t.SystemUInt32Type);
        var shift=kind=="padding"?8:kind=="non-byte-shift"?3:32;
        if(kind=="truncated-alias")f.LowAlias.IntegerMoveWidth=32;
        f.Body.Add(new(-1,OpCode.ShiftRightUnsigned,shifted,f.LowAlias.Destination!,new Immediate(shift)){IntegerShiftWidth=kind=="unknown-shift"?0:64});
        f.Body.Add(new(-1,OpCode.And,result,shifted,new Immediate(kind is "floating-leaf" or "truncated-alias"?uint.MaxValue:255)){IntegerArithmeticWidth=kind=="unknown-operation"?0:32});
        f.Body.Add(new(-1,OpCode.Return,result));Refresh(f);
        Assert.That(IntegerAggregateParameterRecovery.Run(f.Method,new Arm64CallingConventionResolver()),Is.False);
    }

    [TestCase(0xAA0203F3U,64,0)] [TestCase(0x2A0203F3U,32,0)]
    [TestCase(0xF2401E7FU,0,64)] [TestCase(0x72001E7FU,0,32)]
    public void DecoderPreservesMovAndTestWidth(uint word,int moveWidth,int testWidth)
    {
        var type=Record(_app.SystemTypes.SystemInt64Type,_app.SystemTypes.SystemInt64Type);var f=Build(type);
        var native=Disassembler.Disassemble(BitConverter.GetBytes(word),0x9000).ToList();var body=new List<Instruction>();
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0],native,0,body,[],f.Method);
        var instruction=body.Single(i=>i.OpCode==(moveWidth!=0?OpCode.Move:OpCode.And));
        Assert.That(instruction.IntegerMoveWidth,Is.EqualTo(moveWidth));Assert.That(instruction.IntegerArithmeticWidth,Is.EqualTo(testWidth));
    }
}
