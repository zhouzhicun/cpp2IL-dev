using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using AField = AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes;

namespace Cpp2IL.Core.Tests.Analysis;

public class IntegerAggregateScalarProjectionTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private GenericInstanceTypeAnalysisContext Record(params TypeAnalysisContext[] fields)
    {
        var type = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Record" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < fields.Length; i++) type.InjectFieldContext("Member" + i, fields[i], FieldAttributes.Public);
        return new(type, []);
    }
    private static LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
    private sealed record Fixture(MethodAnalysisContext Method, MethodAnalysisContext Producer, MethodAnalysisContext Observe,
        MethodAnalysisContext Echo, GenericInstanceTypeAnalysisContext Type, TypeAnalysisContext Scalar, List<Instruction> Body,
        LocalVariable Low, LocalVariable Alias, Instruction Anchor, Instruction Copy, Instruction Use);
    private Fixture Build(string shape, string name, bool nested)
    {
        var scalar = _app.AllTypes.Single(t => t.FullName == "System." + name);
        var type = Record(nested ? Record(scalar) : scalar, _app.SystemTypes.SystemStringType);
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Consumers", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", scalar, MethodAttributes.Public | MethodAttributes.Static, type, scalar, new SzArrayTypeAnalysisContext(scalar));
        var producer = owner.InjectMethodContext("Produce", type, MethodAttributes.Public | MethodAttributes.Static, type);
        var observe = owner.InjectMethodContext("Observe", _app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static, type);
        var echo = owner.InjectMethodContext("Echo", scalar, MethodAttributes.Public | MethodAttributes.Static, scalar);
        var input = L(method.Parameters[0].ParameterName, type);var replacement = L(method.Parameters[1].ParameterName, scalar);
        var array = L(method.Parameters[2].ParameterName, method.Parameters[2].ParameterType);
        var produced = L("produced", type);var low = L("low", type);var alias = L("alias", type);var result = L("result", scalar);
        var anchor = new Instruction(1, OpCode.Move, low, produced) { Address = 0x8100, IntegerAggregateLowLaneType = type };
        var width = name is "Boolean" or "Byte" or "SByte" ? 1 : name is "Char" or "Int16" or "UInt16" ? 2 : name.EndsWith("64") ? 8 : 4;
        var copy = new Instruction(2, OpCode.Move, alias, low) { Address = 0x8104, IntegerMoveWidth = width == 8 ? 64 : 32 };
        List<Instruction> body = [new(0, OpCode.Call, producer, produced, input) { Address = 0x8100 }, anchor, copy];
        var part = GenericInstanceFieldLayout.Layout(type, 8).First();var mutationOwner = produced;
        if (nested)
        {
            var pointer = L("inner", new ByRefTypeAnalysisContext(part.Type));
            body.Add(new(-1, OpCode.Move, pointer, new AddressOf(new FieldReference(part.Field, produced, 0))));
            mutationOwner = pointer;part = GenericInstanceFieldLayout.Layout(part.Type, 8).Single();
        }
        body.Add(new(-1, OpCode.Move, new FieldReference(part.Field, mutationOwner, 0), replacement));
        body.Add(new(-1, OpCode.CallVoid, observe, low));
        Instruction use;
        if (shape == "call")
        {
            use = new(-1, OpCode.Call, echo, result, alias) { CallArgumentLayout = CallArgumentLayout.Signature };
            body.Add(use);body.Add(new(-1, OpCode.Return, result));
        }
        else if (shape is "field" or "array")
        {
            var field = owner.InjectFieldContext("Stored", scalar, FieldAttributes.Public | FieldAttributes.Static);
            IOperand destination = shape == "field" ? new FieldReference(field, L("display", owner), 0) : new ArrayAccess(array, new Immediate(0));
            use = new(-1, OpCode.Move, destination, alias) { Address = 0x8120, MemoryAccessSize = width, NativeMemoryAccess = new(width, width == 8 ? 64 : 32, false, false, false) };
            body.Add(use);body.Add(new(-1, OpCode.Move, result, destination));body.Add(new(-1, OpCode.Return, result));
        }
        else { use = new(-1, OpCode.Return, alias);body.Add(use); }
        method.ParameterLocals = [input, replacement, array];method.AnalysisWarnings = [];
        var fixture = new Fixture(method, producer, observe, echo, type, scalar, body, low, alias, anchor, copy, use);Refresh(fixture);return fixture;
    }
    private static void Refresh(Fixture f)
    {
        for (var i = 0; i < f.Body.Count; i++) f.Body[i].Index = i;
        f.Method.ControlFlowGraph = new ISILControlFlowGraph(f.Body); f.Method.ControlFlowGraph.MergeCallBlocks();
        f.Method.Locals = f.Body.SelectMany(MatchContext.ReadLocals).Concat(f.Body.Select(i => i.Destination).OfType<LocalVariable>()).Concat(f.Method.ParameterLocals).Distinct().ToList();
    }
    private static object Make(Type type, object scalar, string tail)
    {
        var value = Activator.CreateInstance(type)!;
        foreach (var field in type.GetFields())
            field.SetValue(value, field.FieldType == typeof(string) ? tail : field.FieldType.IsPrimitive ? scalar : Make(field.FieldType, scalar, tail));
        return value;
    }
    private static object First(object value)
    {
        var field = value.GetType().GetFields()[0];var first = field.GetValue(value)!;
        return field.FieldType.IsPrimitive ? first : First(first);
    }
    private static object Number(string name, ulong bits) => name switch
    { "Boolean" => (object)((bits & 1) != 0), "Byte" => (object)(byte)bits, "SByte" => (object)(sbyte)bits, "Char" => (object)(char)bits, "Int16" => (object)(short)bits, "UInt16" => (object)(ushort)bits, "Int32" => (object)(int)bits, "UInt32" => (object)(uint)bits, "Int64" => (object)(long)bits, _ => bits };

    [Test, Combinatorial]
    public void IntegralConsumersKeepTheirOriginalLaneAndWholeSnapshot([Values("return", "call", "field", "array")] string shape,
        [Values("Boolean", "Byte", "SByte", "Char", "Int16", "UInt16", "Int32", "UInt32", "Int64", "UInt64")] string name, [Values] bool nested, [Values] bool deferred)
    {
        var f = Build(shape, name, nested);
        if (deferred)
        {
            f.Anchor.IntegerAggregateLowLaneType = null;
            SetProducer(f.Anchor, f.Body[0]);
            f.Body[0].CallArgumentLayout = CallArgumentLayout.Signature;
            f.Body[0].SetOperand(0, new Immediate(0x18000100));
            f.Low.Type = null;
            Assert.That(IntegerAggregateReferenceProjection.Run(f.Method), Is.False, "the native address alone does not prove a return type");
            SsaSimplifier.Run(f.Method); CopyCoalescer.Run(f.Method); Simplifier.Simplify(f.Method);
            f.Body[0].SetOperand(0, f.Producer);
        }
        Assert.That(IntegerAggregateReferenceProjection.Run(f.Method), Is.True);
        Assert.That(IntegerAggregateReferenceProjection.Run(f.Method), Is.False);
        for (var i = 0; i < 3; i++) { SsaSimplifier.Run(f.Method);DeadCodeEliminator.Run(f.Method); }
        CopyCoalescer.Run(f.Method);LocalVariables.RemoveUnused(f.Method);
        var harness = new AggregateExecutionHarness(_app);var scalarSig = harness.Signature(_app.SystemTypes.SystemInt32Type);
        var calls = new FieldDefinition("Calls", AField.Public | AField.Static, new FieldSignature(scalarSig));harness.Owner.Fields.Add(calls);
        var produce = harness.Method(f.Producer);produce.CilMethodBody = new CilMethodBody();var il = produce.CilMethodBody.Instructions;
        il.Add(CilOpCodes.Ldsfld,calls);il.Add(CilOpCodes.Ldc_I4_1);il.Add(CilOpCodes.Add);il.Add(CilOpCodes.Stsfld,calls);il.Add(CilOpCodes.Ldarg_0);il.Add(CilOpCodes.Ret);
        var seen = new FieldDefinition("Seen", AField.Public | AField.Static, new FieldSignature(harness.Signature(f.Type)));harness.Owner.Fields.Add(seen);
        var observe = harness.Method(f.Observe);observe.CilMethodBody = new CilMethodBody();
        observe.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);observe.CilMethodBody.Instructions.Add(CilOpCodes.Stsfld,seen);observe.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var echo = harness.Method(f.Echo);echo.CilMethodBody = new CilMethodBody();echo.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);echo.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        var generated = harness.Emit(f.Method);var run = generated.GetMethod("Run")!;var random = new Random(390);var bytes = new byte[8];
        for (var i = 0; i < 1000; i++)
        {
            random.NextBytes(bytes);var bits = i < 5 ? new ulong[] { 0, ulong.MaxValue, 0x8000000000000000, 0x80000000, 0x7fffffffffffffff }[i] : BitConverter.ToUInt64(bytes);
            var expected = Number(name,bits);var replacement = Number(name,~bits);var tail = new string('x', i % 19);
            var input = Make(run.GetParameters()[0].ParameterType,expected,tail);var array = Array.CreateInstance(run.GetParameters()[2].ParameterType.GetElementType()!,1);
            generated.GetField("Calls")!.SetValue(null,0);
            Assert.That(run.Invoke(null,[input,replacement,array]), Is.EqualTo(expected));
            Assert.That(generated.GetField("Calls")!.GetValue(null), Is.EqualTo(1));
            var whole = generated.GetField("Seen")!.GetValue(null)!;
            Assert.That(First(whole), Is.EqualTo(expected));Assert.That(whole.GetType().GetFields().Last().GetValue(whole), Is.SameAs(tail));
            if (shape == "array") Assert.That(array.GetValue(0), Is.EqualTo(expected));
        }
    }

    private static void SetProducer(Instruction anchor, Instruction producer) =>
        typeof(Instruction).GetField("IntegerAggregateReturnCall")?.SetValue(anchor, producer);

    [TestCase("unresolved")] [TestCase("void")] [TestCase("reference")] [TestCase("hfa")]
    [TestCase("large")] [TestCase("small")] [TestCase("different-source")] [TestCase("different-destination")]
    [TestCase("removed-call")] [TestCase("call-after-anchor")] [TestCase("intervening-mutation")]
    [TestCase("redefinition")] [TestCase("parameter")] [TestCase("frame")] [TestCase("raw-call")]
    [TestCase("changed-opcode")] [TestCase("unknown-copy")] [TestCase("stale-type")]
    public void DeferredReturnRequiresTheSameUnmodifiedProducer(string kind)
    {
        var f = Build("return", "Int32", false); var call = f.Body[0];
        f.Anchor.IntegerAggregateLowLaneType = null; SetProducer(f.Anchor, call);
        call.CallArgumentLayout = CallArgumentLayout.Signature;
        var produced = (LocalVariable)f.Anchor.Operands[1];
        var t = _app.SystemTypes;
        switch (kind)
        {
            case "stale-type": f.Anchor.IntegerAggregateLowLaneType = f.Type; f.Producer.ReturnType = t.SystemObjectType; break;
            case "unresolved": call.SetOperand(0, new Immediate(0x18000100)); break;
            case "void": f.Producer.ReturnType = t.SystemVoidType; break;
            case "reference": f.Producer.ReturnType = t.SystemObjectType; break;
            case "hfa": f.Producer.ReturnType = Record(t.SystemSingleType,t.SystemSingleType,t.SystemSingleType); break;
            case "large": f.Producer.ReturnType = Record(t.SystemInt64Type,t.SystemInt64Type,t.SystemInt64Type); break;
            case "small": f.Producer.ReturnType = Record(t.SystemInt32Type); break;
            case "different-source": f.Anchor.SetOperand(1,L("unrelated",f.Type)); break;
            case "different-destination": call.SetOperand(1,L("unrelated",f.Type)); break;
            case "removed-call": f.Body.Remove(call); break;
            case "call-after-anchor": f.Body.Remove(call); f.Body.Insert(1,call); break;
            case "intervening-mutation": f.Body.Insert(1,new(-1,OpCode.Move,new FieldReference(GenericInstanceFieldLayout.Layout(f.Type,8).First().Field,produced,0),new Immediate(23))); break;
            case "redefinition": f.Body.Insert(1,new(-1,OpCode.Move,produced,f.Method.ParameterLocals[0])); break;
            case "parameter": f.Method.ParameterLocals.Add(produced); break;
            case "frame": produced.Register = new Register(null,"stack_-20"); break;
            case "raw-call": call.CallArgumentLayout = CallArgumentLayout.NativeRegisters; break;
            case "changed-opcode": call.OpCode = OpCode.CallVoid; break;
            case "unknown-copy": f.Copy.IntegerMoveWidth = 0; break;
        }
        Refresh(f); var before=string.Join("\n",f.Method.ControlFlowGraph!.Instructions);
        Assert.That(IntegerAggregateReferenceProjection.Run(f.Method), Is.False);
        Assert.That(string.Join("\n",f.Method.ControlFlowGraph.Instructions), Is.EqualTo(before));
    }

    [Test]
    public void ChangingTheSnapshotOpcodeClearsDeferredOrigin()
    {
        var f=Build("return","Int32",false);SetProducer(f.Anchor,f.Body[0]);
        f.Anchor.OpCode=OpCode.Add;
        Assert.That(typeof(Instruction).GetField("IntegerAggregateReturnCall")?.GetValue(f.Anchor),Is.Null);
    }

    [TestCase("no-origin")] [TestCase("unknown-copy")] [TestCase("memory-copy")] [TestCase("multiple")]
    [TestCase("mutable-low")] [TestCase("mutable-copy")] [TestCase("parameter")] [TestCase("frame")]
    [TestCase("wrong-leaf")] [TestCase("ordered")] [TestCase("partial")] [TestCase("wide")]
    [TestCase("native-width")] [TestCase("floating")] [TestCase("unknown-store")] [TestCase("raw-call")]
    [TestCase("wide-leaf-word-copy")] [TestCase("explicit-layout")]
    public void IntegralProjectionRequiresSourceAndConsumerProof(string kind)
    {
        var shape = kind is "ordered" or "partial" or "wide" or "native-width" or "floating" or "unknown-store" ? "field" : kind == "raw-call" ? "call" : "return";
        var f = Build(shape, kind == "wide-leaf-word-copy" ? "Int64" : "Int32", false);
        switch (kind)
        {
            case "no-origin": f.Anchor.IntegerAggregateLowLaneType = null;break;
            case "unknown-copy": f.Copy.IntegerMoveWidth = 0;break;
            case "memory-copy": f.Copy.MemoryAccessSize = 4;break;
            case "multiple": f.Body.Insert(3,new(-1,OpCode.Move,f.Alias,new Immediate(0)));break;
            case "mutable-low": f.Body.Insert(3,new(-1,OpCode.Move,L("address"),new AddressOf(f.Low)));break;
            case "mutable-copy": f.Body.Insert(3,new(-1,OpCode.Move,L("address"),new AddressOf(f.Alias)));break;
            case "parameter": f.Method.ParameterLocals.Add(f.Alias);break;
            case "frame": f.Alias.Register = new Register(null,"stack_-20");break;
            case "wrong-leaf": f.Method.ReturnType = _app.SystemTypes.SystemUInt32Type;break;
            case "ordered": f.Use.NativeMemoryAccess = new(4,32,false,false,true);break;
            case "partial": f.Use.MemoryAccessSize = 2;f.Use.NativeMemoryAccess = new(2,32,false,false,false);break;
            case "wide": f.Use.MemoryAccessSize = 8;f.Use.NativeMemoryAccess = new(8,64,false,false,false);break;
            case "native-width": f.Use.NativeMemoryAccess = new(4,64,false,false,false);break;
            case "floating": f.Use.NativeMemoryAccess = new(4,32,false,true,false);break;
            case "unknown-store": f.Use.MemoryAccessSize = 0;f.Use.NativeMemoryAccess = null;break;
            case "raw-call": f.Use.CallArgumentLayout = CallArgumentLayout.NativeRegisters;break;
            case "wide-leaf-word-copy": f.Copy.IntegerMoveWidth = 32;break;
            case "explicit-layout": f.Type.GenericType.OverrideAttributes = TypeAttributes.Public | TypeAttributes.ExplicitLayout;break;
        }
        Refresh(f);var before=string.Join("\n",f.Method.ControlFlowGraph!.Instructions);
        Assert.That(IntegerAggregateReferenceProjection.Run(f.Method), Is.False);
        Assert.That(string.Join("\n",f.Method.ControlFlowGraph.Instructions), Is.EqualTo(before));
    }
}

