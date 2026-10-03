using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Graphs;

namespace Cpp2IL.Core.Tests.Analysis;

public class PackedIntegerOperandRecoveryTests
{
    [Test]
    public void ConditionalIncrementBeforeArithmeticShiftPreservesSignedDivision()
    {
        var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Half" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("Low", t.SystemInt32Type, FieldAttributes.Public);
        owner.InjectFieldContext("High", t.SystemInt32Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var method = owner.InjectMethodContext("Run", t.SystemInt32Type, MethodAttributes.Public | MethodAttributes.Static, type);
        var p = new LocalVariable(method.Parameters[0].ParameterName, new(null, "X0"), type) { ParameterIndex = 0 };
        var condition = new LocalVariable("negative", new(null, "COND"), t.SystemBooleanType);
        var incremented = new LocalVariable("incremented", new(null, "INC"));
        var copied = new LocalVariable("copied", new(null, "COPY"));
        var merged = new LocalVariable("merged", new(null, "PHI"));
        var result = new LocalVariable("result", new(null, "RESULT"));
        var start = new Block(); var negative = new Block(); var nonnegative = new Block(); var end = new Block();
        start.Instructions = [new(-1, OpCode.CheckLess, condition, p, new Immediate(0)) { IntegerComparisonWidth = 32 },
            new(-1, OpCode.ConditionalJump, negative, condition)];
        negative.Instructions = [new(-1, OpCode.Add, incremented, p, new Immediate(1)) { IntegerArithmeticWidth = 32 }, new(-1, OpCode.Jump, end)];
        nonnegative.Instructions = [new(-1, OpCode.Move, copied, p) { IntegerMoveWidth = 32 }, new(-1, OpCode.Jump, end)];
        end.Instructions = [new(-1, OpCode.Phi, merged, copied, incremented),
            new(-1, OpCode.ShiftRight, result, merged, new Immediate(1)) { IntegerShiftWidth = 32 }, new(-1, OpCode.Return, result)];
        var cfg = method.ControlFlowGraph = new ISILControlFlowGraph([]);
        cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, start, nonnegative, negative, end, cfg.ExitBlock];
        void Link(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        Link(cfg.EntryBlock, start); Link(start, nonnegative); Link(start, negative);
        Link(nonnegative, end); Link(negative, end); Link(end, cfg.ExitBlock);
        for (var i = 0; i < cfg.Blocks.Count; i++) { cfg.Blocks[i].ID = i; cfg.Blocks[i].CalculateBlockType(); }
        method.ParameterLocals = [p]; method.Locals = [p, condition, incremented, copied, merged, result]; method.AnalysisWarnings = [];
        LocalVariables.ResolveTypesAndFields(method);
        SsaForm.Remove(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        foreach (var low in new[] { 0, 1, -1, 2, -2, 3, -3, int.MinValue, int.MaxValue })
        foreach (var high in new[] { 0, -1, int.MinValue, int.MaxValue })
        {
            var value = Activator.CreateInstance(run.GetParameters()[0].ParameterType)!;
            value.GetType().GetField("Low")!.SetValue(value, low);
            value.GetType().GetField("High")!.SetValue(value, high);
            Assert.That(run.Invoke(null, [value]), Is.EqualTo(low / 2));
        }
    }

    [TestCase(OpCode.Xor, 32)] [TestCase(OpCode.Xor, 64)]
    [TestCase(OpCode.Negate, 32)] [TestCase(OpCode.Negate, 64)]
    public void ConditionalUnaryOperationReadsNativeBits(OpCode operation, int width)
    {
        var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Unary" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("Low", t.SystemInt32Type, FieldAttributes.Public);
        owner.InjectFieldContext("High", t.SystemInt32Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var scalar = width == 32 ? t.SystemUInt32Type : t.SystemUInt64Type;
        var method = owner.InjectMethodContext("Run", scalar, MethodAttributes.Public | MethodAttributes.Static, type);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new(null, "X0"), type) { ParameterIndex = 0 };
        var output = new LocalVariable("result", new(null, "X1"), scalar);
        var unary = operation == OpCode.Xor
            ? new Instruction(0, operation, output, input, new Immediate(-1L))
            : new Instruction(0, operation, output, input);
        unary.IntegerArithmeticWidth = width;
        method.ParameterLocals = [input]; method.Locals = [input, output]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([unary, new(1, OpCode.Return, output)]);
        Assert.That(PackedIntegerOperandRecovery.Run(method), Is.True);
        Assert.That(PackedIntegerOperandRecovery.Run(method), Is.False);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        foreach (var low in new[] { 0, 1, -1, int.MinValue, int.MaxValue })
        foreach (var high in new[] { 0, 1, -1, int.MinValue, int.MaxValue })
        {
            var value = Activator.CreateInstance(run.GetParameters()[0].ParameterType)!;
            value.GetType().GetField("Low")!.SetValue(value, low);
            value.GetType().GetField("High")!.SetValue(value, high);
            var bits = (ulong)(uint)low | ((ulong)(uint)high << 32);
            var expected = operation == OpCode.Xor ? ~bits : unchecked(0UL - bits);
            if (width == 32) expected = (uint)expected;
            Assert.That(Convert.ToUInt64(run.Invoke(null, [value])), Is.EqualTo(expected));
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void NarrowNativeCopyCannotSeedAWholeAggregateAtAJoin(bool previouslyErased)
    {
        var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "NarrowJoin" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("Low", t.SystemInt32Type, FieldAttributes.Public);
        owner.InjectFieldContext("High", t.SystemInt32Type, FieldAttributes.Public);
        var record = new GenericInstanceTypeAnalysisContext(owner, []);
        var method = owner.InjectMethodContext("Run", t.SystemUInt64Type, MethodAttributes.Public | MethodAttributes.Static,
            record, t.SystemBooleanType, t.SystemUInt32Type);
        var p = method.Parameters.Select((a, i) => new LocalVariable(a.ParameterName, new(null, "P" + i), a.ParameterType) { ParameterIndex = i }).ToArray();
        var low = new LocalVariable("low", new(null, "LOW"), previouslyErased ? record : null);
        var merged = new LocalVariable("merged", new(null, "MERGED"));
        var start = new Block(); var left = new Block(); var right = new Block(); var end = new Block();
        start.Instructions = [new(-1, OpCode.ConditionalJump, right, p[1])];
        left.Instructions = [new(-1, OpCode.Move, low, p[0]) { IntegerMoveWidth = 32 }, new(-1, OpCode.Jump, end)];
        right.Instructions = [new(-1, OpCode.Jump, end)];
        end.Instructions = [new(-1, OpCode.Phi, merged, low, p[2]), new(-1, OpCode.Return, merged)];
        var cfg = method.ControlFlowGraph = new ISILControlFlowGraph([]);
        cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, start, left, right, end, cfg.ExitBlock];
        void Link(Block a, Block b) { a.Successors.Add(b); b.Predecessors.Add(a); }
        Link(cfg.EntryBlock, start); Link(start, right); Link(start, left); Link(left, end); Link(right, end); Link(end, cfg.ExitBlock);
        for (var i = 0; i < cfg.Blocks.Count; i++) { cfg.Blocks[i].ID = i; cfg.Blocks[i].CalculateBlockType(); }
        method.ParameterLocals = [.. p]; method.Locals = [.. p, low, merged]; method.AnalysisWarnings = [];
        LocalVariables.ResolveTypesAndFields(method);
        Assert.That(low.Type!.FullName, Is.EqualTo("System.UInt32"));
        Assert.That(merged.Type!.FullName, Is.EqualTo("System.UInt32"));
        SsaForm.Remove(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        foreach (var first in new[] { 0, -1, int.MinValue, int.MaxValue })
        foreach (var second in new[] { 0, -1, int.MinValue, int.MaxValue })
        {
            var value = Activator.CreateInstance(run.GetParameters()[0].ParameterType)!;
            value.GetType().GetField("Low")!.SetValue(value, first); value.GetType().GetField("High")!.SetValue(value, second);
            Assert.That(run.Invoke(null, [value, false, 123U]), Is.EqualTo((ulong)(uint)first));
            Assert.That(run.Invoke(null, [value, true, 123U]), Is.EqualTo(123UL));
        }
    }

    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Load() => app = TestGameLoader.LoadSimple2019Game();
    [TestCase("Byte"),TestCase("SByte"),TestCase("Int16"),TestCase("UInt16")]
    public void NativeNarrowingReadsPackedBitsInsteadOfCastingTheManagedStruct(string target)
    {
        var t=app.SystemTypes;
        var owner=new InjectedTypeAnalysisContext(app.Assemblies.First(),"Tests","Packed"+Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType,TypeAttributes.Public|TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("rgba",t.SystemUInt32Type,FieldAttributes.Public);
        var type=new GenericInstanceTypeAnalysisContext(owner,[]);
        var scalar=target switch{"Byte"=>t.SystemByteType,"SByte"=>t.SystemSByteType,"Int16"=>t.SystemInt16Type,_=>t.SystemUInt16Type};
        var method=owner.InjectMethodContext("Run",scalar,MethodAttributes.Public|MethodAttributes.Static,type);
        var p=new LocalVariable(method.Parameters[0].ParameterName,new Register(null,"X0"),type){ParameterIndex=0};
        var result=new LocalVariable("result",new Register(null,"R"),scalar);
        method.ParameterLocals=[p];method.Locals=[p,result];method.AnalysisWarnings=[];
        method.ControlFlowGraph=new([new(0,OpCode.Convert,result,scalar,p),new(1,OpCode.Return,result)]);
        Assert.That(PackedIntegerOperandRecovery.Run(method),Is.True);
        var run=new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        foreach(var bits in new[]{0U,1U,0xFFU,0x80U,0xFFFFU,0x8000U,0x1234ABCDU,0xFFFFFFFFU})
        {
            var value=Activator.CreateInstance(run.GetParameters()[0].ParameterType)!;
            value.GetType().GetField("rgba")!.SetValue(value,bits);
            long expected=target switch{"Byte"=>(byte)bits,"SByte"=>unchecked((sbyte)bits),"Int16"=>unchecked((short)bits),_=>(ushort)bits};
            Assert.That(Convert.ToInt64(run.Invoke(null,[value])),Is.EqualTo(expected));
        }
    }
    [TestCase(32)] [TestCase(64)]
    public void NativeIntegerArithmeticPreservesBothSignedWordsAndCarry(int width)
    {
        var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "Pair" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("Low", t.SystemInt32Type, FieldAttributes.Public);
        owner.InjectFieldContext("High", t.SystemInt32Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var scalar = width == 32 ? t.SystemUInt32Type : t.SystemUInt64Type;
        var method = owner.InjectMethodContext("AddBits", scalar, MethodAttributes.Public | MethodAttributes.Static, type, scalar);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null,"X0"),type) { ParameterIndex=0 };
        var addend = new LocalVariable(method.Parameters[1].ParameterName, new Register(null,"X1"),scalar) { ParameterIndex=1 };
        var output = new LocalVariable("result",new Register(null,"X2"),scalar);
        var add = new Instruction(0,OpCode.Add,output,input,addend) { Address=0x1234,IntegerArithmeticWidth=width };
        method.ParameterLocals=[input,addend];method.Locals=[input,addend,output];method.AnalysisWarnings=[];
        method.ControlFlowGraph=new([add,new(1,OpCode.Return,output)]);
        Assert.That(PackedIntegerOperandRecovery.Run(method),Is.True);
        Assert.That(PackedIntegerOperandRecovery.Run(method),Is.False);
        Assert.That(method.ControlFlowGraph.Instructions.Where(i=>i!=add&&i.OpCode!=OpCode.Return).All(i=>i.Address==0x1234),Is.True);
        var run=new AggregateExecutionHarness(app).Emit(method).GetMethod("AddBits")!;
        var valueType=run.GetParameters()[0].ParameterType;
        foreach(var low in new[]{0,1,-1,int.MinValue,int.MaxValue})
        foreach(var high in new[]{0,1,-1,int.MinValue,int.MaxValue})
        foreach(var delta in new[]{0UL,1UL,4UL,0xFFFFFFFFUL})
        {
            var value=Activator.CreateInstance(valueType)!;
            valueType.GetField("Low")!.SetValue(value,low);valueType.GetField("High")!.SetValue(value,high);
            var bits=(ulong)(uint)low|((ulong)(uint)high<<32);
            object argument=width==32?(object)(uint)delta:delta;
            var actual=Convert.ToUInt64(run.Invoke(null,[value,argument]));
            var expected=width==32?unchecked((uint)(bits+delta)):unchecked(bits+delta);
            Assert.That(actual,Is.EqualTo(expected),$"{low} {high} {delta}");
        }
    }
    [TestCase(32)] [TestCase(64)]
    public void LargerAggregateProjectsOnlyTheProvedLowRegisterLane(int width)
    {
        var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "FourWords" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        foreach (var field in new[] { "x", "y", "width", "height" })
            owner.InjectFieldContext(field, t.SystemInt32Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var scalar = width == 32 ? t.SystemUInt32Type : t.SystemUInt64Type;
        var method = owner.InjectMethodContext("AddLowLane", scalar, MethodAttributes.Public | MethodAttributes.Static, type);
        var input = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "X0"), type) { ParameterIndex = 0 };
        var output = new LocalVariable("output", new Register(null, "X1"), scalar);
        var add = new Instruction(0, OpCode.Add, output, input, new Immediate(8)) { Address = 0xA52B84, IntegerArithmeticWidth = width };
        method.ParameterLocals = [input]; method.Locals = [input, output]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([add, new(1, OpCode.Return, output)]);
        Assert.That(PackedIntegerOperandRecovery.Run(method), Is.True);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("AddLowLane")!;
        var value = Activator.CreateInstance(run.GetParameters()[0].ParameterType)!;
        value.GetType().GetField("x")!.SetValue(value, -2);
        value.GetType().GetField("y")!.SetValue(value, 3);
        value.GetType().GetField("width")!.SetValue(value, 999);
        value.GetType().GetField("height")!.SetValue(value, 999);
        var result = Convert.ToUInt64(run.Invoke(null, [value]));
        Assert.That(result, Is.EqualTo(width == 32 ? (ulong)6 : ((4UL << 32) | (uint)6)));
    }
    [Test] public void NoNativeWidthDoesNotInventBitwiseMeaning()
    {
        var type=app.AllTypes.First(t=>t.FullName=="UnityEngine.Color32");
        var owner=new InjectedTypeAnalysisContext(app.Assemblies.First(),"Tests","UnknownWidth",app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Run",type,MethodAttributes.Static);
        var value=new LocalVariable("value",new Register(null,"X0"),type);
        method.ControlFlowGraph=new([new(0,OpCode.Add,value,value,new Immediate(1))]);
        Assert.That(PackedIntegerOperandRecovery.Run(method),Is.False);
    }

    [TestCase("Byte", 32)] [TestCase("SByte", 32)] [TestCase("Int16", 32)]
    [TestCase("UInt16", 32)] [TestCase("Char", 32)] [TestCase("Byte", 64)]
    [TestCase("UInt16", 64)]
    public void NarrowScalarMovesExtractTheLowNativeBits(string target, int width)
    {
        var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "Packed" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("Low", t.SystemInt32Type, FieldAttributes.Public);
        owner.InjectFieldContext("High", t.SystemInt32Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var scalar = target switch { "Byte" => t.SystemByteType, "SByte" => t.SystemSByteType,
            "Int16" => t.SystemInt16Type, "UInt16" => t.SystemUInt16Type, _ => t.SystemCharType };
        var method = owner.InjectMethodContext("Run", scalar, MethodAttributes.Public | MethodAttributes.Static, type);
        var source = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "X0"), type) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, "X1"), scalar);
        var move = new Instruction(0, OpCode.Move, result, source) { Address = 0x1234, IntegerMoveWidth = width };
        method.ParameterLocals = [source]; method.Locals = [source, result]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([move, new(1, OpCode.Return, result)]);
        Assert.That(PackedIntegerOperandRecovery.Run(method), Is.True);
        Assert.That(PackedIntegerOperandRecovery.Run(method), Is.False);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        foreach (var bits in new[] { 0, 1, 127, 128, 255, 256, 32767, 32768, 65535, 65536, -1, int.MinValue, int.MaxValue })
        foreach (var high in new[] { 0, -1, int.MinValue, int.MaxValue })
        {
            var value = Activator.CreateInstance(run.GetParameters()[0].ParameterType)!;
            value.GetType().GetField("Low")!.SetValue(value, bits); value.GetType().GetField("High")!.SetValue(value, high);
            long expected = target switch { "Byte" => unchecked((byte)bits), "SByte" => unchecked((sbyte)bits),
                "Int16" => unchecked((short)bits), _ => unchecked((ushort)bits) };
            Assert.That(Convert.ToInt64(run.Invoke(null, [value])), Is.EqualTo(expected));
        }
    }

    [TestCase("unknown_width")] [TestCase("floating_move")]
    [TestCase("memory_read")] [TestCase("floating_member")]
    public void NarrowScalarProjectionRequiresNativeWidthAndIntegralLayout(string mutation)
    {
        var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "UnprovedPacked" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("Low", mutation == "floating_member" ? t.SystemSingleType : t.SystemInt32Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var method = owner.InjectMethodContext("Run", t.SystemByteType, MethodAttributes.Static, type);
        var source = new LocalVariable("source", new Register(null, "X0"), type);
        var result = new LocalVariable("result", new Register(null, "X1"), t.SystemByteType);
        var move = new Instruction(0, OpCode.Move, result, source) { IntegerMoveWidth = mutation == "unknown_width" ? 0 : 32 };
        if (mutation == "floating_move") move.FloatingMoveWidth = 32;
        if (mutation == "memory_read") move.MemoryAccessSize = 4;
        method.ControlFlowGraph = new([move]); method.Locals = [source, result];
        Assert.That(PackedIntegerOperandRecovery.Run(method), Is.False);
        Assert.That(move.Operands[1], Is.SameAs(source));
    }

    [TestCase(false, 32)] [TestCase(false, 64)] [TestCase(true, 32)] [TestCase(true, 64)]
    [TestCase(true, 64, true)]
    public void IntegerMovesAndFrameStoresReadNativeAggregateBits(bool frame, int width, bool partial = false)
    {
        var t = app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "MovedPair" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        owner.InjectFieldContext("Low", t.SystemInt32Type, FieldAttributes.Public);
        owner.InjectFieldContext("High", t.SystemInt32Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var scalar = width == 32 ? t.SystemUInt32Type : t.SystemUInt64Type;
        var method = owner.InjectMethodContext("Run", scalar, MethodAttributes.Public | MethodAttributes.Static, type);
        var source = new LocalVariable(method.Parameters[0].ParameterName, new Register(null, "X0"), type) { ParameterIndex = 0 };
        var result = new LocalVariable("result", new Register(null, frame ? "stack_-10" : "X1"), scalar);
        var move = new Instruction(0, OpCode.Move, result, source) { Address = 0x1234 };
        if (frame) { var bits = partial ? 32 : width; move.MemoryAccessSize = bits / 8; move.NativeMemoryAccess = new(bits / 8, bits, false, false, false); }
        else move.IntegerMoveWidth = width;
        method.ParameterLocals = [source]; method.Locals = [source, result]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([move, new(1, OpCode.Return, result)]);
        Assert.That(PackedIntegerOperandRecovery.Run(method), Is.EqualTo(!partial));
        if (partial) { Assert.That(move.Operands[1], Is.SameAs(source)); return; }
        Assert.That(PackedIntegerOperandRecovery.Run(method), Is.False);
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
        foreach (var low in new[] { 0, -1, int.MinValue, int.MaxValue, 123 })
        foreach (var high in new[] { 0, -1, int.MinValue, int.MaxValue, 456 })
        {
            var value = Activator.CreateInstance(run.GetParameters()[0].ParameterType)!;
            value.GetType().GetField("Low")!.SetValue(value, low); value.GetType().GetField("High")!.SetValue(value, high);
            var expected = (ulong)(uint)low | (width == 64 ? (ulong)(uint)high << 32 : 0);
            Assert.That(Convert.ToUInt64(run.Invoke(null, [value])), Is.EqualTo(expected));
        }
    }
}
