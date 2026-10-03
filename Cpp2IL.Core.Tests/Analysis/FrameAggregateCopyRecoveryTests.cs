using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameAggregateCopyRecoveryTests
{
    private ApplicationAnalysisContext _app=null!;
    [OneTimeSetUp] public void Load()=>_app=TestGameLoader.LoadSimple2019Game();
    private MethodAnalysisContext Method(List<Instruction> instructions)
    {
        var method=new InjectedMethodAnalysisContext(_app.SystemTypes.SystemObjectType,"Copy",_app.SystemTypes.SystemVoidType,MethodAttributes.Static,[]);
        method.ControlFlowGraph=new ISILControlFlowGraph([..instructions,new(999,OpCode.Return)]);return method;
    }
    private static Register Slot(long offset)=>new(null,offset<0?$"stack_-{-offset:X}":$"stack_{offset:X}");
    private static Instruction Move(int id,IOperand to,IOperand from,int width=8)=>new(id,OpCode.Move,to,from)
        {MemoryAccessSize=width,NativeMemoryAccess=new(width,width*8,false,false,false)};
    private static List<Instruction> Copy(int size)
    {
        List<Instruction> result=[new(0,OpCode.Move,Slot(-128),new Register(null,"RESULT")){AggregateStoreSize=size}];
        for(var i=0;i<size;i+=8)result.Add(Move(result.Count,new Register(null,"LANE"+i),Slot(-128+i)));
        for(var i=0;i<size;i+=8)result.Add(Move(result.Count,Slot(-64+i),new Register(null,"LANE"+i)));
        return result;
    }

    [TestCase(20)] [TestCase(28)] [TestCase(36)]
    public void TailFirstLanesCanPopulateFrameAndObjectFromTheSameSnapshot(int size)
    {
        var valueDefinition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "TailValue" + size,
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < size / 4; i++) valueDefinition.InjectFieldContext("Part" + i, _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
        var valueType = new GenericInstanceTypeAnalysisContext(valueDefinition, []);
        var holderDefinition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "TailHolder" + size,
            _app.SystemTypes.SystemObjectType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        holderDefinition.InjectFieldContext("Value", valueType, FieldAttributes.Public);
        var holderType = new GenericInstanceTypeAnalysisContext(holderDefinition, []);
        var fieldOffset = GenericInstanceFieldLayout.Layout(holderType, 8).Single().Offset;
        var pointer = new Register(null, "POINTER"); var input = new Register(null, "RESULT");
        List<Instruction> instructions = [new(0, OpCode.Move, Slot(-128), input) { AggregateStoreSize = size }];
        var offsets = new[] { size - 4 }.Concat(Enumerable.Range(0, (size - 4) / 8).Select(n => n * 8)).ToArray();
        foreach (var offset in offsets) instructions.Add(Move(instructions.Count, new Register(null, "LANE" + offset), Slot(-128 + offset), offset == size - 4 ? 4 : 8));
        foreach (var offset in offsets) instructions.Add(Move(instructions.Count, Slot(-256 + offset), new Register(null, "LANE" + offset), offset == size - 4 ? 4 : 8));
        foreach (var offset in offsets) instructions.Add(Move(instructions.Count, new MemoryOperand(pointer, addend: fieldOffset + offset), new Register(null, "LANE" + offset), offset == size - 4 ? 4 : 8));
        instructions.Add(new(999, OpCode.Return));
        var method = holderDefinition.InjectMethodContext("CopyBoth", _app.SystemTypes.SystemVoidType,
            MethodAttributes.Public | MethodAttributes.Static, holderType, valueType);
        method.ControlFlowGraph = new(instructions); method.ParameterOperands = [pointer, input];
        Assert.That(FrameAggregateCopyRecovery.Run(method), Is.True);
        var copies = method.ControlFlowGraph.Instructions.Where(i => i.AggregateStoreSize == size).ToArray();
        Assert.That(copies.Length, Is.EqualTo(3));
        Assert.That(copies[2].Operands[1], Is.EqualTo(Slot(-128)), "Tail-first read must not shift the whole-value source");
        method.DominatorInfo = new(method.ControlFlowGraph); SsaForm.Build(method); LocalVariables.CreateAll(method);
        LocalVariables.ResolveTypesAndFields(method); SsaForm.Remove(method); CopyCoalescer.Run(method);
        Simplifier.Simplify(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("CopyBoth")!;
        var holderClr = run.GetParameters()[0].ParameterType; var valueClr = run.GetParameters()[1].ParameterType;
        var random = new Random(size);
        for (var n = 0; n < 500; n++)
        {
            var values = Enumerable.Range(0, size / 4).Select(_ => (object)(int)random.NextInt64(int.MinValue, (long)int.MaxValue + 1)).ToArray();
            var at = 0; var value = AggregateExecutionHarness.Make(valueClr, values, ref at); var holder = Activator.CreateInstance(holderClr)!;
            run.Invoke(null, [holder, value]);
            Assert.That(AggregateExecutionHarness.Flatten(holderClr.GetField("Value")!.GetValue(holder)!), Is.EqualTo(values));
        }
    }
    [TestCase(8,false)] [TestCase(16,false)] [TestCase(24,false)] [TestCase(32,false)] [TestCase(40,false)] [TestCase(16,true)] [TestCase(32,true)] [TestCase(40,true)]
    public void AllNativeBytesBecomeOneIndependentValueCopy(int size,bool simd)
    {
        var instructions=Copy(size);
        if(simd)foreach(var instruction in instructions.Skip(1))instruction.NativeMemoryAccess=null; // Q transfers retain lane width without pretending to be scalar
        var method=Method(instructions);
        Assert.That(FrameAggregateCopyRecovery.Run(method),Is.True);
        var store=instructions[^1];Assert.That(store.AggregateStoreSize,Is.EqualTo(size));
        Assert.That(store.MemoryAccessSize,Is.Zero);Assert.That(store.NativeMemoryAccess,Is.Null);
        Assert.That(store.Operands[0],Is.EqualTo(Slot(-64)));Assert.That(store.Operands[1],Is.EqualTo(Slot(-128)));
        Assert.That(instructions.Skip(1+size/8).SkipLast(1).All(i=>i.OpCode==OpCode.Nop),Is.True);
        Assert.That(FrameAggregateCopyRecovery.Run(method),Is.False);
    }
    [TestCase(24)] [TestCase(32)] [TestCase(40)]
    [TestCase(8)] [TestCase(16)]
    public void ExecutedIlPreservesAllCopiedBytesAfterTheSourceIsMutated(int size)
    {
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","CopiedValue"+size,_app.SystemTypes.SystemValueTypeType,TypeAttributes.Public|TypeAttributes.SequentialLayout);
        for(var i=0;i<size/8;i++)owner.InjectFieldContext("Part"+i,_app.SystemTypes.SystemInt64Type,FieldAttributes.Public);
        var type=new GenericInstanceTypeAnalysisContext(owner,[]);
        var method=owner.InjectMethodContext("Flow",type,MethodAttributes.Static,type);
        var instructions=Copy(size);instructions.Add(new(90,OpCode.Return,Slot(-64)));
        method.ControlFlowGraph=new ISILControlFlowGraph(instructions);method.ParameterOperands=[new Register(null,"RESULT")];
        Assert.That(FrameAggregateCopyRecovery.Run(method),Is.True);
        method.DominatorInfo=new DominatorInfo(method.ControlFlowGraph);SsaForm.Build(method);LocalVariables.CreateAll(method);
        LocalVariables.ResolveTypesAndFields(method);
        var source=(LocalVariable)instructions[0].Operands[0];
        var block=method.ControlFlowGraph.Blocks.Single(b=>b.Instructions.Contains(instructions[^1]));
        block.Instructions.Insert(block.Instructions.Count-1,new(91,OpCode.Move,new FieldReference(GenericInstanceFieldLayout.Layout(type,8).First().Field,source,0),new Immediate(7)));
        SsaForm.Remove(method);CopyCoalescer.Run(method);Simplifier.Simplify(method);DeadCodeEliminator.Run(method);LocalVariables.RemoveUnused(method);
        var run=new AggregateExecutionHarness(_app).Emit(method).GetMethod("Flow")!;var argumentType=run.GetParameters()[0].ParameterType;
        var random=new Random(256);
        for(var trial=0;trial<3000;trial++)
        {
            object[] values=Enumerable.Range(0,size/8).Select(_=>(object)random.NextInt64(long.MinValue,long.MaxValue)).ToArray();var at=0;
            var input=AggregateExecutionHarness.Make(argumentType,values,ref at);
            var actual=run.Invoke(null,[input])!;
            Assert.That(AggregateExecutionHarness.Flatten(actual),Is.EqualTo(values));
            Assert.That(AggregateExecutionHarness.Flatten(input),Is.EqualTo(values));
        }
    }
    [TestCase("partial")] [TestCase("source_write")] [TestCase("dest_read")] [TestCase("dest_write")]
    [TestCase("unknown_width")] [TestCase("ordered")] [TestCase("overlap")] [TestCase("escape")]
    [TestCase("call")] [TestCase("lane_overwrite")] [TestCase("overlapping_pieces")]
    [TestCase("unknown_frame_read")] [TestCase("unknown_frame_write")]
    public void InterferenceAndIncompleteByteCoveragePreserveEveryStore(string kind)
    {
        var instructions=Copy(24);
        switch(kind)
        {
            case "partial":instructions.RemoveAt(instructions.Count-1);break;
            case "source_write":instructions.Insert(4,Move(20,Slot(-120),new Immediate(3)));break;
            case "dest_read":instructions.Insert(5,Move(20,new Register(null,"X2"),Slot(-64)));break;
            case "dest_write":instructions.Insert(5,Move(20,Slot(-56),new Immediate(3)));break;
            case "unknown_width":instructions[1].MemoryAccessSize=0;break;
            case "ordered":instructions[1].NativeMemoryAccess=new(8,64,false,false,true);break;
            case "overlap":instructions[4].SetOperand(0,Slot(-120));break;
            case "escape":instructions.Insert(4,new(20,OpCode.Move,new Register(null,"PTR"),new AddressOf(Slot(-128))));break;
            case "call":instructions.Insert(4,new(20,OpCode.CallVoid,new Immediate(123)));break;
            case "lane_overwrite":instructions.Insert(4,new(20,OpCode.Move,new Register(null,"LANE0"),new Immediate(7)));break;
            case "overlapping_pieces":instructions[5].SetOperands(Slot(-64),new Register(null,"LANE0"));break;
            case "unknown_frame_read":instructions.Insert(5,new(20,OpCode.Move,new Register(null,"UNKNOWN"),Slot(-72)));break;
            case "unknown_frame_write":instructions.Insert(5,new(20,OpCode.Move,Slot(-72),new Immediate(0)));break;
        }
        var stores=instructions.Where(i=>i.OpCode==OpCode.Move).Select(i=>(i,i.ToString())).ToArray();
        Assert.That(FrameAggregateCopyRecovery.Run(Method(instructions)),Is.False);
        foreach(var (instruction,text) in stores)Assert.That(instruction.ToString(),Is.EqualTo(text));
    }

    [TestCase(24)] [TestCase(32)] [TestCase(40)]
    public void WholeStoreVersionsEveryInteriorSlotButKeepsAdjacentStorage(int size)
    {
        var offsets = new[] { -72L, -64L, -56L, -64L + size - 1, -64L + size };
        var old = offsets.Select((offset, i) => new Instruction(i, OpCode.Move, Slot(offset), new Immediate(0))).ToList();
        var store = new Instruction(10, OpCode.Move, Slot(-64), new Register(null, "RESULT")) { AggregateStoreSize = size };
        var reads = offsets.Select((offset, i) => new Instruction(20 + i, OpCode.Move, new Register(null, "READ" + i), Slot(offset))).ToList();
        var method = Method([.. old, store, .. reads]);
        SsaForm.Build(method.ControlFlowGraph!, new DominatorInfo(method.ControlFlowGraph!));
        for (var i = 0; i < offsets.Length; i++)
            Assert.That(reads[i].Operands[1], offsets[i] >= -64 && offsets[i] < -64 + size
                ? Is.Not.EqualTo(old[i].Operands[0]) : Is.EqualTo(old[i].Operands[0]), "offset " + offsets[i]);
    }

    [TestCase(4, false)] [TestCase(8, true)] [TestCase(16, true)]
    public void WholeStoreAlsoInvalidatesEarlierWideAccessesThatOverlapItsFirstByte(int width, bool overlaps)
    {
        var old = Move(0, Slot(-68), new Immediate(0), width);
        var whole = new Instruction(1, OpCode.Move, Slot(-64), new Register(null, "RESULT")) { AggregateStoreSize = 24 };
        var read = Move(2, new Register(null, "READ"), Slot(-68), width);
        var method = Method([old, whole, read]);
        SsaForm.Build(method.ControlFlowGraph!, new DominatorInfo(method.ControlFlowGraph!));
        Assert.That(read.Operands[1], overlaps ? Is.Not.EqualTo(old.Destination) : Is.EqualTo(old.Destination));
    }

    [TestCase(24)] [TestCase(32)] [TestCase(40)]
    public void ExecutedIlReadsCopiedFieldsInsteadOfEarlierScalarZeros(int size)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "FieldValue" + size,
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < size / 8; i++) owner.InjectFieldContext("Part" + i, _app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(owner, []);
        var method = owner.InjectMethodContext("ReadField", _app.SystemTypes.SystemInt64Type, MethodAttributes.Static, type);
        var offset = -64 + size - 8;
        var instructions = Copy(size);
        instructions.Insert(0, Move(-1, Slot(offset), new Immediate(0)));
        var loaded = new Register(null, "LOADED"); var result = new Register(null, "OUTPUT"); var condition = new Register(null, "TEST");
        var exit = new Instruction(110, OpCode.Return, result);
        instructions.AddRange([
            Move(100, loaded, Slot(offset)),
            new(101, OpCode.Move, result, new Immediate(0)),
            new(102, OpCode.CheckEqual, condition, loaded, new Immediate(0)) { IntegerComparisonWidth = 64 },
            new(103, OpCode.ConditionalJump, exit, condition),
            new(104, OpCode.Move, result, loaded), exit
        ]);
        method.ControlFlowGraph = new ISILControlFlowGraph(instructions); method.ParameterOperands = [new Register(null, "RESULT")];
        Assert.That(FrameAggregateCopyRecovery.Run(method), Is.True);
        method.DominatorInfo = new DominatorInfo(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method);
        PhiEdgeConstantRecovery.Run(method); LocalVariables.ResolveTypesAndFields(method);
        SsaForm.Remove(method); CopyCoalescer.Run(method); Simplifier.Simplify(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("ReadField")!;
        var random = new Random(258);
        for (var trial = 0; trial < 3000; trial++)
        {
            object[] values = Enumerable.Range(0, size / 8).Select(_ => (object)(trial % 5 == 0 ? 0L : random.NextInt64(long.MinValue, long.MaxValue))).ToArray();
            var at = 0; var input = AggregateExecutionHarness.Make(run.GetParameters()[0].ParameterType, values, ref at);
            Assert.That(run.Invoke(null, [input]), Is.EqualTo(values[^1]));
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void InteriorDefinitionsParticipateInBranchAndLoopPhis(bool loop)
    {
        var slot = Slot(-48);
        var initialize = new Instruction(0, OpCode.Move, slot, new Immediate(0));
        var read = new Instruction(4, OpCode.Move, new Register(null, "READ"), slot);
        var guard = new Block { Instructions = [initialize] };
        var body = new Block { Instructions = [new(3, OpCode.Move, Slot(-64), new Register(null, "RESULT")) { AggregateStoreSize = 24 }] };
        var join = new Block { Instructions = [read] };
        var cfg = new ISILControlFlowGraph([]);
        cfg.EntryBlock.Successors.Clear(); cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks = [cfg.EntryBlock, guard, body, join, cfg.ExitBlock];
        for (var i = 0; i < cfg.Blocks.Count; i++) cfg.Blocks[i].ID = i;
        void Link(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }
        Link(cfg.EntryBlock, guard); Link(guard, join); Link(body, join); Link(join, cfg.ExitBlock);
        if (loop)
        {
            Link(join, body); guard.Instructions.Add(new(1, OpCode.Jump, join));
            join.Instructions.Add(new(5, OpCode.ConditionalJump, body, new Register(null, "CONTINUE")));
        }
        else
        {
            Link(guard, body); guard.Instructions.Add(new(1, OpCode.ConditionalJump, body, new Register(null, "CHOOSE")));
            join.Instructions.Add(new(5, OpCode.Return, read.Operands[0]));
        }
        body.Instructions.Add(new(6, OpCode.Jump, join));
        SsaForm.Build(cfg, new DominatorInfo(cfg));
        var phi = join.Instructions.Single(i => i.OpCode == OpCode.Phi && i.Destination is Register r && r.Number == slot.Number);
        Assert.That(read.Operands[1], Is.EqualTo(phi.Destination));
        Assert.That(phi.Operands[1 + join.Predecessors.IndexOf(guard)], Is.EqualTo(initialize.Destination));
        Assert.That(phi.Operands[1 + join.Predecessors.IndexOf(body)], Is.Not.EqualTo(initialize.Destination));
    }

    private static List<Instruction> IndirectCopy(int size)
    {
        var instructions = Copy(size);
        for (var i = 0; i < size / 8; i++)
            instructions[1 + size / 8 + i].SetOperand(0, new MemoryOperand(new Register(null, "POINTER"), new Register(null, "INDEX"), 32 + i * 8, 8));
        return instructions;
    }

    [TestCase(false, 2)] [TestCase(false, 4)] [TestCase(true, 2)] [TestCase(true, 4)]
    public void OrdinaryReadsBeforeTheFirstStoreRetainTheirPositionAndResult(bool indirect, int position)
    {
        var instructions = indirect ? IndirectCopy(24) : Copy(24);
        var load = Move(80, new Register(null, "OBSERVED"), new MemoryOperand(new Register(null, "POINTER")));
        instructions.Insert(position, load);
        var before = load.ToString();var previous = instructions[position - 1];var following = instructions[position + 1];
        var method = Method(instructions);
        Assert.That(FrameAggregateCopyRecovery.Run(method), Is.True);
        var emitted = method.ControlFlowGraph!.Instructions.ToList();var at = emitted.IndexOf(load);
        Assert.That(load.ToString(), Is.EqualTo(before));
        Assert.That(emitted[at - 1], Is.SameAs(previous));Assert.That(emitted[at + 1], Is.SameAs(following));
        Assert.That(instructions[^1].AggregateStoreSize, Is.EqualTo(24));
    }

    [TestCase("after_store")] [TestCase("lane_overwrite")] [TestCase("frame_destination")]
    [TestCase("ordered")] [TestCase("unknown_width")] [TestCase("conflicting_width")]
    public void InterleavedReadsMustNotObservePartialCopiesOrDestroyTheCapturedValue(string kind)
    {
        var instructions = Copy(24);
        var load = Move(80, new Register(null, "OBSERVED"), new MemoryOperand(new Register(null, "POINTER")));
        switch (kind)
        {
            case "lane_overwrite":load.SetOperand(0, new Register(null, "LANE0"));break;
            case "frame_destination":load.SetOperand(0, Slot(-56));break;
            case "ordered":load.NativeMemoryAccess = new(8, 64, false, false, true);break;
            case "unknown_width":load.MemoryAccessSize = 0;break;
            case "conflicting_width":load.NativeMemoryAccess = new(4, 32, false, false, false);break;
        }
        instructions.Insert(kind == "after_store" ? 5 : 4, load);
        var before = instructions.Select(i => i.ToString()).ToArray();
        Assert.That(FrameAggregateCopyRecovery.Run(Method(instructions)), Is.False);
        Assert.That(instructions.Select(i => i.ToString()), Is.EqualTo(before));
    }

    [TestCase(24)] [TestCase(32)] [TestCase(40)]
    public void CapturedBytesBecomeOneIndirectValueStoreAfterAddressArithmetic(int size)
    {
        var instructions = IndirectCopy(size);
        instructions.Insert(1 + size / 8, new(80, OpCode.Add, new Register(null, "POINTER"), new Register(null, "BASE"), new Immediate(16)));
        var store = instructions[^1];
        Assert.That(FrameAggregateCopyRecovery.Run(Method(instructions)), Is.True);
        Assert.That(store.AggregateStoreSize, Is.EqualTo(size));
        Assert.That(store.Operands[0], Is.EqualTo(new MemoryOperand(new Register(null, "POINTER"), new Register(null, "INDEX"), 32, 8)));
        Assert.That(store.Operands[1], Is.EqualTo(Slot(-128)));
        Assert.That(FrameAggregateCopyRecovery.Run(Method(instructions)), Is.False);
    }

    [TestCase("uncaptured")] [TestCase("reread")] [TestCase("pointer_write")] [TestCase("index_write")]
    [TestCase("memory_read")] [TestCase("other_store")] [TestCase("different_base")] [TestCase("width")]
    [TestCase("partial")] [TestCase("ordered")]
    public void IndirectCopyKeepsEveryStoreWhenSnapshotOrAddressStabilityIsMissing(string kind)
    {
        var instructions = IndirectCopy(24);
        switch (kind)
        {
            case "uncaptured":var delayed = instructions[3];instructions.RemoveAt(3);instructions.Insert(5, delayed);break;
            case "reread":instructions.Insert(5, Move(90, new Register(null, "LANE0"), Slot(-128)));break;
            case "pointer_write":instructions.Insert(5, new(90, OpCode.Move, new Register(null, "POINTER"), new Register(null, "OTHER")));break;
            case "index_write":instructions.Insert(5, new(90, OpCode.Move, new Register(null, "INDEX"), new Immediate(9)));break;
            case "memory_read":instructions.Insert(5, Move(90, new Register(null, "OBSERVED"), new MemoryOperand(new Register(null, "OTHER"))));break;
            case "other_store":instructions.Insert(5, Move(90, new MemoryOperand(new Register(null, "OTHER")), new Immediate(9)));break;
            case "different_base":instructions[5].SetOperand(0, new MemoryOperand(new Register(null, "OTHER"), new Register(null, "INDEX"), 40, 8));break;
            case "width":instructions[5].MemoryAccessSize = 4;break;
            case "partial":instructions.RemoveAt(6);break;
            case "ordered":instructions[5].NativeMemoryAccess = new(8, 64, false, false, true);break;
        }
        var stores = instructions.Where(i => i.Operands.Count > 0 && i.Operands[0] is MemoryOperand).Select(i => (i, text: i.ToString())).ToArray();
        Assert.That(FrameAggregateCopyRecovery.Run(Method(instructions)), Is.False);
        foreach (var (store, text) in stores) Assert.That(store.ToString(), Is.EqualTo(text));
    }
}
