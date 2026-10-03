using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameCopySourceSnapshotTests
{
    private static Register R(string name) => new(null, name);
    private static MethodAnalysisContext Method(List<Instruction> code)
    {
        for (var index = 0; index < code.Count; index++) code[index].Index = index;
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "CopySourceSnapshots",
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        method.ControlFlowGraph = new(code);
        method.DominatorInfo = new(method.ControlFlowGraph);
        return method;
    }

    [TestCase(false)] [TestCase(true)]
    public void CopyReadsThePreAddressValueWhileALaterRealPointerConsumerStillClobbers(bool alias)
    {
        var produced = new Instruction(-1, OpCode.Move, R("stack_-C0"), R("VALUE")) { AggregateStoreSize = 108 };
        var take = new Instruction(-1, OpCode.Move, R(alias ? "X9" : "X1"), new AddressOf(R("stack_-C0"))) { IntegerMoveWidth = 64 };
        var copy = new Instruction(-1, OpCode.CallVoid, new Immediate(0x100), R("X0"), R("X1"), R("X2"));
        var realConsumer = new Instruction(-1, OpCode.CallVoid, new Immediate(0x200), R("X1"));
        var sourceRead = new Instruction(-1, OpCode.Move, R("AFTER"), R("stack_-C0"));
        var code = new List<Instruction> { produced, new(-1, OpCode.Move, R("X0"), new AddressOf(R("stack_-200"))), take };
        if (alias) code.Add(new(-1, OpCode.Move, R("X1"), R("X9")) { IntegerMoveWidth = 64 });
        code.AddRange([new(-1, OpCode.Move, R("X2"), new Immediate(108)), copy, realConsumer, sourceRead, new(-1, OpCode.Return)]);
        var original = code.ToArray(); var method = Method(code);
        Assert.That(FrameStructCopyRecovery.Run(method, a => a == 0x100 ? "memcpy" : null), Is.True);
        var snapshot = method.ControlFlowGraph!.Instructions.Single(i => i.Destination is Register r && r.Name.StartsWith("FRAME_COPY_SOURCE_"));
        var block = method.ControlFlowGraph.Blocks.Single(b => b.Instructions.Contains(take));
        Assert.That(block.Instructions.IndexOf(snapshot), Is.LessThan(block.Instructions.IndexOf(take)));
        SsaForm.Build(method);
        Assert.That(snapshot.Operands[1], Is.EqualTo(produced.Destination), "copy must snapshot the initialized value before address clobber");
        Assert.That(copy.Operands[1], Is.EqualTo(snapshot.Destination));
        Assert.That(sourceRead.Operands[1], Is.Not.EqualTo(produced.Destination), "the later unknown consumer still invalidates the source");
        Assert.That(((AddressOf)take.Operands[1]).Target, Is.Not.EqualTo(produced.Destination),
            "the original take still clobbers; a canonicalized pointer alias can introduce another version afterwards");
        Assert.That(original.All(i => method.ControlFlowGraph.Instructions.Contains(i)), Is.True);
        Assert.That(realConsumer.OpCode, Is.EqualTo(OpCode.CallVoid));
    }

    [TestCase("frame-write")] [TestCase("unrelated-frame-write")] [TestCase("unknown")]
    [TestCase("indirect-write")] [TestCase("ordered-read")] [TestCase("call")]
    public void CannotMoveTheSourceReadAcrossAnyUnprovedMemoryEffect(string interference)
    {
        var produced = new Instruction(-1, OpCode.Move, R("stack_-C0"), R("VALUE")) { AggregateStoreSize = 108 };
        var take = new Instruction(-1, OpCode.Move, R("X1"), new AddressOf(R("stack_-C0")));
        var effect = interference switch
        {
            "frame-write" => new Instruction(-1, OpCode.Move, R("stack_-C0"), R("NEW")) { AggregateStoreSize = 108 },
            "unrelated-frame-write" => new Instruction(-1, OpCode.Move, R("stack_-300"), new Immediate(0)),
            "unknown" => new Instruction(-1, OpCode.NotImplemented, new StringLiteral("unknown native effect")),
            "indirect-write" => new Instruction(-1, OpCode.Move, new MemoryOperand(R("X9")), new Immediate(0)),
            "ordered-read" => new Instruction(-1, OpCode.Move, R("X9"), new MemoryOperand(R("X10")))
                { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, true) },
            _ => new Instruction(-1, OpCode.CallVoid, new Immediate(0x200), R("X1"))
        };
        var copy = new Instruction(-1, OpCode.CallVoid, new Immediate(0x100), R("X0"), R("X1"), new Immediate(108));
        var method = Method([produced, new(-1, OpCode.Move, R("X0"), new AddressOf(R("stack_-200"))), take,
            effect, copy, new(-1, OpCode.CallVoid, new Immediate(0x200), R("X1")),
            new(-1, OpCode.Move, R("AFTER"), R("stack_-C0")), new(-1, OpCode.Return)]);
        FrameStructCopyRecovery.Run(method, a => a == 0x100 ? "memcpy" : null);
        Assert.That(method.ControlFlowGraph!.Instructions.Any(i => i.Destination is Register r && r.Name.StartsWith("FRAME_COPY_SOURCE_")), Is.False);
        Assert.That(method.ControlFlowGraph.Instructions.Contains(effect), Is.True);
    }
}
