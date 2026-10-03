using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class DeadStoreSweepTests
{
    [Test]
    public void ReadModifyWriteKeepsLiveInValueAcrossBlocks()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "Liveness", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", app.SystemTypes.SystemInt32Type, MethodAttributes.Static);
        var counter = new LocalVariable("counter", new Register(null, "X10"), app.SystemTypes.SystemInt32Type);
        var initial = new Instruction(-1, OpCode.Move, counter, new Immediate(10));
        var update = new Instruction(-1, OpCode.Subtract, counter, counter, new Immediate(1));
        var cfg = new ISILControlFlowGraph([]);
        var before = new Block { ID = 2, Instructions = [initial] };
        var body = new Block { ID = 3, Instructions = [update, new(-1, OpCode.Return, counter)] };
        before.Instructions.Add(new(-1, OpCode.Jump, body));
        cfg.EntryBlock.Successors.Add(before); before.Predecessors.Add(cfg.EntryBlock);
        before.Successors.Add(body); body.Predecessors.Add(before);
        body.Successors.Add(cfg.ExitBlock); cfg.ExitBlock.Predecessors.Add(body);
        cfg.Blocks.AddRange([before, body]); method.ControlFlowGraph = cfg;
        Assert.That(MatchContext.ReadLocals(update).ToArray(), Is.EqualTo(new[] { counter }));
        DeadStoreSweep.Run(method);
        Assert.That(initial.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(update.OpCode, Is.EqualTo(OpCode.Subtract));
    }
}
