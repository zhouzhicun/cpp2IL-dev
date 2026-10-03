using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Pipeline;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FinalControlFlowTests
{
    [TestCase(0, false)]
    [TestCase(1, false)]
    [TestCase(-1, false)]
    [TestCase(1, true)]
    public void FinalReachabilityControlsResultLivenessWithoutSuppressingLiveCalls(int condition, bool alreadyFolded)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "FinalCfg", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static);
        var gp = new LocalVariable("object", new Register(null, "X0"));
        var fp = new LocalVariable("capture", new Register(null, "V0"));
        var call = new Instruction(0, OpCode.Call, new Immediate(0x2000), gp) { Address = 0x1000 };
        var capture = new Instruction(1, OpCode.ReadCallResult, fp, call, new Immediate(0)) { Address = 0x1000 };
        var use = new Instruction(3, OpCode.CallVoid, new Immediate(0x3000), fp) { Address = 0x100C };
        var ret = new Instruction(4, OpCode.Return) { Address = 0x1010 };
        var branch = new Instruction(2, OpCode.ConditionalJump, ret,
            condition < 0 ? new LocalVariable("unknown", new Register(null, "W1")) : new Immediate(condition));
        List<Instruction> instructions = [call, capture, branch, use, ret];
        method.ControlFlowGraph = new(instructions);
        var cfg = method.ControlFlowGraph;
        var useBlock = cfg.FindBlockByInstruction(use)!;
        var branchBlock = cfg.FindBlockByInstruction(branch)!;
        var target = cfg.FindBlockByInstruction(ret)!;
        if (alreadyFolded)
        {
            branch.OpCode = OpCode.Jump;
            branch.SetOperands(target);
            Assert.That(branchBlock.Successors, Does.Contain(useBlock), "Reproduce the stale edge left by late folding");
        }
        var archive = new InstructionEvidenceArchive(instructions);
        archive.BeginStage(cfg, "final-control-flow");
        ConstantBranchFolder.RunPostSsa(method);
        archive.EndStage();
        DeadCodeEliminator.Run(cfg);
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Call), "The original call's effects must always survive");
        Assert.That(capture.OpCode, Is.EqualTo(condition == 1 ? OpCode.Nop : OpCode.ReadCallResult));
        Assert.That(cfg.Blocks.Contains(useBlock), Is.EqualTo(condition != 1));
        Assert.That(archive.Original.Any(i => i.Address == 0x100C && i.Opcode == "CallVoid"), Is.True);
        if (condition == 1)
        {
            Assert.That(archive.Retired.Any(i => i.Before.Address == 0x100C && i.Before.Opcode == "CallVoid"), Is.True);
            Assert.That(use.OpCode, Is.EqualTo(OpCode.CallVoid), "Detached evidence must not be overwritten");
            Assert.That(branchBlock.Successors, Is.EqualTo(new[] { target }));
        }
        foreach (var block in cfg.Blocks)
        {
            Assert.That(block.Successors.All(s => cfg.Blocks.Contains(s) && s.Predecessors.Contains(block)), Is.True);
            Assert.That(block.Predecessors.All(p => cfg.Blocks.Contains(p) && p.Successors.Contains(block)), Is.True);
        }
        var before = cfg.Blocks.ToArray();
        ConstantBranchFolder.RunPostSsa(method);
        Assert.That(cfg.Blocks, Is.EqualTo(before), "The final cleanup must be idempotent");
    }

    [TestCase(false)]
    [TestCase(true)]
    public void UnknownBranchKeepsBothPathsAndReachableLoops(bool includePhi)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "FinalLoop", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", app.SystemTypes.SystemVoidType, MethodAttributes.Public | MethodAttributes.Static);
        var flag = new LocalVariable("flag", new Register(null, "W0"));
        var call = new Instruction(1, OpCode.CallVoid, new Immediate(0x2000));
        var ret = new Instruction(3, OpCode.Return);
        var branch = new Instruction(0, OpCode.ConditionalJump, ret, flag);
        method.ControlFlowGraph = new([branch, call, new(2, OpCode.Jump, branch), ret]);
        var cfg = method.ControlFlowGraph;
        if (includePhi)
        {
            cfg.FindBlockByInstruction(branch)!.Instructions.Insert(0, new(4, OpCode.Phi, flag));
            branch.SetOperand(1, new Immediate(1));
        }
        var blocks = cfg.Blocks.ToArray();
        ConstantBranchFolder.RunPostSsa(method);
        Assert.That(cfg.Blocks, Is.EqualTo(blocks));
        Assert.That(branch.OpCode, Is.EqualTo(OpCode.ConditionalJump));
        Assert.That(cfg.Instructions, Does.Contain(call));
    }
}
