using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class NativeTrapTests
{
    [TestCase(0xD4200020U)] [TestCase(0x00000021U)]
    public void TrapKeepsOffsetAndCannotFallThroughToFollowingReturn(uint word)
    {
        var app=TestGameLoader.LoadSimple2019Game(); var t=app.SystemTypes;
        var owner=new InjectedTypeAnalysisContext(app.Assemblies.First(),"Tests","Trap"+Guid.NewGuid().ToString("N"),t.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Run",t.SystemInt32Type,MethodAttributes.Public|MethodAttributes.Static);
        var bytes=BitConverter.GetBytes(word); method.RawBytes=new BinarySlice(bytes);
        var native=Disassembler.Disassemble(bytes,0x8000,new Disassembler.Options(true,true,false)).ToList();
        List<Instruction> body=[];
        new NewArmV8InstructionSet().ConvertInstructionStatement(native[0],native,0,body,[],method);
        var trap=body.Single(); Assert.That(trap.OpCode,Is.EqualTo(OpCode.NativeTrap));
        Assert.That(trap.Address,Is.EqualTo(0x8000)); Assert.That(trap.IsFallThrough,Is.False);
        body.Add(new(1,OpCode.Return,new Immediate(7)));
        method.ControlFlowGraph=new(body); method.AnalysisWarnings=[];
        var block=method.ControlFlowGraph.Blocks.Single(b=>b.Instructions.Contains(trap));
        Assert.That(block.BlockType,Is.EqualTo(BlockType.Interrupt));
        Assert.That(block.Successors,Is.EqualTo(new[]{method.ControlFlowGraph.ExitBlock}));
        var continuation=method.ControlFlowGraph.Blocks.Single(b=>b.Instructions.Any(i=>i.OpCode==OpCode.Return));
        Assert.That(continuation.Predecessors,Is.Empty);
        DeadCodeEliminator.Run(method);
        var harness=new AggregateExecutionHarness(app); harness.Emit(method);
        var cil=harness.Owner.Methods.Single(m=>m.Name=="Run").CilMethodBody!.Instructions;
        Assert.That(cil.Any(i=>i.OpCode==CilOpCodes.Throw),Is.True);
        Assert.That(cil.Where(i=>i.OpCode==CilOpCodes.Ldstr).Any(i=>i.Operand.ToString()!.Contains("0x8000")),Is.True);
        Assert.That(cil.Any(i=>i.OpCode==CilOpCodes.Call),Is.True,"Keep the diagnostic visible; this is a native boundary, not a proven managed exception equivalence.");
    }
}
