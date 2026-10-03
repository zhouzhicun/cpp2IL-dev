using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class SsaPathDependentBoxRecoveryTests
{
    [TestCase(false, false)]
    [TestCase(true, false)]
    [TestCase(false, true)]
    [TestCase(true, true)]
    [TestCase(false, false, true)]
    [TestCase(false, true, true)]
    public void PairsEachClassWithItsOwnIncomingValueAndDoesNotCrossSideEffects(bool sideEffect, bool indirect, bool addressedPhi = false)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "PhiBox", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", app.SystemTypes.SystemObjectType, MethodAttributes.Static);
        LocalVariable Local(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
        var a = Local(addressedPhi ? "stack_-30_v1" : "integer", app.SystemTypes.SystemInt32Type);
        var b = Local(addressedPhi ? "stack_-30_v2" : "floating", app.SystemTypes.SystemDoubleType);
        var klass = Local("klass"); var pointer = Local("pointer", new ByRefTypeAnalysisContext(app.SystemTypes.SystemInt32Type));
        var result = Local("result", app.SystemTypes.SystemObjectType);
        var left = new Instruction(3, OpCode.Move, a, new Immediate(42));
        var right = new Instruction(1, OpCode.Move, b, new DoubleLiteral(1.5));
        var join = new Instruction(5, OpCode.Nop);
        var loadedClass = Local("loadedClass");
        var call = new Instruction(7, OpCode.Call, new StringLiteral("il2cpp_vm_object_box"), result, indirect ? loadedClass : klass, pointer);
        var instructions = new List<Instruction> { new(0, OpCode.ConditionalJump, left, Local("condition")), right,
            new(2, OpCode.Jump, join), left, new(4, OpCode.Jump, join), join };
        if (indirect) instructions.Add(new(6, OpCode.Move, loadedClass, new MemoryOperand(klass)));
        if (sideEffect) instructions.Add(new(6, OpCode.CallVoid, new Immediate(0x100)));
        instructions.Add(call); instructions.Add(new(8, OpCode.Return, result));
        var cfg = method.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        var merge = cfg.Blocks.Single(block => block.Instructions.Contains(join));
        var incoming = merge.Predecessors.Select(p => p.Instructions.Contains(left) ? a : b).ToList();
        merge.Instructions.Insert(0, new Instruction(-1, OpCode.Phi, [klass, .. incoming.Select(v => indirect ? (IOperand)new Immediate(ReferenceEquals(v, a) ? 0x100 : 0x200) : v.Type!)]));
        if (addressedPhi)
        {
            var cell = Local("stack_-30_v3", a.Type);
            merge.Instructions.Insert(1, new Instruction(-1, OpCode.Phi, [cell, ..incoming]));
            call.SetOperand(3, new AddressOf(cell));
        }
        else merge.Instructions.Insert(1, new Instruction(-1, OpCode.Phi, [pointer, .. incoming.Select(v => (IOperand)new AddressOf(v))]));
        // The scalar producer must stay visible, as a call result rather than a literal-only test fixture.
        left.OpCode = OpCode.Call; left.SetOperands(new StringLiteral("produceInt"), a);
        right.OpCode = OpCode.Call; right.SetOperands(new StringLiteral("produceDouble"), b);
        Assert.That(SsaPathDependentBoxRecovery.Run(method, address => address == 0x100 ? a.Type : address == 0x200 ? b.Type : null), Is.EqualTo(!sideEffect));
        if (sideEffect) { Assert.That(call.OpCode, Is.EqualTo(OpCode.Call)); return; }
        var boxes = cfg.Instructions.Where(i => i.OpCode == OpCode.Box).ToList();
        Assert.That(boxes.Count, Is.EqualTo(2));
        foreach (var box in boxes)
            Assert.That(((TypeAnalysisContext)box.Operands[1]).FullName, Is.EqualTo(((LocalVariable)box.Operands[2]).Type!.FullName));
        Assert.That(call.OpCode, Is.EqualTo(OpCode.Move));
        Assert.That(SsaPathDependentBoxRecovery.Run(method, address => address == 0x100 ? a.Type : address == 0x200 ? b.Type : null), Is.False);
    }
}
