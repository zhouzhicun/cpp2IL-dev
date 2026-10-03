using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameStructArgumentRecoveryTests
{
    [TestCase(false)]
    [TestCase(true)]
    public void ReconstructsEveryFieldAtCallTimeAndRejectsPartialCoverage(bool omitLast)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var matrix = app.AllTypes.First(t => t.FullName == "UnityEngine.Matrix4x4");
        var fields = GenericInstanceFieldLayout.Layout(matrix, app.Binary.PointerSizeBytes).ToList();
        Assert.That(fields.Count, Is.EqualTo(16));
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "FrameArgs", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Caller", app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        var callee = owner.InjectMethodContext("Consume", app.SystemTypes.SystemVoidType, MethodAttributes.Static, matrix);
        var oldSlot = new LocalVariable("old", new Register(null, "stack_-100"), app.SystemTypes.SystemObjectType);
        var pointer = new LocalVariable("pointer", new Register(null, "X1"));
        var instructions = new List<Instruction> { new(0, OpCode.Move, pointer, new AddressOf(oldSlot)) };
        var values = new Dictionary<string, IOperand>();
        foreach (var field in fields.Take(omitLast ? 15 : 16))
        {
            var stored = new LocalVariable("field", new Register(null, $"stack_-{0x100 - field.Offset:X}", 1), field.Type);
            var value = new FloatLiteral((float)field.Offset + 0.5f);
            values[field.Field.Name] = stored;
            instructions.Add(new(instructions.Count, OpCode.Move, stored, value) { MemoryAccessSize = 4 });
        }
        var call = new Instruction(100, OpCode.CallVoid, callee, pointer);
        instructions.Add(call); instructions.Add(new(101, OpCode.Return));
        method.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        Assert.That(FrameStructArgumentRecovery.Run(method), Is.EqualTo(!omitLast));
        if (omitLast) { Assert.That(call.Operands[1], Is.SameAs(pointer)); return; }
        var aggregate = (LocalVariable)call.Operands[1];
        Assert.That(aggregate.Type, Is.SameAs(matrix));
        var stores = method.ControlFlowGraph.Instructions.Where(i => i.Operands.Count == 2 && i.Operands[0] is FieldReference).ToList();
        Assert.That(stores.Count, Is.EqualTo(16));
        foreach (var store in stores)
            Assert.That(store.Operands[1], Is.EqualTo(values[((FieldReference)store.Operands[0]).Field.Name]));
        Assert.That(FrameStructArgumentRecovery.Run(method), Is.False);
    }
}
