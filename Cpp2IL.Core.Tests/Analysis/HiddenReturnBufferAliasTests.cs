using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

[NonParallelizable]
public class HiddenReturnBufferAliasTests
{
    [TestCase(false, 64, false)] [TestCase(true, 64, false)] [TestCase(false, 32, false)] [TestCase(false, 0, false)]
    [TestCase(false, 64, true)]
    public void SavedBufferAddressWritesTheReturnedValueAcrossBlocks(bool chained, int copyWidth, bool reuseRegister)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var previous = app.InstructionSet;
        try
        {
            app.InstructionSet = new NewArmV8InstructionSet();
            var t = app.SystemTypes;
            var definition = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Result" + Guid.NewGuid().ToString("N"),
                t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            for (var i = 0; i < 6; i++) definition.InjectFieldContext("F" + i, t.SystemInt32Type, FieldAttributes.Public);
            var resultType = new GenericInstanceTypeAnalysisContext(definition, []);
            var method = definition.InjectMethodContext("Run", resultType, MethodAttributes.Static | MethodAttributes.Public, new SzArrayTypeAnalysisContext(t.SystemInt32Type));
            Register R(string name) => new(null, name);
            var copy = new Instruction(0, OpCode.Move, R("X19"), R("X8")) { IntegerMoveWidth = copyWidth };
            var store = new Instruction(4, OpCode.Move, new MemoryOperand(R(chained ? "X20" : "X19"), addend: 12), new Immediate(42))
                { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) };
            var reuse = new Instruction(6, OpCode.Move, R("X8"), new MemoryOperand(R("X0"), addend: 24))
                { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
            var ret = new Instruction(10, OpCode.Return, R("X7"));
            method.ControlFlowGraph = new([
                copy,
                new(1, OpCode.Move, R("X20"), R("X19")) { IntegerMoveWidth = 64 },
                new(2, OpCode.Move, new MemoryOperand(R("X8")), new Immediate(7))
                    { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) },
                new(3, OpCode.Jump, store), store,
                .. reuseRegister ? new[] { reuse,
                    new Instruction(7, OpCode.CheckEqual, R("FLAG"), R("X8"), new Immediate(9)),
                    new Instruction(8, OpCode.ConditionalJump, ret, R("FLAG")),
                    new Instruction(9, OpCode.Move, new MemoryOperand(R("X19")), new Immediate(-1))
                        { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, false, false) },
                } : Array.Empty<Instruction>(), ret,
            ]);
            method.ParameterOperands = [R("X0")]; method.AnalysisWarnings = [];
            method.DominatorInfo = new(method.ControlFlowGraph);
            SsaForm.Build(method); LocalVariables.CreateAll(method);
            var buffer = method.Locals.Single(l => l.Name == "returnBuffer");
            if (copyWidth != 64)
            {
                Assert.That(copy.Operands[1], Is.SameAs(buffer), "a truncated or unproved copy cannot become a fresh complete buffer address");
                Assert.That(((LocalVariable)copy.Operands[0]).Type, Is.Not.TypeOf<ByRefTypeAnalysisContext>());
                return;
            }
            LocalVariables.ResolveTypesAndFields(method);
            Assert.That(((LocalVariable)ret.Operands[0]).Type, Is.Null, "the unused native result register is not the managed struct returned through the hidden buffer");
            Assert.That(store.Operands[0], Is.TypeOf<FieldReference>(), "the saved native address must retain its pointee layout");
            SsaSimplifier.Run(method); SsaForm.Remove(method); CopyCoalescer.Run(method);
            if (reuseRegister) Assert.That(reuse.Destination, Is.Not.SameAs(buffer), "an array length in a later X8 version must not alias return storage");
            ArrayRecovery.Run(method);
            LocalVariables.RemoveUnused(method);
            // The harness maps the native layout to fresh CLR metadata, which has no native
            // size for ABI classification. Observe the same return storage explicitly there.
            foreach (var exit in method.ControlFlowGraph.Instructions.Where(i => i.OpCode == OpCode.Return)) exit.SetOperands(buffer);
            if (!method.Locals.Contains(buffer)) method.Locals.Add(buffer);
            var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!;
            var value = run.Invoke(null, [new int[9]]);
            Assert.That(value!.GetType().GetField("F0")!.GetValue(value), Is.EqualTo(7));
            Assert.That(value.GetType().GetField("F3")!.GetValue(value), Is.EqualTo(42), "the saved address must update the return storage, not a struct copy");
            Assert.That(value.GetType().GetField("F4")!.GetValue(value), Is.EqualTo(0), "later reuse of X8 must not overwrite the hidden return storage");
            Assert.That(value.GetType().GetField("F5")!.GetValue(value), Is.EqualTo(0));
        }
        finally { app.InstructionSet = previous; }
    }
}
