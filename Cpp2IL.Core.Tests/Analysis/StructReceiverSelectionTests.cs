using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using LibCpp2IL;

namespace Cpp2IL.Core.Tests.Analysis;

public class StructReceiverSelectionTests
{
    [TestCase(false, false)] [TestCase(true, false)] [TestCase(false, true)] [TestCase(true, true)]
    public void ReceiverAndInteriorAddressSelectTheActualField(bool write, bool byRefParameter)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var definition = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Pair" + Guid.NewGuid().ToString("N"),
            t.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        definition.InjectFieldContext("First", t.SystemInt32Type, FieldAttributes.Public);
        definition.InjectFieldContext("Second", t.SystemInt32Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(definition, []);
        TypeAnalysisContext[] parameters = byRefParameter ? [new ByRefTypeAnalysisContext(type), t.SystemInt32Type, t.SystemInt32Type]
            : [t.SystemInt32Type, t.SystemInt32Type];
        var method = new InjectedMethodAnalysisContext(type, "Run", write ? t.SystemVoidType : t.SystemInt32Type,
            MethodAttributes.Public | (byRefParameter ? MethodAttributes.Static : 0), parameters);
        method.ParameterOperands = [new Register(null, "X0"), new Register(null, "X1"), new Register(null, "X2")];
        method.AnalysisWarnings = [];
        // CMP W1,#1; B.EQ interior; B join; ADD X0,X0,#4; LDR W0/[STR W2],[X0]; RET.
        uint[] words = [0x7100043F, 0x54000040, 0x14000002, 0x91001000, write ? 0xB9000002u : 0xB9400000u, 0xD65F03C0];
        var bytes = words.SelectMany(BitConverter.GetBytes).ToArray();
        method.RawBytes = new BinarySlice(bytes);
        var native = Disassembler.Disassemble(bytes, method.UnderlyingPointer).ToList();
        Assert.That(native[3].Mnemonic, Is.EqualTo(Arm64Mnemonic.ADD));
        var body = new List<Instruction>();
        for (var i = 0; i < native.Count; i++) new NewArmV8InstructionSet().ConvertInstructionStatement(native[i], native, i, body, [], method);
        foreach (var branch in body.Where(i => i.OpCode is OpCode.Jump or OpCode.ConditionalJump && i.Operands[0] is Immediate).ToArray())
            branch.SetOperand(0, body.First(i => i.Address == ((Immediate)branch.Operands[0]).UnsignedValue));
        for (var i = 0; i < body.Count; i++) body[i].Index = i;
        method.ControlFlowGraph = new ISILControlFlowGraph(body); method.DominatorInfo = new(method.ControlFlowGraph);
        SsaForm.Build(method); LocalVariables.CreateAll(method);
        Assert.That(PhiMemoryLoadRecovery.Run(method), Is.True,
            string.Join("\n", method.ControlFlowGraph.Blocks.Select(b => $"b{b.ID} <- {string.Join(',', b.Predecessors.Select(p => p.ID))}\n{string.Join('\n', b.Instructions)}")));
        for (var i = 0; i < 3; i++)
        {
            AddressOffsetFolding.Run(method); LocalVariables.ResolveTypesAndFields(method);
            SsaSimplifier.Run(method); DeadCodeEliminator.Run(method);
        }
        SsaForm.Remove(method); CopyCoalescer.Run(method); Simplifier.Simplify(method); DeadCodeEliminator.Run(method); LocalVariables.RemoveUnused(method);
        var emitted = new AggregateExecutionHarness(app).Emit(method); var run = emitted.GetMethod("Run")!;
        var record = byRefParameter ? run.GetParameters()[0].ParameterType.GetElementType()! : emitted;
        foreach (var index in new[] { 0, 1 })
        foreach (var value in new[] { int.MinValue, -733, 0, int.MaxValue })
        {
            var receiver = Activator.CreateInstance(record)!;
            record.GetField("First")!.SetValue(receiver, -911); record.GetField("Second")!.SetValue(receiver, 737);
            object?[] args = byRefParameter ? [receiver, index, value] : [index, value];
            var result = run.Invoke(byRefParameter ? null : receiver, args);
            if (byRefParameter) receiver = args[0]!;
            if (!write) Assert.That(result, Is.EqualTo(index == 0 ? -911 : 737));
            Assert.That(record.GetField("First")!.GetValue(receiver), Is.EqualTo(write && index == 0 ? value : -911));
            Assert.That(record.GetField("Second")!.GetValue(receiver), Is.EqualTo(write && index == 1 ? value : 737));
        }
    }
}
