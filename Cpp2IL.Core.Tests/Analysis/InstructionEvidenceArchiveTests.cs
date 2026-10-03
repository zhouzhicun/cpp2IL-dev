using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using System.Text.Json;
using Cpp2IL.Core.Analysis.Pipeline;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class InstructionEvidenceArchiveTests
{
    [MethodImpl(MethodImplOptions.NoInlining)]
    private static (MethodAnalysisContext Method, WeakReference Archive, WeakReference Instruction, WeakReference Local) ReleasedGraph()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Released", app.SystemTypes.SystemInt32Type,
            MethodAttributes.Public | MethodAttributes.Static, [app.SystemTypes.SystemInt32Type]);
        var local = new LocalVariable("input", new Register(null, "X0"), app.SystemTypes.SystemInt32Type) { ParameterIndex = 0 };
        var instruction = new Instruction(0, OpCode.Return, local) { Address = 0x1234 };
        var archive = new InstructionEvidenceArchive([instruction], [1, 2, 3, 4]);
        method.ConvertedIsil = [instruction]; method.ControlFlowGraph = new([instruction]);
        method.DominatorInfo = new DominatorInfo(method.ControlFlowGraph);
        method.Locals = [local]; method.ParameterLocals = [local]; method.ParameterOperands = [local];
        method.InstructionEvidence = archive;
        method.AnalysisWarnings.Add("retained diagnostic");
        method.PutExtraData("emitted-binding", "retained");
        // Exercise the real emitter: its per-thread diagnostic context must not keep the
        // final instruction and archive alive after the method has been completed.
        method.AnalysisWarnings.Clear();
        var emitted = new AggregateExecutionHarness(app).Emit(method);
        Assert.That(emitted.GetMethod("Released")!.Invoke(null, [7]), Is.EqualTo(7));
        method.AnalysisWarnings.Add("retained diagnostic");
        var references = (method, new WeakReference(archive), new WeakReference(instruction), new WeakReference(local));
        method.ReleaseAnalysisData();
        return references;
    }

    [Test]
    public void CompletedMethodDoesNotRetainItsEvidenceGraphOrLocals()
    {
        var (method, archive, instruction, local) = ReleasedGraph();
        GC.Collect(); GC.WaitForPendingFinalizers(); GC.Collect();
        Assert.That(archive.IsAlive, Is.False, "The method must not root every retired instruction through its archive");
        Assert.That(instruction.IsAlive, Is.False);
        Assert.That(local.IsAlive, Is.False);
        Assert.That(method.ConvertedIsil, Is.Null); Assert.That(method.ControlFlowGraph, Is.Null);
        Assert.That(method.DominatorInfo, Is.Null); Assert.That(method.InstructionEvidence, Is.Null);
        Assert.That(method.Locals, Is.Empty); Assert.That(method.ParameterLocals, Is.Empty); Assert.That(method.ParameterOperands, Is.Empty);
        Assert.That(method.Parameters, Has.Count.EqualTo(1));
        Assert.That(method.ReturnType.FullName, Is.EqualTo("System.Int32"));
        Assert.That(method.AnalysisWarnings, Is.EqualTo(new[] { "retained diagnostic" }));
        Assert.That(method.GetExtraData<string>("emitted-binding"), Is.EqualTo("retained"));
        method.ReleaseAnalysisData(); // repeated cleanup is harmless
        GC.KeepAlive(method);
    }

    [Test]
    public void ReleasingMethodOwnershipDoesNotMutateAnExplicitlyRetainedArchive()
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var method = new InjectedMethodAnalysisContext(app.SystemTypes.SystemObjectType, "Archived", app.SystemTypes.SystemVoidType, MethodAttributes.Static, []);
        var instruction = new Instruction(0, OpCode.Return) { Address = 0x4321 };
        var archive = new InstructionEvidenceArchive([instruction], [1, 2, 3, 4]);
        method.InstructionEvidence = archive; method.ConvertedIsil = [instruction]; method.ControlFlowGraph = new([instruction]);
        var report = new InstructionEvidenceArchive.ArchiveReport("Archived", "0x4321", archive.NativeBytesHex, archive.Original,
            archive.Introduced, archive.Retired, archive.Recognitions, [archive.Snapshot(instruction)]);
        var saved = JsonSerializer.Serialize(report, InstructionEvidenceJsonContext.Default.ArchiveReport);
        method.ReleaseAnalysisData();
        Assert.That(JsonSerializer.Serialize(report, InstructionEvidenceJsonContext.Default.ArchiveReport), Is.EqualTo(saved));
        Assert.That(archive.Original.Single().Address, Is.EqualTo(0x4321));
        Assert.That(archive.NativeBytesHex, Is.EqualTo("01020304"));
    }

    [Test]
    public void RetirementPreservesOriginalAndLastNativeEvidenceWithoutMutableOperandAliases()
    {
        var pointer = new LocalVariable("pointer", new Register(null, "X8"));
        var result = new LocalVariable("lane", new Register(null, "X9"));
        var load = new Instruction(7, OpCode.Move, result, new MemoryOperand(pointer, addend: 40))
            { Address = 0x1234, MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false), NativeMemoryLane = new(16, 8, 8, false) };
        byte[] bytes = [1, 2, 3, 4];
        var archive = new InstructionEvidenceArchive([load], bytes);
        bytes[0] = 99;
        pointer.Name = "rewritten";
        load.SetOperand(1, new MemoryOperand(pointer, addend: 48));
        load.OpCode = OpCode.Nop;
        load.SetOperands();
        Assert.That(archive.NativeBytesHex, Is.EqualTo("01020304"));
        var original = archive.Original.Single();
        Assert.That(original.Opcode, Is.EqualTo("Move"));
        Assert.That(original.Operands[1].Offset, Is.EqualTo(40));
        Assert.That(original.Operands[1].Children[0].Text, Is.EqualTo("pointer @ X8"));
        var retained = archive.Retired.Single().Before;
        Assert.That(retained.Operands[1].Offset, Is.EqualTo(48));
        Assert.That(retained.MemoryWidth, Is.EqualTo(8));
        Assert.That(retained.Lane!.Offset, Is.EqualTo(8));
        Assert.That(retained.Address, Is.EqualTo(0x1234));
        Assert.That(load.MemoryAccessSize, Is.Zero);
        Assert.That(() => ((IList<InstructionEvidenceArchive.OperandEvidence>)original.Operands).Clear(), Throws.TypeOf<NotSupportedException>());
    }

    [Test]
    public void RemovingAWorkingBlockCannotEraseItsOriginalInstructions()
    {
        var unused = new Instruction(1, OpCode.Move, new LocalVariable("x", new Register(null, "X0")), new Immediate(7));
        var archive = new InstructionEvidenceArchive([unused]);
        var cfg = new ISILControlFlowGraph([unused, new(2, OpCode.Return)]);
        archive.BeginStage(cfg, "test");
        foreach (var block in cfg.Blocks) block.Instructions.Remove(unused);
        Assert.That(archive.Original.Single().Operands[1].Text, Is.EqualTo("7"));
        Assert.That(archive.Introduced.Any(i => i.Opcode == "Return"), Is.True);
    }

    [Test]
    public void ExportUsesGeneratedJsonMetadataForNestedEvidence()
    {
        var load = new Instruction(3, OpCode.Move, new LocalVariable("result", new Register(null, "X0")),
            new MemoryOperand(new LocalVariable("array", new Register(null, "X1")), addend: 32))
            { Address = 0x1234, MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) };
        var archive = new InstructionEvidenceArchive([load]);
        load.OpCode = OpCode.Nop; load.SetOperands();
        var report = new InstructionEvidenceArchive.ArchiveReport("test", "0x1234", "", archive.Original,
            archive.Introduced, archive.Retired, archive.Recognitions, [archive.Snapshot(load)]);
        var text = JsonSerializer.Serialize(report, InstructionEvidenceJsonContext.Default.ArchiveReport);
        using var json = JsonDocument.Parse(text);
        Assert.That(json.RootElement.GetProperty("original")[0].GetProperty("memory").GetProperty("byteCount").GetInt32(), Is.EqualTo(8));
        Assert.That(json.RootElement.GetProperty("retired")[0].GetProperty("before").GetProperty("opcode").GetString(), Is.EqualTo("Move"));
        Assert.That(json.RootElement.GetProperty("workingInstructions")[0].GetProperty("opcode").GetString(), Is.EqualTo("Nop"));
    }

    [TestCase("width"), TestCase("operand"), TestCase("cfg"), TestCase("type")]
    public void RecognitionCacheSkipsOnlyAnUnchangedContext(string change)
    {
        var local = new LocalVariable("value", new Register(null, "X0"));
        var source = new Instruction(0, OpCode.Move, local, new Immediate(7)) { IntegerMoveWidth = 64 };
        var result = new Instruction(1, OpCode.Return, local);
        var cfg = new ISILControlFlowGraph([source, result]);
        var archive = new InstructionEvidenceArchive([source, result]);
        archive.RecordRecognition("test", [source], result, cfg);
        Assert.That(archive.IsRecognized(source, archive.Fingerprint(cfg)), Is.True);
        Assert.That(archive.IsRecognized(result, archive.Fingerprint(cfg)), Is.False, "Shared/uncovered instructions remain visible");
        switch (change)
        {
            case "width": source.IntegerMoveWidth = 32; break;
            case "operand": source.SetOperand(1, new Immediate(8)); break;
            case "cfg": cfg.EntryBlock.Successors.Add(cfg.ExitBlock); break;
            case "type": local.Type = TestGameLoader.LoadSimple2019Game().SystemTypes.SystemInt64Type; break;
        }
        Assert.That(archive.IsRecognized(source, archive.Fingerprint(cfg)), Is.False);
        Assert.That(archive.CacheInvalidations, Is.EqualTo(1));
        Assert.That(archive.Recognitions.Single().State, Is.EqualTo("cache-invalidated"));
        Assert.That(archive.Original[0].MoveWidth, Is.EqualTo(64));
    }
}
