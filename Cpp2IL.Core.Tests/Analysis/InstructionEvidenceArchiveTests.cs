using System;
using System.Collections.Generic;
using System.Linq;
using System.Text.Json;
using Cpp2IL.Core.Analysis.Pipeline;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Tests.Analysis;

public class InstructionEvidenceArchiveTests
{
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
