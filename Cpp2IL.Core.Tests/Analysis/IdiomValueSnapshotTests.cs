using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using PatternOp = Cpp2IL.Core.Analysis.Patterns.Op;

namespace Cpp2IL.Core.Tests.Analysis;

public class IdiomValueSnapshotTests
{
    private ApplicationAnalysisContext app = null!;
    [OneTimeSetUp] public void Load() => app = TestGameLoader.LoadSimple2019Game();
    private LocalVariable L(string name) => new(name, new Register(null, name), app.SystemTypes.SystemInt64Type);
    private static Instruction Move(IOperand to, IOperand from) => new(-1, OpCode.Move, to, from);
    private static Instruction At(params IOperand[] operands) => new(-1, OpCode.Nop, operands.ToList());
    private MatchContext Context(params Instruction[] body)
    {
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "IdiomSnapshot" + Guid.NewGuid().ToString("N"),
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Run", app.SystemTypes.SystemVoidType, MethodAttributes.Static);
        for (var i = 0; i < body.Length; i++) body[i].Index = i;
        method.ControlFlowGraph = new(body.ToList());
        return new MatchContext(method) { Current = body[^1] };
    }
    private (LocalVariable Owner, FieldReference Field) Field()
    {
        var type = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Holder" + Guid.NewGuid().ToString("N"),
            app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var field = type.InjectFieldContext("Value", app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
        var owner = new LocalVariable("holder", new Register(null, "HOLDER"), type);
        return (owner, new FieldReference(field, owner, 0));
    }

    [TestCase(false)] [TestCase(true)]
    public void NestedAndCrossingCopiesUseTheirOwnReadPoints(bool crossing)
    {
        var a = L("a"); var b = L("b"); var savedA = L("savedA"); var savedB = L("savedB");
        var nestedA = L("nestedA"); var nestedB = L("nestedB");
        var a1 = Move(a, new Immediate(101)); var a2 = Move(b, new Immediate(202));
        var b1 = Move(savedA, a); var b2 = Move(savedB, b);
        var body = new List<Instruction> { a1, a2 };
        body.AddRange(crossing ? [b1, b2] : [b2, b1]); // A1,A2,B1,B2 or A1,A2,B2,B1.
        body.AddRange([Move(nestedA, savedA), Move(nestedB, savedB), Move(a, new Immediate(303)),
            Move(b, new Immediate(404)), Move(savedA, new Immediate(505)), Move(savedB, new Immediate(606)), At(nestedA, nestedB)]);
        var context = Context(body.ToArray());
        Assert.That(context.Definition(nestedA), Is.SameAs(a1));
        Assert.That(context.Definition(nestedB), Is.SameAs(a2));
        Assert.That(context.Root(nestedA), Is.SameAs(nestedA));
        Assert.That(PatternOp.SameValue(nestedA, a, context), Is.False);
        Assert.That(PatternOp.SameValue(nestedB, b, context), Is.False);
    }

    [Test]
    public void TwoSnapshotsBeforeRedefinitionAreStillTheSameValue()
    {
        var source = L("source"); var a = L("a"); var b = L("b");
        var context = Context(Move(source, new Immediate(1)), Move(a, source), Move(b, source),
            Move(source, new Immediate(2)), At(a, b));
        Assert.That(PatternOp.SameValue(a, b, context), Is.True);
        Assert.That(PatternOp.SameValue(a, source, context), Is.False);
    }

    [Test]
    public void SingleLaterDefinitionDoesNotReplaceACapturedIncomingValue()
    {
        var parameter = L("parameter"); parameter.ParameterIndex = 0;
        var saved = L("saved"); var context = Context(Move(saved, parameter), Move(parameter, new Immediate(9)), At(saved, parameter));
        Assert.That(context.Definition(saved), Is.Null);
        Assert.That(context.Root(saved), Is.SameAs(saved));
        Assert.That(PatternOp.SameValue(saved, parameter, context), Is.False);
    }

    [TestCase("word")] [TestCase("single")] [TestCase("double")] [TestCase("bitmove")]
    [TestCase("memory-size")] [TestCase("memory-lane")] [TestCase("memory-access")] [TestCase("simd64")]
    public void TransformingMovesAreNotIdentityCopies(string kind)
    {
        var source = L("source"); var result = L("result"); var producer = Move(source, new Immediate(0x100000001));
        var copy = Move(result, source);
        switch (kind)
        {
            case "word": copy.IntegerMoveWidth = 32; break;
            case "single": copy.FloatingMoveWidth = 32; break;
            case "double": copy.FloatingMoveWidth = 64; break;
            case "bitmove": copy.IntegerToFloatBitMoveWidth = 64; break;
            case "memory-size": copy.MemoryAccessSize = 4; break;
            case "memory-lane": copy.NativeMemoryLane = new(16, 0, 8, false); break;
            case "memory-access": copy.NativeMemoryAccess = new(8, 64, false, false, false); break;
            case "simd64": copy.SimdMoveWidth = 64; break;
        }
        var context = Context(producer, copy, At(source, result));
        Assert.That(context.Definition(result), Is.SameAs(copy));
        Assert.That(context.Root(result), Is.SameAs(result));
        Assert.That(PatternOp.SameValue(result, source, context), Is.False);
    }

    [TestCase(false)] [TestCase(true)]
    public void MutableStorageIsNeverReplacedByItsInitializer(bool writeBetween)
    {
        var storage = L("storage"); var initial = L("initial"); var saved = L("saved");
        var read = new Instruction(-1, OpCode.ReadLocal, L("read"), storage, app.SystemTypes.SystemInt64Type);
        List<Instruction> body = [Move(storage, initial), read, Move(saved, storage)];
        if (writeBetween) body.Add(new(-1, OpCode.WriteLocal, storage, new Immediate(9), app.SystemTypes.SystemInt64Type));
        body.Add(At(saved, storage)); var context = Context(body.ToArray());
        Assert.That(context.Definition(storage), Is.Null);
        Assert.That(context.Root(storage), Is.SameAs(storage));
        Assert.That(PatternOp.SameValue(saved, storage, context), Is.EqualTo(!writeBetween));
    }

    [TestCase("none", true)] [TestCase("field", false)] [TestCase("unknown-call", false)]
    [TestCase("array", false)] [TestCase("raw-memory", false)] [TestCase("owner", false)] [TestCase("ordered", false)]
    [TestCase("absolute-memory", false)] [TestCase("static-field", false)]
    public void FieldSnapshotIsOnlyEqualToALaterReadWhenMemoryAndOwnerAreStable(string effect, bool expected)
    {
        var (owner, field) = Field(); var saved = L("saved");
        List<Instruction> body = [Move(saved, field)];
        switch (effect)
        {
            case "field": body.Add(Move(field, new Immediate(9))); break;
            case "unknown-call": body.Add(new(-1, OpCode.CallVoid, new Immediate(123))); break;
            case "array": body.Add(Move(new ArrayAccess(L("array"), new Immediate(0)), new Immediate(1))); break;
            case "raw-memory": body.Add(Move(new MemoryOperand(owner), new Immediate(1))); break;
            case "absolute-memory": body.Add(Move(new MemoryOperand(addend: 0x12340), new Immediate(1))); break;
            case "static-field": body.Add(Move(new FieldReference(new InjectedFieldAnalysisContext("StaticValue", app.SystemTypes.SystemInt64Type,
                FieldAttributes.Public | FieldAttributes.Static, field.Field.DeclaringType), owner, 0), new Immediate(1))); break;
            case "owner": body.Add(Move(owner, L("replacement"))); break;
            case "ordered": body.Add(new(-1, OpCode.Nop) { NativeMemoryAccess = new(8, 64, false, false, true) }); break;
        }
        body.Add(At(saved, field)); var context = Context(body.ToArray());
        Assert.That(PatternOp.SameValue(saved, field, context), Is.EqualTo(expected));
        Assert.That(context.Root(saved), expected ? Is.SameAs(field) : Is.SameAs(saved));
    }

    [Test]
    public void SameFieldMetadataAtDifferentByteOffsetsIsNotTheSameValue()
    {
        var (_, field) = Field(); var other = new FieldReference(field.Field, field.Local, 4);
        var context = Context(At(field, other));
        Assert.That(PatternOp.SameValue(field, other, context), Is.False);
    }

    [Test]
    public void NestedPatternsRestoreTheOuterPointAndKeepCapturedReadPoints()
    {
        var source = L("source"); var produced = L("produced"); var result = L("result");
        var initial = Move(source, new Immediate(3));
        var inner = new Instruction(-1, OpCode.Add, produced, source, new Immediate(4));
        var replacement = Move(source, new Immediate(5));
        var outer = new Instruction(-1, OpCode.Add, result, produced, source);
        var context = Context(initial, inner, replacement, outer);
        var pattern = InstructionPattern.Of(OpCode.Add, PatternOp.Any,
            PatternOp.DefinedBy(InstructionPattern.Of(OpCode.Add, PatternOp.Any, PatternOp.Capture("oldSource", PatternOp.Any), PatternOp.Any)), PatternOp.Same("oldSource"));
        Assert.That(pattern.Match(outer, context), Is.False, "the nested source and outer source have different reaching definitions");
        Assert.That(context.Current, Is.SameAs(outer));
        Assert.That(context.CapturedReads["oldSource"].At, Is.SameAs(inner));
    }

    [Test]
    public void CapturedFieldIsNotReusedAcrossAnInterveningStore()
    {
        var (_, field) = Field(); var inner = At(field); var outer = At(field);
        var context = Context(inner, Move(field, new Immediate(12)), outer);
        Assert.That(InstructionPattern.Of(OpCode.Nop, PatternOp.Capture("field", PatternOp.Any)).Match(inner, context), Is.True);
        Assert.That(InstructionPattern.Of(OpCode.Nop, PatternOp.Same("field")).Match(outer, context), Is.False);
        Assert.That(context.Current, Is.SameAs(outer));
    }

    [TestCase(false)] [TestCase(true)]
    public void DominatingSsaCopiesAndStableFieldReadsRemainUsableAcrossBlocks(bool fieldValue)
    {
        var source = L("source"); var saved = L("saved"); var output = L("output"); var (_, field) = Field();
        IOperand value = fieldValue ? field : source;
        var copy = Move(saved, value); var middle = Move(output, saved); var target = At(output, value);
        var context = Context(Move(source, new Immediate(31)), copy, middle, target);
        var cfg = context.Cfg; var entry = cfg.EntryBlock; var exit = cfg.ExitBlock;
        entry.Successors.Clear(); exit.Predecessors.Clear();
        var a = new Block { Instructions = [context.Definitions[source], copy] };
        var b = new Block { Instructions = [middle] }; var c = new Block { Instructions = [target] };
        cfg.Blocks = [entry, a, b, c, exit];
        for (var i = 0; i < cfg.Blocks.Count; i++) cfg.Blocks[i].ID = i;
        for (var i = 0; i + 1 < cfg.Blocks.Count; i++)
        { cfg.Blocks[i].Successors.Add(cfg.Blocks[i + 1]); cfg.Blocks[i + 1].Predecessors.Add(cfg.Blocks[i]); }
        context = new MatchContext(context.Method) { Current = target };
        Assert.That(context.Root(output), Is.SameAs(value));
        Assert.That(PatternOp.SameValue(output, value, context), Is.True);
        Assert.That(context.Definition(output), Is.SameAs(fieldValue ? copy : context.Definitions[source]));
    }

    [Test]
    public void RegisteringANewDefinitionInvalidatesSingleDefinitionLookup()
    {
        var source = L("source"); var saved = L("saved"); var first = Move(source, new Immediate(1));
        var copy = Move(saved, source); var anchor = At(saved, source); var context = Context(first, copy, anchor);
        context.InsertBefore(anchor, Move(source, new Immediate(2)));
        Assert.That(context.MultiplyDefined, Does.Contain(source));
        Assert.That(context.Definition(saved), Is.SameAs(first));
        Assert.That(PatternOp.SameValue(saved, source, context), Is.False);
    }

    [Test]
    public void StructFieldMutationChangesTheValueWithoutChangingTheLocalReference()
    {
        var definition = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Independent", "Struct" + Guid.NewGuid().ToString("N"),
            app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        var field = definition.InjectFieldContext("Value", app.SystemTypes.SystemInt64Type, FieldAttributes.Public);
        var type = new GenericInstanceTypeAnalysisContext(definition, []);
        var record = new LocalVariable("record", new Register(null, "RECORD"), type);
        var initial = new LocalVariable("initial", new Register(null, "INITIAL"), type);
        var saved = new LocalVariable("saved", new Register(null, "SAVED"), type);
        var context = Context(Move(record, initial), Move(saved, record),
            Move(new FieldReference(field, record, 0), new Immediate(7)), At(saved, record));
        Assert.That(context.Definition(record), Is.Null);
        Assert.That(context.Root(saved), Is.SameAs(saved));
        Assert.That(PatternOp.SameValue(saved, record, context), Is.False);
    }

    [TestCase("single")] [TestCase("double")] [TestCase("string")] [TestCase("type")]
    public void ImmutableOperandsRemainIdenticalAcrossNestedReadPoints(string kind)
    {
        IOperand operand = kind switch
        {
            "single" => new FloatLiteral(1.25f), "double" => new DoubleLiteral(1.25),
            "string" => new StringLiteral("value"), _ => app.SystemTypes.SystemInt64Type
        };
        var first = At(operand); var last = At(operand); var context = Context(first, last);
        Assert.That(InstructionPattern.Of(OpCode.Nop, PatternOp.Capture("value", PatternOp.Any)).Match(first, context), Is.True);
        Assert.That(InstructionPattern.Of(OpCode.Nop, PatternOp.Same("value")).Match(last, context), Is.True);
    }
}
