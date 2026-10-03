using System;
using System.Linq;
using System.Collections.Generic;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Idioms;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Tests.Analysis;

public class ConstantTableIndexTests
{
    [TestCase(false)] [TestCase(true)]
    public void WordComparisonBoundsAnIndexExtendedFromMetadataField(bool unsigned)
    {
        var (method, load, source, value) = TableMethod(true, false);
        var t = method.AppContext.SystemTypes;
        var assembly = method.DeclaringType!.DeclaringAssembly;
        var owner = new InjectedTypeAnalysisContext(assembly, "Tests", "IndexOwner" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var fieldType = unsigned ? t.SystemUInt32Type : t.SystemInt32Type;
        var field = owner.InjectFieldContext("Direction", fieldType, FieldAttributes.Public | FieldAttributes.Static);
        var storage = new LocalVariable("storage", new(null, "STORAGE"), new StaticFieldStorageTypeAnalysisContext(owner, assembly));
        var instructions = method.ControlFlowGraph!.Instructions;
        var compare = instructions.Single(i => i.OpCode == OpCode.CheckGreaterUnsigned);
        compare.IntegerComparisonWidth = 32;
        var entry = method.ControlFlowGraph.FindBlockByInstruction(compare)!;
        entry.Instructions.Insert(0, new(-1, OpCode.Convert, source, t.SystemInt64Type, new FieldReference(field, storage, 0)));
        source.ParameterIndex = -1;
        method.Locals.Add(storage);
        // Keep the original long parameter unused: the index's proof must come
        // from the actual metadata field producer, not the incoming parameter.
        method.ParameterLocals = [];
        var idiom = new ConstantTableLookup((_, _, _) => new long[] { 0x3F800000, 0x40000000, 0x40400000, 0x40800000 });
        Assert.That(idiom.Rewrite(load, new MatchContext(method) { Current = load }), Is.True);
        value.Type = t.SystemSingleType;
        var host = new AggregateExecutionHarness(method.AppContext).Emit(method);
        var run = host.GetMethod(method.Name)!;
        var metadataField = host.Assembly.GetTypes().SelectMany(type => type.GetFields()).Single(f => f.Name == "Direction");
        foreach (var input in new[] { int.MinValue, -1, 0, 1, 2, 3, 4, int.MaxValue })
        {
            metadataField.SetValue(null, unsigned ? (object)unchecked((uint)input) : input);
            Assert.That(run.Invoke(null, [0L]), Is.EqualTo(input is >= 0 and < 4 ? input + 1f : 0f));
        }
    }

    [TestCase(false, false)] [TestCase(false, true)]
    [TestCase(true, false)] [TestCase(true, true)]
    public void GuardProvesSignedWordIndexAcrossSignednessAndTruncation(bool wideSource, bool invertCondition)
    {
        var (method, load, source, value) = TableMethod(wideSource, invertCondition);
        var values = new long[] { unchecked((int)0x80000000), 0x3FC00000, 0x7FC01234, 0x7F800000 };
        var context = new MatchContext(method) { Current = load };
        Assert.That(ConstantTableLookup.BoundedCount((LocalVariable)((MemoryOperand)load.Operands[1]).Index!, load, context), Is.EqualTo(4));
        var idiom = new ConstantTableLookup((_, count, size) =>
        {
            Assert.That(count, Is.EqualTo(4)); Assert.That(size, Is.EqualTo(4)); return values;
        });
        Assert.That(idiom.Rewrite(load, context), Is.True);
        Assert.That(load.Operands[1], Is.TypeOf<ArrayAccess>());
        // The native floating load is authoritative even before the destination has a type.
        Assert.That(method.ControlFlowGraph!.Instructions.Single(i => i.OpCode == OpCode.NewArr).Operands[1],
            Is.TypeOf<SzArrayTypeAnalysisContext>().With.Property("ElementType").SameAs(method.AppContext.SystemTypes.SystemSingleType));
        value.Type = method.AppContext.SystemTypes.SystemSingleType;
        method.Locals = method.ControlFlowGraph.Instructions.SelectMany(MatchContext.ReadLocals)
            .Concat(method.ControlFlowGraph.Instructions.Select(i => i.Destination).OfType<LocalVariable>()).Distinct().ToList();
        var run = new AggregateExecutionHarness(method.AppContext).Emit(method).GetMethod(method.Name)!;
        foreach (var input in new long[] { -1, 0, 1, 2, 3, 4, int.MaxValue, int.MinValue, 0x100000001, long.MaxValue })
        {
            object argument = wideSource ? input : (object)unchecked((uint)input);
            var unsigned = wideSource ? unchecked((ulong)input) : unchecked((uint)input);
            var expected = unsigned < 4 ? unchecked((int)values[unsigned]) : 0;
            var actual = (float)run.Invoke(null, [argument])!;
            Assert.That(BitConverter.SingleToInt32Bits(actual), Is.EqualTo(expected), $"input {input}");
        }
    }

    [TestCase("no_branch")] [TestCase("rejected_edge")] [TestCase("merge")]
    [TestCase("signed_check")] [TestCase("narrow_conversion")] [TestCase("ordered")]
    [TestCase("wrong_width")] [TestCase("missing_bytes")] [TestCase("truncated_check")]
    public void DoesNotFoldWithoutCompleteGuardAndLoadEvidence(string failure)
    {
        var (method, load, _, _) = TableMethod(failure == "truncated_check", false);
        var cfg = method.ControlFlowGraph!;
        var instructions = cfg.Instructions;
        var compare = instructions.Single(i => i.OpCode == OpCode.CheckGreaterUnsigned);
        var branch = instructions.Single(i => i.OpCode == OpCode.ConditionalJump);
        if (failure == "signed_check") compare.OpCode = OpCode.CheckGreater;
        if (failure == "truncated_check") compare.IntegerComparisonWidth = 32;
        if (failure == "narrow_conversion") instructions.First(i => i.OpCode == OpCode.Convert).SetOperand(1, method.AppContext.SystemTypes.SystemSByteType);
        if (failure == "ordered") load.NativeMemoryAccess = new(4, 32, false, true, true);
        if (failure == "wrong_width") load.MemoryAccessSize = 8;
        if (failure is "no_branch" or "rejected_edge" or "merge")
        {
            var branchBlock = cfg.FindBlockByInstruction(branch)!;
            var loadBlock = cfg.FindBlockByInstruction(load)!;
            if (failure == "no_branch") branch.OpCode = OpCode.Nop;
            else if (failure == "rejected_edge") branch.SetOperand(0, loadBlock);
            else
            {
                var rejected = branchBlock.Successors.Single(b => !ReferenceEquals(b, loadBlock));
                rejected.Successors.Add(loadBlock); loadBlock.Predecessors.Add(rejected);
            }
        }
        var memory = load.Operands[1];
        var context = new MatchContext(method) { Current = load };
        var idiom = new ConstantTableLookup((_, _, _) => failure == "missing_bytes" ? null : new long[] { 0, 1, 2, 3 });
        Assert.That(idiom.Rewrite(load, context), Is.False);
        Assert.That(load.Operands[1], Is.SameAs(memory));
    }

    private static (MethodAnalysisContext Method, Instruction Load, LocalVariable Source, LocalVariable Value) TableMethod(bool wideSource, bool invertCondition)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var sourceType = wideSource ? t.SystemInt64Type : t.SystemUInt32Type;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "BoundedTable" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Read", t.SystemSingleType, MethodAttributes.Public | MethodAttributes.Static, sourceType);
        var source = new LocalVariable(method.Parameters[0].ParameterName, new(null, "X0"), sourceType) { ParameterIndex = 0 };
        var condition = new LocalVariable("outOfRange", new(null, "C"), t.SystemBooleanType);
        var accepted = new LocalVariable("accepted", new(null, "A"), t.SystemBooleanType);
        var page = new LocalVariable("page", new(null, "P"), t.SystemInt64Type);
        var word = new LocalVariable("word", new(null, "W"), t.SystemInt32Type);
        var index = new LocalVariable("index", new(null, "I"), t.SystemInt64Type);
        var value = new LocalVariable("value", new(null, "S0"), null);
        var address = app.MethodsByAddress.Keys.First(a => a > 0x10000 && app.Binary.TryMapVirtualAddressToRaw(a + 4, out _)) + 4;
        var table = new Instruction(3, OpCode.Move, page, new Immediate(unchecked((long)address)));
        var fallback = new Instruction(8, OpCode.Return, new FloatLiteral(0));
        var load = new Instruction(6, OpCode.Move, value, new MemoryOperand(page, index, scale: 4))
        { MemoryAccessSize = 4, NativeMemoryAccess = new(4, 32, false, true, false) };
        List<Instruction> instructions = [new(0, OpCode.CheckGreaterUnsigned, condition, source, new Immediate(3)),
            invertCondition ? new(1, OpCode.Not, accepted, condition) : new(1, OpCode.Nop),
            new(2, OpCode.ConditionalJump, invertCondition ? table : fallback, invertCondition ? accepted : condition), table,
            new(4, OpCode.Convert, word, t.SystemInt32Type, source),
            new(5, OpCode.Convert, index, t.SystemInt64Type, word, t.SystemInt32Type), load,
            new(7, OpCode.Return, value), fallback];
        if (invertCondition)
        {
            // true => table; false => fallback. Keep the instruction indices and edges exact.
            instructions.Remove(fallback); instructions.Insert(3, fallback);
            for (var i = 0; i < instructions.Count; i++) instructions[i].Index = i;
        }
        method.ControlFlowGraph = new(instructions);
        method.ParameterLocals = [source]; method.Locals = [source, condition, accepted, page, word, index, value]; method.AnalysisWarnings = [];
        return (method, load, source, value);
    }

    [TestCase(false)] [TestCase(true)]
    public void SignedWordExtensionPreservesBoundsIdentityOnlyForProvenWordSource(bool wideSource)
    {
        var app = TestGameLoader.LoadSimple2019Game(); var t = app.SystemTypes;
        var sourceType = wideSource ? t.SystemInt64Type : t.SystemInt32Type;
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "TableIndex" + Guid.NewGuid().ToString("N"), t.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Extend", t.SystemInt64Type, MethodAttributes.Public | MethodAttributes.Static, sourceType);
        var source = new LocalVariable(method.Parameters[0].ParameterName, new(null,"X0"), sourceType) { ParameterIndex = 0 };
        var word = new LocalVariable("word", new(null,"W"), t.SystemInt32Type);
        var index = new LocalVariable("index", new(null,"INDEX"), t.SystemInt64Type);
        method.ParameterLocals = [source]; method.Locals = [source,word,index]; method.AnalysisWarnings = [];
        method.ControlFlowGraph = new([
            new(0,OpCode.Convert,word,t.SystemInt32Type,source),
            new(1,OpCode.Convert,index,t.SystemInt64Type,word,t.SystemInt32Type),
            new(2,OpCode.Return,index)]);
        var aliases = ConstantTableLookup.ValuePreservingIndices(index,new MatchContext(method)).ToArray();
        Assert.That(aliases.Contains(word),Is.True);
        Assert.That(aliases.Contains(source),Is.EqualTo(!wideSource), "A bounds check on an X value cannot be reused after truncation to W.");
        var run = new AggregateExecutionHarness(app).Emit(method).GetMethod("Extend")!;
        foreach (var value in new long[] {0,1,-1,int.MinValue,int.MaxValue,0x100000001,0xffffffff})
        {
            object input = wideSource ? (object)value : unchecked((int)value);
            var result = (long)run.Invoke(null,[input])!;
            Assert.That(result,Is.EqualTo((long)unchecked((int)value)));
            if (!wideSource) Assert.That(result,Is.EqualTo(Convert.ToInt64(input)));
        }
    }
}
