using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using LibCpp2IL.BinaryStructures;

namespace Cpp2IL.Core.Tests.Analysis;

[NonParallelizable]
public partial class NativeGenericArrayCopyTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private sealed class NativeMethod(TypeAnalysisContext owner, TypeAnalysisContext result)
        : InjectedMethodAnalysisContext(owner, "Copy", result, MethodAttributes.Public | MethodAttributes.Static, [])
    { public override ulong UnderlyingPointer => 0xFFFFFFFF00F00011; }
    private sealed record Flow(NativeMethod Method, GenericParameterTypeAnalysisContext T,
        List<Instruction> Reads, List<Instruction> Stores, Instruction Guard, LocalVariable Array);

    private Flow Build(string mutation, bool biased)
    {
        var types = _app.SystemTypes;
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "GenericCopy", "Owner" + Guid.NewGuid().ToString("N"),
            types.SystemObjectType, TypeAttributes.Public);
        var method = new NativeMethod(owner, types.SystemVoidType);
        var t = new GenericParameterTypeAnalysisContext("T", 0, Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None,
            mutation == "other_owner" ? new NativeMethod(owner, types.SystemVoidType) : method);
        method.GenericParameters.Add(t);
        var arrayType = new SzArrayTypeAnalysisContext(t);
        foreach (var (name, type) in new[] { ("source", (TypeAnalysisContext)arrayType), ("destination", arrayType), ("index", types.SystemUInt64Type) })
            method.Parameters.Add(new InjectedParameterAnalysisContext(name, type, ParameterAttributes.None, method.Parameters.Count, method));
        LocalVariable L(string name, TypeAnalysisContext? type = null) => new(name, new Register(null, name), type);
        var source = L("source", arrayType); var destination = L("destination", arrayType); var index = L("index", types.SystemUInt64Type);
        var length = L("length", types.SystemInt32Type); var destLength = L("destLength", types.SystemInt32Type);
        var failedSource = L("failedSource", types.SystemBooleanType); var failedDest = L("failedDest", types.SystemBooleanType);
        var biasedIndex = L("biasedIndex", types.SystemUInt64Type); var lanes = new[] { L("low"), L("high") };
        var failure = new Instruction(40, OpCode.Return);
        var guard = new Instruction(1, OpCode.CheckGreaterOrEqualUnsigned, failedSource, index, length) { IntegerComparisonWidth = 64 };
        var code = new List<Instruction> {
            new(0, OpCode.Move, length, new ArrayLength(source)), guard, new(2, OpCode.ConditionalJump, failure, failedSource),
            new(3, OpCode.Move, destLength, new ArrayLength(destination)),
            new(4, OpCode.CheckGreaterOrEqualUnsigned, failedDest, index, destLength) { IntegerComparisonWidth = 64 },
            new(5, OpCode.ConditionalJump, failure, failedDest),
            new(6, OpCode.Add, biasedIndex, index, new Immediate(biased ? 2 : 0)) { IntegerArithmeticWidth = 64 }
        };
        var reads = new List<Instruction>(); var stores = new List<Instruction>();
        for (var i = 0; i < 2; i++)
        {
            var offset = (biased ? 0 : 32) + i * 8;
            reads.Add(new(10 + i, OpCode.Move, lanes[i], new MemoryOperand(source, biasedIndex, offset, 16))
                { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, false), Address = (ulong)(0x100 + i * 4) });
            stores.Add(new(20 + i, OpCode.Move, new MemoryOperand(destination, biasedIndex, offset, 16), lanes[i])
                { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, true, false), Address = (ulong)(0x120 + i * 4) });
        }
        code.AddRange(reads); code.AddRange(stores); code.Add(new(30, OpCode.Return)); code.Add(failure);
        method.ControlFlowGraph = new(code); method.ParameterLocals = [source, destination, index];
        method.ParameterOperands = [source.Register, destination.Register, index.Register]; method.AnalysisWarnings = [];
        method.Locals = [source, destination, index, length, destLength, failedSource, failedDest, biasedIndex, .. lanes];
        var physicalDefinition = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "GenericCopy", "Quad" + Guid.NewGuid().ToString("N"),
            types.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < 4; i++) physicalDefinition.InjectFieldContext("Word" + i, types.SystemInt32Type, FieldAttributes.Public);
        TypeAnalysisContext physical = new GenericInstanceTypeAnalysisContext(physicalDefinition, []);
        var nativeMethod = mutation == "other_method" ? new NativeMethod(owner, types.SystemVoidType) : method;
        if (mutation == "other_method") nativeMethod.GenericParameters.Add(new GenericParameterTypeAnalysisContext("U", 0,
            Il2CppTypeEnum.IL2CPP_TYPE_MVAR, GenericParameterAttributes.None, nativeMethod));
        if (mutation == "reference") physical = types.SystemObjectType;
        if (mutation == "wrong_size") physical = types.SystemInt64Type;
        _app.MethodsByAddress[method.UnderlyingPointer] = mutation == "absent" ? [method]
            : [method, new ConcreteGenericMethodAnalysisContext(nativeMethod, [], [physical])];
        if (mutation == "conflict") _app.MethodsByAddress[method.UnderlyingPointer].Add(new ConcreteGenericMethodAnalysisContext(method, [], [types.SystemInt64Type]));
        if (mutation is "same_size" or "alignment_conflict")
        {
            var alternate = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "GenericCopy", "Alternate" + Guid.NewGuid().ToString("N"),
                types.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            var count = mutation == "same_size" ? 4 : 2;
            for (var i = 0; i < count; i++) alternate.InjectFieldContext("Part" + i,
                mutation == "same_size" ? types.SystemSingleType : types.SystemInt64Type, FieldAttributes.Public);
            _app.MethodsByAddress[method.UnderlyingPointer].Add(new ConcreteGenericMethodAnalysisContext(method, [], [new GenericInstanceTypeAnalysisContext(alternate, [])]));
        }
        if (mutation == "partial") { code.Remove(reads[1]); code.Remove(stores[1]); method.ControlFlowGraph = new(code); }
        if (mutation == "ordered") reads[0].NativeMemoryAccess = new(8, 64, false, true, true);
        if (mutation == "truncated") reads[0].NativeMemoryAccess = new(8, 32, false, true, false);
        if (mutation == "wrong_guard") guard.SetOperand(1, biasedIndex);
        if (mutation == "word_address") code[6].IntegerArithmeticWidth = 32;
        if (mutation == "overlap") reads[1].SetOperand(1, reads[0].Operands[1]);
        if (mutation is "mutate_after_read" or "mutate_between_reads")
        {
            var empty = L("empty", t); method.Locals.Add(empty);
            var body = method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(reads[0]));
            body.Instructions.Insert(body.Instructions.IndexOf(mutation == "mutate_after_read" ? stores[0] : reads[1]),
                new(-1, OpCode.Move, new ArrayAccess(source, index), empty));
        }
        if (mutation.StartsWith("lane"))
            foreach (var (instruction, i) in reads.Select((r, i) => (r, i)).Concat(stores.Select((s, i) => (s, i))))
            {
                instruction.NativeMemoryAccess = null;
                instruction.NativeMemoryLane = new(mutation == "lane_overrun" ? 32 : 16,
                    mutation == "lane_offset" ? -1 : i * 8, mutation == "lane_width" ? 4 : 8, mutation == "lane_ordered");
            }
        method.InstructionEvidence = new(method.ControlFlowGraph!.Instructions);
        return new(method, t, reads, stores, guard, source);
    }

    [TestCase("valid", true)] [TestCase("absent", false)] [TestCase("other_method", false)]
    [TestCase("reference", false)] [TestCase("wrong_size", false)] [TestCase("conflict", false)]
    [TestCase("partial", false)] [TestCase("ordered", false)] [TestCase("truncated", false)]
    [TestCase("wrong_guard", false)] [TestCase("word_address", false)] [TestCase("overlap", false)]
    [TestCase("lane", true)] [TestCase("lane_overrun", false)] [TestCase("lane_offset", false)]
    [TestCase("lane_width", false)] [TestCase("lane_ordered", false)]
    [TestCase("same_size", true)] [TestCase("alignment_conflict", false)] [TestCase("other_owner", false)]
    [TestCase("mutate_after_read", true)] [TestCase("mutate_between_reads", false)]
    public void RequiresCompleteNativeValueAndExactBodyEvidence(string mutation, bool expected)
    {
        var f = Build(mutation, true);
        try
        {
            var before = f.Method.ControlFlowGraph!.Instructions.Select(i => i.ToString()).ToArray();
            Assert.That(AggregateArrayLoadRecovery.Run(f.Method), Is.EqualTo(expected));
            Assert.That(TypeSizes.SizeAndAlignment(f.T, 8), Is.Null, "Physical evidence must not close managed T globally");
            if (!expected) Assert.That(f.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
            else
            {
                Assert.That(f.Stores[^1].Operands[0], Is.TypeOf<ArrayAccess>());
                Assert.That(((LocalVariable)f.Stores[^1].Operands[1]).Type, Is.SameAs(f.T));
                Assert.That(f.Reads.All(r => r.ReadEffectsRepresentedBy != null), Is.True);
                Assert.That(AggregateArrayLoadRecovery.Run(f.Method), Is.False);
            }
        }
        finally { _app.MethodsByAddress.Remove(f.Method.UnderlyingPointer); }
    }

    [TestCase(false, false)] [TestCase(true, false)] [TestCase(false, true)] [TestCase(true, true)]
    public void RecoveredCopyKeepsGenericCilForDifferentManagedRepresentations(bool biased, bool lanes)
    {
        var f = Build(lanes ? "lane" : "valid", biased);
        try
        {
            Assert.That(AggregateArrayLoadRecovery.Run(f.Method), Is.True);
            DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
            var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Copy")!;
            foreach (var value in new object[] { (byte)215, -123456789, Guid.NewGuid(), "retained-reference", DateTime.UtcNow })
            {
                var type = value.GetType(); var closed = run.MakeGenericMethod(type);
                foreach (var index in new[] { 0UL, 1UL, 2UL, 3UL, 0x100000001UL, ulong.MaxValue })
                {
                    var source = Array.CreateInstance(type, 3); var destination = Array.CreateInstance(type, 3);
                    for (var i = 0; i < 3; i++) source.SetValue(value, i);
                    closed.Invoke(null, [source, destination, index]);
                    for (var i = 0; i < 3; i++) Assert.That(destination.GetValue(i),
                        Is.EqualTo((ulong)i == index ? value : type.IsValueType ? Activator.CreateInstance(type) : null));
                }
            }
        }
        finally { _app.MethodsByAddress.Remove(f.Method.UnderlyingPointer); }
    }

    [Test]
    public void CompleteGenericValueIsCapturedBeforeSourceMutation()
    {
        var f = Build("mutate_after_read", true);
        try
        {
            Assert.That(AggregateArrayLoadRecovery.Run(f.Method), Is.True);
            DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
            var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Copy")!;
            foreach (var value in new object[] { Guid.NewGuid(), 123456789L, "snapshot" })
            {
                var type = value.GetType(); var source = Array.CreateInstance(type, 2); var destination = Array.CreateInstance(type, 2);
                source.SetValue(value, 1);
                run.MakeGenericMethod(type).Invoke(null, [source, destination, 1UL]);
                Assert.That(destination.GetValue(1), Is.EqualTo(value));
                Assert.That(source.GetValue(1), Is.EqualTo(type.IsValueType ? Activator.CreateInstance(type) : null));
            }
        }
        finally { _app.MethodsByAddress.Remove(f.Method.UnderlyingPointer); }
    }
}
