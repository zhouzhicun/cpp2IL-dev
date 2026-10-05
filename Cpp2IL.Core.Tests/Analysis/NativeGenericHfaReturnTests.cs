using System;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public partial class NativeGenericArrayCopyTests
{
    private (Flow Flow, Instruction Pack) HfaReturn(int count, bool wide, string mutation = "valid")
    {
        var f = Build("valid", false);
        var method = f.Method; method.ReturnType = f.T;
        var scalar = wide ? _app.SystemTypes.SystemDoubleType : _app.SystemTypes.SystemSingleType;
        var width = wide ? 8 : 4; var size = count * width;
        var nativeType = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "NativeHfa", "Record" + Guid.NewGuid().ToString("N"),
            _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
        for (var i = 0; i < count; i++) nativeType.InjectFieldContext("Part" + i, scalar, FieldAttributes.Public);
        var concrete = new ConcreteGenericMethodAnalysisContext(method, [], [new GenericInstanceTypeAnalysisContext(nativeType, [])]);
        _app.MethodsByAddress[method.UnderlyingPointer] = [method, concrete];
        if (mutation == "no_evidence") _app.MethodsByAddress[method.UnderlyingPointer] = [method];
        if (mutation == "integer_conflict")
            _app.MethodsByAddress[method.UnderlyingPointer].Add(new ConcreteGenericMethodAnalysisContext(method, [],
                [MakeIntegerShape(count)]));
        var body = method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(f.Reads[0]));
        var position = body.Instructions.IndexOf(f.Reads[0]);
        var original = (MemoryOperand)f.Reads[0].Operands[1];
        foreach (var i in f.Reads.Concat(f.Stores)) body.Instructions.Remove(i);
        var lanes = new List<LocalVariable>();
        for (var i = 0; i < count; i++)
        {
            var lane = new LocalVariable("lane" + i, new(null, "V" + i), scalar);
            method.Locals.Add(lane); lanes.Add(lane);
            body.Instructions.Insert(position++, new Instruction(100 + i, OpCode.Move, lane,
                new MemoryOperand(original.Base, original.Index, 32 + i * width, size))
                { MemoryAccessSize = width, NativeMemoryAccess = new(width, width * 8, false, true, false), Address = (ulong)(0x400 + i * 4) });
        }
        if (mutation == "mixed_origin") lanes[^1] = method.ParameterLocals[2];
        if (mutation == "permuted" && count > 1) (lanes[0], lanes[1]) = (lanes[1], lanes[0]);
        var result = new LocalVariable("result", new(null, "HFARESULT"), f.T); method.Locals.Add(result);
        var pack = new Instruction(110, OpCode.PackFloatAggregate, new List<IOperand> { result, f.T }.Concat(lanes).ToList());
        body.Instructions.Insert(position, pack);
        var empty = new LocalVariable("emptyReturn", new(null, "EMPTY"), f.T); method.Locals.Add(empty);
        foreach (var block in method.ControlFlowGraph.Blocks)
        foreach (var ret in block.Instructions.Where(i => i.OpCode == OpCode.Return)) ret.SetOperands(block == body ? result : empty);
        return (f, pack);

        GenericInstanceTypeAnalysisContext MakeIntegerShape(int members)
        {
            var shape = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "NativeHfa", "Integer" + Guid.NewGuid().ToString("N"),
                _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public | TypeAttributes.SequentialLayout);
            for (var i = 0; i < members; i++) shape.InjectFieldContext("Part" + i,
                wide ? _app.SystemTypes.SystemInt64Type : _app.SystemTypes.SystemInt32Type, FieldAttributes.Public);
            return new(shape, []);
        }
    }

    [TestCase(1, false)] [TestCase(2, false)] [TestCase(3, false)] [TestCase(4, false)]
    [TestCase(1, true)] [TestCase(2, true)] [TestCase(3, true)] [TestCase(4, true)]
    public void NativeRetKeepsAllRegisteredGenericHfaLanesAndCilReturnsWholeT(int count, bool wide)
    {
        var (f, pack) = HfaReturn(count, wide);
        try
        {
            var native = Disassembler.Disassemble(BitConverter.GetBytes(0xD65F03C0U), 0x5000, new Disassembler.Options(true, true, false)).ToList();
            var lifted = new List<Instruction>();
            new NewArmV8InstructionSet().ConvertInstructionStatement(native[0], native, 0, lifted, [], f.Method);
            var nativePack = lifted.Single(i => i.OpCode == OpCode.PackFloatAggregate);
            Assert.That(nativePack.Operands[1], Is.SameAs(f.T));
            Assert.That(nativePack.Operands.Skip(2).Cast<Register>().Select(r => r.Name),
                Is.EqualTo(Enumerable.Range(0, count).Select(i => "V" + i)));
            Assert.That(AggregateArrayLoadRecovery.Run(f.Method), Is.True);
            Assert.That(pack.OpCode, Is.EqualTo(OpCode.Move));
            Assert.That(AggregateArrayLoadRecovery.Run(f.Method), Is.False);
            DeadCodeEliminator.Run(f.Method); LocalVariables.RemoveUnused(f.Method);
            var run = new AggregateExecutionHarness(_app).Emit(f.Method).GetMethod("Copy")!;
            foreach (var value in new object[] { Guid.NewGuid(), 987654321L, "returned element" })
            {
                var type = value.GetType(); var source = Array.CreateInstance(type, 2); source.SetValue(value, 1);
                var dest = Array.CreateInstance(type, 2); var closed = run.MakeGenericMethod(type);
                Assert.That(closed.Invoke(null, [source, dest, 1UL]), Is.EqualTo(value));
                Assert.That(closed.Invoke(null, [source, dest, 0x100000001UL]),
                    Is.EqualTo(type.IsValueType ? Activator.CreateInstance(type) : null));
            }
        }
        finally { _app.MethodsByAddress.Remove(f.Method.UnderlyingPointer); }
    }

    [TestCase("no_evidence")] [TestCase("integer_conflict")]
    [TestCase("mixed_origin")] [TestCase("permuted")]
    public void GenericHfaPackNeedsAgreedAbiAndOneUnmodifiedWholeValue(string mutation)
    {
        var (f, pack) = HfaReturn(4, false, mutation);
        try
        {
            Assert.That(AggregateArrayLoadRecovery.Run(f.Method), Is.False);
            Assert.That(pack.OpCode, Is.EqualTo(OpCode.PackFloatAggregate));
        }
        finally { _app.MethodsByAddress.Remove(f.Method.UnderlyingPointer); }
    }

    [TestCase(false, false)] [TestCase(true, false)] [TestCase(false, true)]
    public void NativeSxtwArrayAddressPreservesWordIndexButRejectsWideTruncation(bool wideIndex, bool unsigned)
    {
        var (f, pack) = HfaReturn(4, false);
        try
        {
            var method = f.Method; var types = _app.SystemTypes;
            var index = method.ParameterLocals[2];
            if (!wideIndex) index.Type = unsigned ? types.SystemUInt32Type : types.SystemInt32Type;
            f.Guard.IntegerComparisonWidth = 32;
            var block = method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(pack));
            var reads = block.Instructions.Where(i => i.NativeMemoryAccess != null).ToArray();
            var narrow = new LocalVariable("wordIndex", new(null, "WORD"), types.SystemInt32Type);
            var extended = new LocalVariable("extendedIndex", new(null, "EXTENDED"), types.SystemInt64Type);
            var scaled = new LocalVariable("scaledIndex", new(null, "SCALED"), types.SystemInt64Type);
            var address = new LocalVariable("elementAddress", new(null, "ADDRESS"));
            method.Locals.AddRange([narrow, extended, scaled, address]);
            block.Instructions.InsertRange(block.Instructions.IndexOf(reads[0]), [
                new(-1, OpCode.Convert, narrow, types.SystemInt32Type, index),
                new(-1, OpCode.Convert, extended, types.SystemInt64Type, narrow),
                new(-1, OpCode.ShiftLeft, scaled, extended, new Immediate(4)) { IntegerShiftWidth = 64 },
                new(-1, OpCode.Add, address, f.Array, scaled) { IntegerArithmeticWidth = 64 }]);
            foreach (var read in reads)
                read.SetOperand(1, new MemoryOperand(address, null, ((MemoryOperand)read.Operands[1]).Addend));
            Assert.That(AggregateArrayLoadRecovery.Run(method), Is.EqualTo(!wideIndex));
            Assert.That(pack.OpCode, Is.EqualTo(wideIndex ? OpCode.PackFloatAggregate : OpCode.Move));
        }
        finally { _app.MethodsByAddress.Remove(f.Method.UnderlyingPointer); }
    }

    [TestCase("valid")] [TestCase("mixed_edge")] [TestCase("partial_default")]
    public void GenericReturnJoinsCorrelatedWholeSnapshotsAndDefaults(string mutation)
    {
        var (f, pack) = HfaReturn(4, false);
        try
        {
            var method = f.Method;
            var lanes = pack.Operands.Skip(2).ToArray();
            var merged = lanes.Select((_, i) => new LocalVariable("joined" + i, new(null, "JOIN" + i),
                _app.SystemTypes.SystemSingleType)).ToArray();
            var phis = merged.Select(l => new Instruction(-1, OpCode.Phi, l)).ToArray();
            var code = method.ControlFlowGraph!.Blocks.SelectMany(b => b.Instructions).Where(i => !ReferenceEquals(i, pack)).ToList();
            foreach (var branch in code.Where(i => i.OpCode is OpCode.Jump or OpCode.ConditionalJump))
                if (branch.Operands[0] is Cpp2IL.Core.Graphs.Block target) branch.SetOperand(0, target.Instructions[0]);
            var bodyReturn = code.First(i => i.OpCode == OpCode.Return && ReferenceEquals(i.Operands[0], pack.Operands[0]));
            var firstRead = code.First(i => i.NativeMemoryAccess != null);
            var address = (MemoryOperand)firstRead.Operands[1];
            code.InsertRange(code.IndexOf(bodyReturn), Enumerable.Range(0, 2).Select(i =>
                new Instruction(-1, OpCode.Move, new MemoryOperand(address.Base, address.Index, 32 + i * 8, 16), new Immediate(0))
                    { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) }));
            foreach (var ret in code.Where(i => i.OpCode == OpCode.Return))
            { ret.OpCode = OpCode.Jump; ret.SetOperands(phis[0]); }
            code.AddRange(phis); code.Add(pack); code.Add(new(-1, OpCode.Return, pack.Operands[0]));
            for (var i = 0; i < code.Count; i++) code[i].Index = i;
            method.ControlFlowGraph = new(code);
            var join = method.ControlFlowGraph.Blocks.Single(b => b.Instructions.Contains(pack));
            for (var i = 0; i < phis.Length; i++)
            {
                var incoming = join.Predecessors.Select(b => b.Instructions.Contains(bodyReturn) ? lanes[i] : (IOperand)new Immediate(0)).ToArray();
                if (i == 3 && mutation == "mixed_edge") Array.Reverse(incoming);
                if (i == 3 && mutation == "partial_default") incoming[Array.FindIndex(incoming, x => x is Immediate)] = new Immediate(1);
                phis[i].SetOperands(new IOperand[] { merged[i] }.Concat(incoming).ToList());
                pack.SetOperand(i + 2, merged[i]);
            }
            method.Locals.AddRange(merged);
            var before = method.ControlFlowGraph.Instructions.Select(i => i.ToString()).ToArray();
            var locals = method.Locals.Count;
            Assert.That(AggregateArrayLoadRecovery.Run(method), Is.EqualTo(mutation == "valid"));
            if (mutation != "valid")
            {
                Assert.That(method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
                Assert.That(method.Locals.Count, Is.EqualTo(locals));
                return;
            }
            Assert.That(pack.OpCode, Is.EqualTo(OpCode.Move));
            Assert.That(GenericArrayDefaultStoreRecovery.Run(method), Is.True);
            Assert.That(GenericArrayDefaultStoreRecovery.Run(method), Is.False);
            DeadCodeEliminator.Run(method); SsaForm.Remove(method); LocalVariables.RemoveUnused(method);
            var run = new AggregateExecutionHarness(_app).Emit(method).GetMethod("Copy")!;
            foreach (var value in new object[] { Guid.NewGuid(), 123456789L, "joined snapshot" })
            {
                var type = value.GetType(); var source = Array.CreateInstance(type, 2); source.SetValue(value, 1);
                var destination = Array.CreateInstance(type, 2); var closed = run.MakeGenericMethod(type);
                Assert.That(closed.Invoke(null, [source, destination, 1UL]), Is.EqualTo(value));
                Assert.That(source.GetValue(1), Is.EqualTo(type.IsValueType ? Activator.CreateInstance(type) : null),
                    "Return must keep the snapshot taken before default(T) overwrites the array element");
                Assert.That(closed.Invoke(null, [source, destination, 0x100000001UL]),
                    Is.EqualTo(type.IsValueType ? Activator.CreateInstance(type) : null));
            }
        }
        finally { _app.MethodsByAddress.Remove(f.Method.UnderlyingPointer); }
    }

    [TestCase("partial")] [TestCase("overlap")] [TestCase("nonzero")] [TestCase("ordered")]
    [TestCase("wrong_width")] [TestCase("wrong_stride")] [TestCase("intervening_read")]
    [TestCase("other_array")] [TestCase("unknown_size")]
    public void GenericDefaultStoreRejectsIncompleteOrUnprovenRegions(string mutation)
    {
        var f = Build("valid", false);
        try
        {
            foreach (var store in f.Stores) store.SetOperand(1, new Immediate(0));
            var second = f.Stores[1]; var memory = (MemoryOperand)second.Operands[0];
            var block = f.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(second));
            switch (mutation)
            {
                case "partial": block.Instructions.Remove(second); break;
                case "overlap": second.SetOperand(0, f.Stores[0].Operands[0]); break;
                case "nonzero": second.SetOperand(1, new Immediate(1)); break;
                case "ordered": second.NativeMemoryAccess = new(8, 64, false, false, true); break;
                case "wrong_width": second.NativeMemoryAccess = new(4, 64, false, false, false); break;
                case "wrong_stride": memory.Scale = 8; second.SetOperand(0, memory); break;
                case "other_array": memory.Base = f.Array; second.SetOperand(0, memory); break;
                case "intervening_read":
                    block.Instructions.Insert(block.Instructions.IndexOf(second), new(-1, OpCode.Move,
                        new LocalVariable("readBetween", new(null, "BETWEEN")), f.Reads[0].Operands[1])
                        { MemoryAccessSize = 8, NativeMemoryAccess = new(8, 64, false, false, false) }); break;
                case "unknown_size": _app.MethodsByAddress[f.Method.UnderlyingPointer] = [f.Method]; break;
            }
            var before = f.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()).ToArray();
            var locals = f.Method.Locals.Count;
            Assert.That(GenericArrayDefaultStoreRecovery.Run(f.Method), Is.False);
            Assert.That(f.Method.ControlFlowGraph.Instructions.Select(i => i.ToString()), Is.EqualTo(before));
            Assert.That(f.Method.Locals.Count, Is.EqualTo(locals));
        }
        finally { _app.MethodsByAddress.Remove(f.Method.UnderlyingPointer); }
    }
}
